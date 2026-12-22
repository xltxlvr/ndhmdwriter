#!/usr/bin/env python3
"""scriv2ndhmd: MultiMarkdown 원고를 담은 Scrivener 3 프로젝트를 ndhmd 로 바꾼다.

RTF 서식은 해석하지 않는다. 타이핑한 글자를 그대로 꺼내고, 글자 바깥에 있는 것
(바인더의 순서와 제목, 각주, 박혀 있는 그림)을 챙긴다. 표준 라이브러리만 쓴다.
"""
import argparse
import base64
import codecs
import plistlib
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
import zlib
from pathlib import Path

__version__ = "0.0.2"

# 본문이 아닌 RTF 그룹
SKIP = {"fonttbl", "colortbl", "stylesheet", "info", "expandedcolortbl", "listtable",
        "listoverridetable", "header", "footer", "fldinst", "nonshppict"}
# LaTeXiT 의 조판 방식 번호
LATEXIT_ENVS = {3: "eqnarray*", 4: "align*"}
CHARS = {"par": "\n", "line": "\n", "sect": "\n", "page": "\n", "tab": "\t",
         "emdash": "—", "endash": "–", "bullet": "•", "lquote": "‘", "rquote": "’",
         "ldblquote": "“", "rdblquote": "”"}
# \'xx 바이트의 인코딩은 문서의 \ansicpg 가 아니라 글꼴의 \fcharset 을 따른다
CHARSETS = {0: "cp1252", 77: "mac_roman", 128: "cp932", 129: "cp949", 134: "cp936", 136: "cp950"}
TOKEN = re.compile(
    rb"\\'([0-9a-fA-F]{2})"            # 1: 바이트
    rb"|\\([a-zA-Z]+)(-?\d+)? ?"       # 2,3: 제어어
    rb"|\\(\r\n|\r|\n|.)"              # 4: 제어 기호
    rb"|([{}])"                        # 5: 그룹
    rb"|[\r\n]+"                       # 소스의 줄바꿈은 뜻이 없다
    rb"|([^\\{}\r\n]+)", re.S)         # 6: 글자

warnings = []


def warn(msg):
    warnings.append(msg)


class Picture:
    def __init__(self):
        self.ext, self.hex, self.name, self.goal = None, [], "", 0


def read_rtf(data, rich=False, layout=False):
    """RTF 를 조각 목록으로: 문자열, ("pict", Picture), ("link", 주소, 보이는 글)."""
    out, stack = [], []
    state = {"skip": False, "uc": 1, "pict": None, "name": False, "field": None, "result": False}
    state["codec"] = "cp1252"
    fonts = {int(n): CHARSETS[int(c)] for n, c in
             re.findall(rb"\\f(\d+)\\[^;{}]*?\\fcharset(\d+)", data) if int(c) in CHARSETS}
    raw, pending_skip, star = bytearray(), 0, False

    face = [""]
    para = {"new": True, "li": 0, "fi": 0, "ilvl": 0}   # 문단 모양(그룹과 무관하게 이어진다)

    def emit(text):
        if state["skip"]:
            return
        if para["new"] and text != "\n" and state["pict"] is None and not state["name"]:
            para["new"] = False
            if layout and (para["li"] >= 300 or para["fi"] < 0 or para["ilvl"] > 0):
                text = f"\x04{para['li']}:{para['fi']}:{para['ilvl']}\x05" + text
        if rich and state["pict"] is None and not state["name"]:
            now = ("b" if state.get("b") else "") + ("i" if state.get("i") else "")
            if now != face[0]:
                face[0] = now
                mark = f"\x02{now}\x03"
                (state["field"][1] if state["result"] else out).append(mark)
        if state["name"]:
            state["pict"].name += text
        elif state["pict"] is not None:
            state["pict"].hex.append(text)
        elif state["result"]:
            state["field"][1].append(text)
        else:
            out.append(text)

    def flush():
        if raw:
            emit(codecs.decode(bytes(raw), state["codec"], "replace"))
            raw.clear()

    for m in TOKEN.finditer(data):
        byte, word, num, symbol, brace, text = m.groups()
        if byte:
            if pending_skip:
                pending_skip -= 1
            else:
                raw.append(int(byte, 16))
            continue
        flush()
        if brace == b"{":
            stack.append(dict(state))
            star = False
        elif brace == b"}":
            if not stack:
                break
            old = stack.pop()
            if state["pict"] is not None and old["pict"] is None and state["pict"].ext:
                out.append(("pict", state["pict"]))
            if state["field"] is not None and old["field"] is None:
                url, shown = state["field"]
                out.append(("link", url[0], "".join(shown)))
            state = old
        elif word:
            w, n = word.decode(), int(num) if num else None
            if w == "ansicpg":
                try:
                    state["codec"] = codecs.lookup(f"cp{n}").name
                except LookupError:
                    warn(f"모르는 코드 페이지: {n}")
            elif w == "f" and n in fonts:
                state["codec"] = fonts[n]
            elif w in ("b", "i"):
                state[w] = n != 0
            elif w == "pard":
                para.update(li=0, fi=0, ilvl=0)
            elif w in ("li", "fi", "ilvl") and not state["skip"]:
                para[w] = n or 0
            elif w == "plain":
                state["b"] = state["i"] = False
            elif w == "uc":
                state["uc"] = n
            elif w == "u":
                emit(chr(n % 0x10000))
                pending_skip = state["uc"]
            elif w == "bin":
                warn("이진 그림 자료(\\bin)는 읽지 못합니다.")
            elif w == "field":
                state["field"] = [[""], []]
            elif w == "fldinst":
                found = re.search(rb'HYPERLINK\s+"([^"]*)"', data[m.end():m.end() + 2000])
                if found and state["field"] is not None:
                    state["field"][0][0] = found.group(1).decode("utf-8", "replace")
                state["skip"] = True
            elif w == "fldrslt" and state["field"] is not None:
                state["result"] = True
            elif w == "shppict":
                star = False
            elif w == "pict":
                state["pict"] = Picture()
            elif w == "scrivenerpdf":          # 편집창에 붙인 PDF (LaTeXiT 수식 등)
                state["pict"] = Picture()
                state["pict"].ext = "pdf"
            elif w in ("nisusfilename", "pdffilename") and state["pict"] is not None:
                state["name"] = True
            elif w in ("pngblip", "jpegblip", "emfblip", "wmetafile", "macpict") and state["pict"] is not None:
                state["pict"].ext = {"pngblip": "png", "jpegblip": "jpg", "emfblip": "emf",
                                     "wmetafile": "wmf", "macpict": "pict"}[w]
            elif w == "picwgoal" and state["pict"] is not None:
                state["pict"].goal = n
            elif w in SKIP:
                state["skip"] = True
            elif star:
                state["skip"] = True
            elif w in CHARS:
                emit(CHARS[w])
                if w == "par":
                    para["new"] = True
            star = False
        elif symbol:
            if symbol == b"*":
                star = True
            elif symbol in (b"\\", b"{", b"}"):
                emit(symbol.decode())
            elif symbol in (b"\r", b"\n", b"\r\n"):
                emit("\n")          # Cocoa RTF 의 문단 끝
                para["new"] = True
            elif symbol == b"~":
                emit("\u00a0")
            elif symbol == b"_":
                emit("-")
        elif text:
            if pending_skip:
                drop = min(pending_skip, len(text))
                pending_skip -= drop
                text = text[drop:]
            raw.extend(text)
    flush()
    return out


def clean(text):
    """UTF-16 서로게이트를 합치고 줄바꿈 문자를 통일한다."""
    text = text.encode("utf-16", "surrogatepass").decode("utf-16", "replace")
    return (text.replace("\u2028", "\n").replace("\u2029", "\n")
            .replace("\ufffc", "").replace("\ufeff", ""))


def latexit_source(data):
    """LaTeXiT 이 만든 PDF 에 숨겨 둔 LaTeX 원본을 ndhmd 수식으로. 없으면 None."""
    try:
        text = subprocess.run(["pdftotext", "-", "-"], input=data, capture_output=True).stdout
    except FileNotFoundError:
        warn("pdftotext(poppler)가 없어 수식 원본을 읽지 못합니다. PDF 를 그림으로 넣습니다.")
        return None
    found = re.search(rb"<latexit [^>]*>(.*?)</latexit>", text, re.S)
    if not found:
        return None
    try:
        info = plistlib.loads(zlib.decompress(base64.b64decode(b"".join(found[1].split()))[4:]))
        source, kind = info["source"], int(info.get("type", 0))
    except (ValueError, KeyError, TypeError, zlib.error, plistlib.InvalidFileException):
        warn("LaTeXiT 정보를 해독하지 못한 수식이 있습니다. PDF 를 그림으로 넣습니다.")
        return None
    source = re.sub(r"\n\s*\n", "\n", source.replace("\r", "\n")).strip()
    if kind == 1:                               # 인라인
        return f"${' '.join(source.split())}$"
    if kind == 2:                               # 글: 원본에 수식 구분자가 들어 있다
        return "\n" + re.sub(r"\$\$\s*(.*?)\s*\$\$", lambda m: f"\\[\n{m[1]}\n\\]", source, flags=re.S) + "\n"
    env = LATEXIT_ENVS.get(kind)
    if env:
        return f"\n\\begin{{{env}}}\n{source}\n\\end{{{env}}}\n"
    return f"\n\\[\n{source}\n\\]\n"


PARA_RE = re.compile(r"^\x04(-?\d+):(-?\d+):(\d+)\x05", re.M)
LIST_LINE = re.compile(r"^ {0,12}\d{1,2}\.\s")


def paragraph_layout(text, trans):
    """RTF 의 문단 모양을 마크다운이 읽을 수 있는 꼴로.
    - Scrivener 목록 항목(`\t2.\t글`)은 `2. 글` 로 (수준이 깊으면 4칸씩 들여씀). 탭으로 시작하면 코드 블록이 된다.
    - 번호 목록의 첫 항목 앞에는 빈 줄을 둔다(없으면 앞 문단에 붙어 목록으로 안 읽힌다).
    - --styles trans: 왼쪽이 들어간 일반 문단(목록 아님)은 인용(`>`)으로."""
    lines = []
    for line in text.split("\n"):
        m = PARA_RE.match(line)
        li = fi = lvl = 0
        if m:
            li, fi, lvl = (int(x) for x in m.groups())
            line = line[m.end():]
        item = re.match(r"^\t*(\d{1,3})\.\t(.*)$", line, re.S)
        if item:
            line = "    " * lvl + f"{item[1]}. {item[2]}"
        elif trans and m and li >= 300 and fi >= 0 and line.strip():
            lines.append("> " + line.lstrip())
            continue
        if LIST_LINE.match(line) and lines and lines[-1].strip() and not LIST_LINE.match(lines[-1]) and not lines[-1].startswith(" "):
            lines.append("")
        lines.append(line)
    if not trans:
        return "\n".join(lines)
    # 인용: 이어진 문단은 하나의 인용으로(문단 사이는 `>`), 앞뒤는 빈 줄로 띄운다
    out = []
    for k, line in enumerate(lines):
        if not line.strip():
            nxt = next((x for x in lines[k + 1:] if x.strip()), "")
            prev = next((x for x in reversed(out) if x.strip() or x == ">"), "")
            if prev.startswith(">") and nxt.startswith("> "):
                out.append(">")
                continue
            out.append(line)
            continue
        quoted, was = line.startswith("> "), bool(out) and out[-1].startswith(">")
        if quoted and out and out[-1].strip() and not was:
            out.append("")
        elif quoted and was:
            out.append(">")
        elif not quoted and was:
            out.append("")
        out.append(line)
    return "\n".join(x for k, x in enumerate(out) if not (x == ">" and k and out[k - 1] == ">"))


SOFT = "\x06"                     # 문단 안의 강제 줄바꿈(Shift-Enter) 자리
ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d{1,3}\.)\s")
BLANK_LIMIT = 0.4                 # auto: 문단 끝 가운데 빈 줄을 둔 비율이 이보다 낮으면 빈 줄을 넣는다


def open_blocks(lines):
    """줄마다, 그 줄 다음에 빈 줄을 넣으면 안 되는 블록(코드·수식·주석·:::)이 열려 있는지."""
    fence = math = comment = False
    env = div = 0
    for line in lines:
        bare = line.strip()
        if bare.startswith(("```", "~~~")):
            fence = not fence
        elif not fence:
            if bare == "\\[":
                math = True
            elif bare == "\\]":
                math = False
            elif bare.count("$$") % 2:
                math = not math
            env = max(0, env + line.count("\\begin{") - line.count("\\end{"))
            if "<!--" in line or "-->" in line:
                comment = line.rfind("<!--") > line.rfind("-->")
            if bare.startswith(":::"):
                div = div + 1 if bare[3:].strip() else max(0, div - 1)
        yield fence or math or comment or env > 0 or div > 0


def may_split(a, b):
    """이웃한 두 줄 a, b 를 서로 다른 문단으로 떼어도 되는가."""
    if a.endswith((SOFT, "  ", "\\")) or b.startswith((" ", "\t", "{")):
        return False
    if ITEM_RE.match(a) and ITEM_RE.match(b):
        return False
    return not any(a.startswith(c) and b.startswith(c) for c in ("|", "+", ">"))


def space_paragraphs(text, mode):
    """Scrivener 편집창에서 Enter 한 번으로 나눈 문단 사이에 빈 줄을 넣는다.
    mode: keep 그대로 / blank 늘 / auto 이 문서가 빈 줄을 거의 쓰지 않았을 때만. (글, 넣었는지)"""
    lines = text.split("\n")
    inside = list(open_blocks(lines))
    spots, gaps = [], 0
    for k in range(len(lines) - 1):
        a, b = lines[k], lines[k + 1]
        if inside[k] or not a.strip():
            continue
        if not b.strip():
            gaps += 1
        elif may_split(a, b):
            spots.append(k)
    wanted = bool(spots) and (mode == "blank" or mode == "auto" and gaps / (gaps + len(spots)) < BLANK_LIMIT)
    if wanted:
        for k in reversed(spots):
            lines.insert(k + 1, "")
    return "\n".join(lines).replace(SOFT, ""), wanted


def indent_note(text):
    lines = text.strip().split("\n")
    return "\n".join([lines[0]] + ["    " + x if x.strip() else "" for x in lines[1:]])


class Project:
    def __init__(self, path, media_dir, args):
        self.path, self.media_dir, self.args = path, media_dir, args
        self.notes = []
        self.images = {}
        self.equations = 0
        self.spaced = 0
        styles = path / "Files" / "styles.xml"
        self.style_names = ({x.get("ID"): x.get("Name", "") for x in ET.parse(styles).getroot().iter("Style")}
                            if styles.exists() else {})

    def document_styles(self, folder):
        """content.styles: 이 문서의 <$Scr_Ps::N> 이 가리키는 스타일 ID 목록."""
        f = folder / "content.styles"
        ids = f.read_text("utf-8").strip().split(",") if f.exists() else []
        return [self.style_names.get(i.strip(), "") for i in ids]

    def footnote(self, body, pending):
        self.notes.append(body)
        pending.append(len(self.notes))
        return f"[^{len(self.notes)}]"

    def comments(self, folder):
        f = folder / "content.comments"
        if not f.exists():
            return {}
        found = {}
        for c in ET.parse(f).getroot().iter("Comment"):
            body = (c.text or "").strip()
            if body.startswith("{\\rtf"):
                body = clean("".join(p for p in read_rtf(body.encode("utf-8")) if isinstance(p, str)))
            found[c.get("ID")] = (c.get("Footnote") == "Yes", body.strip())
        return found

    def picture(self, pic):
        data = bytes.fromhex("".join("".join(pic.hex).split()))
        if pic.ext == "pdf":
            math = latexit_source(data)
            if math:
                self.equations += 1
                return math
            warn("편집창의 PDF 를 그림으로 넣었습니다(LaTeXiT 원본 없음).")
        stem = re.sub(r"[^\w\-]+", "_", Path(pic.name.strip()).stem) or "image"
        name, i = f"{stem}.{pic.ext}", 2
        while self.images.get(name, data) != data:
            name, i = f"{stem}-{i}.{pic.ext}", i + 1
        self.images[name] = data
        if pic.ext == "pdf":
            return f"![]({self.media_dir}/{name})"
        if pic.ext not in ("png", "jpg"):
            warn(f"LaTeX 이 읽지 못할 수 있는 그림 형식: {name}")
        ratio = min(1.0, pic.goal / 9026) if pic.goal else 0.75   # A4, 여백 1인치의 본문 너비(twips)
        return f"![]({self.media_dir}/{name}){{width={max(ratio, 0.01):.2f}\\linewidth}}"

    def document(self, uuid, level=0):
        """문서 하나의 글. 각주 정의는 문서 끝에 붙인다."""
        folder = self.path / "Files" / "Data" / uuid
        rtf = folder / "content.rtf"
        if not rtf.exists():
            others = [p.name for p in folder.glob("content.*") if p.suffix != ".comments"]
            if others:
                warn(f"RTF 가 아닌 문서는 건너뜁니다: {others[0]}")
            return ""
        trans = self.args.styles == "trans"
        comments, pieces, pending = self.comments(folder), read_rtf(rtf.read_bytes(), trans, True), []
        out = []
        for i, piece in enumerate(pieces):
            if isinstance(piece, str):
                out.append(piece)
            elif piece[0] == "pict":
                out.append(self.picture(piece[1]))
            else:
                _, url, shown = piece
                out.append(shown)
                if not url.startswith("scrivcmt://"):
                    continue
                cid = url.split("//", 1)[1]
                # 서식이 바뀌면 같은 주석 링크가 여러 조각이 된다. 마지막 조각 뒤에만 붙인다
                later = next((p for p in pieces[i + 1:] if not isinstance(p, str) or p.strip()), None)
                if isinstance(later, tuple) and later[0] == "link" and later[1] == url:
                    continue
                is_note, body = comments.get(cid, (False, ""))
                if is_note:
                    stripped = out[-1].rstrip()
                    tail = out[-1][len(stripped):]
                    out[-1] = stripped + self.footnote(body, pending) + tail
                elif body:
                    warn("각주가 아닌 주석은 버렸습니다: " + body[:30].replace("\n", " "))
        text = paragraph_layout(clean("".join(out).replace("\u2028", SOFT + "\u2028")), trans)
        # 본문 안에 적는 방식의 각주·주석 (Inspector 가 아닌 인라인)
        text = re.sub(r"\{\\Scrv_fn=(.*?)\\end_Scrv_fn\}",
                      lambda m: self.footnote(m[1], pending), text, flags=re.S)
        text, dropped = re.subn(r"\{\\Scrv_annot\b.*?\\end_Scrv_annot\}", "", text, flags=re.S)
        if dropped:
            warn(f"인라인 주석 {dropped}개를 버렸습니다.")
        if trans:
            text = translate_styles(text, self.document_styles(folder), level)
        else:
            text = style_markers(text, self.args.styles)
        text, spaced = space_paragraphs(mmd_to_ndhmd(text).strip("\n"), self.args.paragraphs)
        self.spaced += spaced
        for n in pending:
            text += f"\n\n[^{n}]: {indent_note(mmd_to_ndhmd(style_markers(self.notes[n - 1], self.args.styles)))}"
        return text


# Scrivener 스타일 표식: <$Scr_Ps::0> … <!$Scr_Ps::0> (문단), <$Scr_Cs::2> (글자)
STYLE_RE = re.compile(r"<!?\$Scr_\w+::\d+>")


def style_markers(text, mode):
    """지우거나, 조판에 영향이 없게 HTML 주석에 넣어 남긴다.
    그냥 두면 $ 두 개가 수식으로 읽혀 조판이 깨진다."""
    return STYLE_RE.sub((lambda m: f"<!--{m[0]}-->") if mode == "keep" else "", text)


# --styles trans: 스타일 이름 → 옮길 꼴. 이름은 Scrivener 기본 스타일(한글판·영문판)
PARA_STYLES = {"제목": "h1", "title": "h1", "헤딩 1": "h1", "heading 1": "h1",
               "헤딩 2": "h2", "heading 2": "h2", "헤딩 3": "h3", "heading 3": "h3",
               "인용 부호 차단": "quote", "block quote": "quote", "블록 인용": "quote",
               "텍스트 가운데 맞춤": "center", "centered text": "center",
               "verse": "verse", "코드 블록": "code", "code block": "code"}
CHAR_STYLES = {"강조": ("*", "*"), "emphasis": ("*", "*"), "코드 스팬": ("`", "`"), "code span": ("`", "`"),
               "strong": ("**", "**"), "strong emphasis": ("***", "***")}
FACE_RE = re.compile("\x02([bi]*)\x03")


def wrap_lines(text, opening, closing):
    """줄마다, 앞뒤 공백과 스타일 표식은 밖에 두고 감싼다."""
    def one(chunk):
        core = chunk.strip()
        if not core or core.startswith(opening[0]) or core.endswith(closing[-1]):
            return chunk          # 원고에 이미 적은 markdown 마크업은 겹쳐 감싸지 않는다
        lead = chunk[:len(chunk) - len(chunk.lstrip())]
        return f"{lead}{opening}{core}{closing}{chunk[len(chunk.rstrip()):]}"

    parts = re.split(r"(<!?\$Scr_\w+::\d+>|\n)", text)
    return "".join(x if i % 2 else one(x) for i, x in enumerate(parts))


def apply_faces(text):
    """RTF 의 굵게·기울임 구간을 ** * *** 로."""
    pieces = FACE_RE.split(text)
    marks = {"b": "**", "i": "*", "bi": "***"}
    out = pieces[0]
    for face, chunk in zip(pieces[1::2], pieces[2::2]):
        # 원고에 적은 ** 바로 안쪽이 굵게 서식이면 겹쳐 감싸지 않는다
        typed = out.rstrip(" ").endswith("*")
        out += wrap_lines(chunk, marks[face], marks[face]) if face and not typed else chunk
    return out


def block(kind, body, base):
    lines = [x.strip() for x in STYLE_RE.sub("", body).split("\n") if x.strip()]
    if not lines:
        return ""
    if kind.startswith("h"):
        level = min(6, base + int(kind[1]))
        made = "\n\n".join("#" * level + " " + x.strip("*") for x in lines)
    elif kind == "quote":
        made = "\n>\n".join("> " + x for x in lines)
    elif kind == "code":
        made = "```\n" + STYLE_RE.sub("", body).strip("\n") + "\n```"
    else:
        sep = "\n" if kind == "verse" else "\n\n"
        made = ":::{%s}\n%s\n:::" % (kind, sep.join(lines))
    return f"\n\n{made}\n\n"


def translate_styles(text, names, base):
    """names: 이 문서의 스타일 번호 순서대로의 이름. base: 문서 제목의 깊이."""
    def name_of(number):
        return names[int(number)].lower() if int(number) < len(names) else ""

    def char(m):
        found = CHAR_STYLES.get(name_of(m[1]))
        if not found:
            warn(f"옮기지 않는 글자 스타일: {name_of(m[1]) or m[1]}")
            return m[2]
        return wrap_lines(m[2], *found)

    def para(m):
        kind = PARA_STYLES.get(name_of(m[1]))
        if not kind:
            warn(f"옮기지 않는 문단 스타일: {name_of(m[1]) or m[1]}")
            return m[2]
        return block(kind, m[2], base)

    text = re.sub(r"<\$Scr_Cs::(\d+)>(.*?)<!\$Scr_Cs::\1>", char, text, flags=re.S)
    text = apply_faces(text)
    text = re.sub(r"<\$Scr_Ps::(\d+)>(.*?)<!\$Scr_Ps::\1>", para, text, flags=re.S)
    return re.sub(r"\n{3,}", "\n\n", STYLE_RE.sub("", text))


def mmd_to_ndhmd(text):
    # MultiMarkdown 의 \\( \\) 는 $ $, \\[ \\] 는 \[ \]. 짝이 맞는 것만 바꾼다
    # (수식 안의 줄바꿈 \\[2pt] 를 건드리지 않게). ndhmd4tex 0.36.2 는 \((a)\) 처럼
    # 괄호로 시작하는 \( \) 를 수식으로 읽지 않아서 인라인은 $ 를 쓴다
    body = r"((?:(?!\n[ \t]*\n).)*?)"
    text = re.sub(r"\\\\\(" + body + r"\\\\\)", lambda m: f"${m[1].strip()}$", text, flags=re.S)
    text = re.sub(r"\\\\\[" + body + r"\\\\\]", lambda m: f"\\[{m[1]}\\]", text, flags=re.S)
    return text.replace("\u00a0", "~")


# 이 키가 하나라도 있어야 MMD Compile 용 메타데이터 문서로 본다
MMD_KEYS = {"latex config", "latex mode", "latex input", "latex leader", "latex footer",
            "base header level", "use xelatex"}


def is_mmd_metadata(body):
    """HTML 주석을 빼면 'Key: value' 줄(과 들여 쓴 이어지는 줄)만 남는 문서."""
    lines = [x for x in re.sub(r"<!--.*?-->", "", body, flags=re.S).split("\n") if x.strip()]
    keys = set()
    for line in lines:
        m = re.match(r"([A-Za-z][A-Za-z0-9 _-]*):(?!//)", line)
        if m:
            keys.add(m[1].strip().lower())
        elif not (keys and line[0] in " \t"):
            return False
    return bool(keys & MMD_KEYS)


def walk(project, item, level, args, parts):
    title = (item.findtext("Title") or "").strip()
    included = item.findtext("MetaData/IncludeInCompile") == "Yes"
    body = project.document(item.get("UUID"), level if args.titles else 0) if included or args.all else ""
    if is_mmd_metadata(body):
        warn(f"Compile 용 메타데이터 문서는 뺐습니다: {title}")
    elif included or args.all:
        if args.titles and title:
            label = ""
            m = re.search(r"\s*\[([^\[\]]+)\]\s*$", title)
            if m:
                title, label = title[:m.start()], f" {{label={m[1]}}}"
            parts.append("#" * min(level, 6) + f" {title}{label}")
        if body:
            parts.append(body)
    else:
        warn(f"컴파일에서 뺀 문서는 건너뜁니다: {title}")
    for child in item.findall("Children/BinderItem"):
        walk(project, child, level + 1, args, parts)


def convert(path, out, args):
    binders = list(path.glob("*.scrivx"))
    if not binders:
        sys.exit(f"Scrivener 프로젝트가 아닙니다(.scrivx 없음): {path}")
    root = ET.parse(binders[0]).getroot()
    if not (path / "Files" / "Data").is_dir():
        sys.exit("Scrivener 3 형식이 아닙니다. Scrivener 에서 한 번 열어 변환하세요.")
    draft = root.find("Binder/BinderItem[@Type='DraftFolder']")
    if draft is None:
        sys.exit("Draft(원고) 폴더를 찾지 못했습니다.")
    stem = out.stem if out else path.stem
    project = Project(path, f"{stem}_media", args)
    parts = []
    for child in draft.findall("Children/BinderItem"):
        walk(project, child, 1, args, parts)
    # 제목은 LaTeX 에 그대로 들어가므로 특수 글자를 막고, YAML 따옴표를 겹친다
    title = re.sub(r"(?<!\\)([%&#_$])", r"\\\1", args.title or path.stem).replace("'", "''")
    head = f"---\ntitle: '{title}'\ndate: ''\nclass: {args.documentclass}\nmaketitle: true\n"
    head += "preamble+: |\n  \\usepackage{amsmath,amssymb}\n---\n\n"
    return head + "\n\n".join(parts) + "\n", project


def main():
    p = argparse.ArgumentParser(description="Scrivener 3 의 MultiMarkdown 원고를 ndhmd 로 바꿉니다.")
    p.add_argument("project", type=Path, help=".scriv 폴더")
    p.add_argument("-o", "--output", type=Path, help="출력 파일 (없으면 표준 출력, 그림은 현재 폴더에 꺼냄)")
    p.add_argument("-V", "--version", action="version", version=__version__)
    p.add_argument("--title", help="문서 제목 (기본: 프로젝트 이름)")
    p.add_argument("--class", dest="documentclass", default="oblivoir")
    p.add_argument("--no-titles", dest="titles", action="store_false",
                   help="바인더의 문서 제목을 # 제목으로 넣지 않음")
    p.add_argument("--styles", choices=("strip", "keep", "trans"), default="strip",
                   help="스타일: strip 표식 지움(기본), keep 주석으로 남김, trans 인용·제목·굵게·기울임 등을 옮김")
    p.add_argument("--paragraphs", choices=("auto", "blank", "keep"), default="auto",
                   help="문단 사이 빈 줄: auto 빈 줄을 거의 안 쓴 문서에만 넣음(기본), blank 늘 넣음, keep 그대로")
    p.add_argument("--all", action="store_true", help="컴파일에서 뺀 문서도 넣음")
    args = p.parse_args()
    if not args.project.is_dir():
        sys.exit(f"폴더가 없습니다: {args.project}")
    result, project = convert(args.project, args.output, args)
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(result, encoding="utf-8")
    else:
        sys.stdout.write(result)
    if project.spaced:
        print(f"[scriv2ndhmd] 문서 {project.spaced}개에 문단 사이 빈 줄을 넣었습니다(--paragraphs keep 으로 끔).", file=sys.stderr)
    if project.equations:
        print(f"[scriv2ndhmd] LaTeXiT 수식 {project.equations}개를 LaTeX 으로 되살렸습니다.", file=sys.stderr)
    # 표준 출력으로 낼 때도 글에 그림 링크가 있으므로 그림은 꺼내야 한다
    if project.images:
        media = (args.output.parent if args.output else Path()) / project.media_dir
        media.mkdir(exist_ok=True)
        for name, data in project.images.items():
            (media / name).write_bytes(data)
        print(f"[scriv2ndhmd] 그림 {len(project.images)}개를 {media}/ 에 꺼냈습니다.", file=sys.stderr)
    for w in dict.fromkeys(warnings):
        print("[scriv2ndhmd] 주의:", w, file=sys.stderr)


if __name__ == "__main__":
    main()
