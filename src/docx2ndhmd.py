#!/usr/bin/env python3
"""docx2ndhmd: Word 문서(.docx)를 ndhmd4tex 용 마크다운으로 바꾼다.

pandoc 이 docx 를 읽어 만든 JSON AST 를 손질하고, 다시 pandoc 으로 마크다운을
낸 다음, ndhmd4tex 이 다르게 읽는 표기만 고친다. 표준 라이브러리와 pandoc 만 쓴다.
"""
import argparse
import json
import re
import subprocess
import sys
import zipfile
from pathlib import Path
from xml.etree import ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    import docx2tblr
except ImportError:          # tblr 변환기가 없어도 마크다운 표는 낸다
    docx2tblr = None

__version__ = "0.0.2"

WRITER = ("markdown-simple_tables-multiline_tables-bracketed_spans-native_spans"
          "-raw_html-native_divs-fenced_divs-header_attributes")
AUTHOR_STYLES = ("author", "저자", "저자와 날짜", "지은이")
DATE_RE = re.compile(r"\d{4}\s*[년./-]|\b\d{1,2}\s+[A-Z][a-z]+,?\s+\d{4}|[A-Z][a-z]+\s+\d{1,2},\s*\d{4}")
TABLE_CAP_RE = re.compile(r"^(?:표|Table)\s*(?:\d+|[IVXL]+)\s*[.:]?\s+", re.I)
FIG_CAP_RE = re.compile(r"^(?:그림|Figure|Fig\.)\s*\d+\s*[.:]?\s+", re.I)
NUMBERED_RE = re.compile(r"^(\d+(?:\.\d+)*)\.\s+\S")
HOISTED = ("Superscript", "Subscript", "Math", "Note", "Link", "Code")
PLAIN_HEADINGS = {"abstract", "introduction", "conclusion", "conclusions", "references",
                  "acknowledgments", "acknowledgements", "conflicts of interest",
                  "tables", "figures", "appendix", "초록", "참고문헌", "감사의 글", "부록"}
GREEK = dict(zip("αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΦΨΩµ",
                 (r"\alpha \beta \gamma \delta \varepsilon \zeta \eta \theta \iota \kappa "
                  r"\lambda \mu \nu \xi \pi \rho \sigma \tau \upsilon \phi \chi \psi \omega "
                  r"\Gamma \Delta \Theta \Lambda \Xi \Pi \Sigma \Phi \Psi \Omega \mu").split()))
GREEK_RE = re.compile(f"([{''.join(GREEK)}]+)")

warnings = []
args_keep_unicode = [False]


def warn(msg):
    warnings.append(msg)


def pandoc(args, data=None, cwd=None):
    try:
        r = subprocess.run(["pandoc", *args], input=data, cwd=cwd, capture_output=True,
                           text=True, encoding="utf-8")
    except FileNotFoundError:
        sys.exit("pandoc 을 찾을 수 없습니다. https://pandoc.org 에서 설치하세요.")
    if r.returncode:
        sys.exit("pandoc 실패:\n" + r.stderr)
    if r.stderr.strip():
        warn(r.stderr.strip())
    return r.stdout


def text_width_inches(docx):
    """첫 구역의 본문 너비(인치). 알 수 없으면 A4 에 여백 1인치씩으로 본다."""
    ns = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
    try:
        with zipfile.ZipFile(docx) as z:
            root = ET.fromstring(z.read("word/document.xml"))
        sect = next(root.iter(ns + "sectPr"))
        size, mar = sect.find(ns + "pgSz"), sect.find(ns + "pgMar")
        twips = int(size.get(ns + "w")) - int(mar.get(ns + "left")) - int(mar.get(ns + "right"))
        return twips / 1440
    except (KeyError, StopIteration, AttributeError, TypeError, ValueError, ET.ParseError):
        return 6.27


# ---------------------------------------------------------------- AST 손질

def stringify(x):
    if isinstance(x, list):
        return "".join(stringify(i) for i in x)
    if not isinstance(x, dict):
        return ""
    t, c = x.get("t"), x.get("c")
    if t == "Str":
        return c
    if t in ("Space", "SoftBreak", "LineBreak"):
        return " "
    if t in ("Math", "Code"):
        return c[1]
    if t == "Note":
        return ""
    return stringify(c) if c is not None else ""


def custom_style(attr):
    return dict(attr[2]).get("custom-style")


def unwrap(node, styles):
    """-f docx+styles 가 씌운 Div/Span 을 벗긴다. 문단의 스타일 이름은 styles 에 적는다."""
    if isinstance(node, list):
        out = []
        for item in node:
            if isinstance(item, dict) and item.get("t") in ("Div", "Span") and custom_style(item["c"][0]):
                inner = unwrap(item["c"][1], styles)
                if item["t"] == "Div":
                    for b in inner:
                        styles.setdefault(id(b), custom_style(item["c"][0]))
                out.extend(inner)
            elif isinstance(item, dict) and item.get("t") in ("Span", "Underline"):
                # 형광펜·밑줄은 어차피 옮기지 않는다. 남겨 두면 그 안의 첨자를 밖으로 못 뺀다
                out.extend(unwrap(item["c"][1] if item["t"] == "Span" else item["c"], styles))
            else:
                out.append(unwrap(item, styles))
        return out
    if isinstance(node, dict):
        for k, v in node.items():
            node[k] = unwrap(v, styles)
    return node


TOC_STYLE_RE = re.compile(r"^(?:toc\s*\d+|목차\s*\d+|table of contents?)$", re.I)


def replace_toc(blocks, cls):
    """Word 의 목차(스타일 'toc N' 문단들과 'TOC Heading' 제목)를 \\tableofcontents 한 줄로 바꾼다.
    워드가 적어 둔 항목·쪽 번호는 LaTeX 이 다시 만든다. 바꿨으면 True."""
    out, state = [], 0                                    # state 1: 목차 항목을 지나는 중
    found = False
    for b in blocks:
        style = custom_style(b["c"][0]) if b.get("t") == "Div" else None
        if style and TOC_STYLE_RE.match(style):
            if not state:
                out.append(raw(r"\tableofcontents*" if cls in ("oblivoir", "memoir") else r"\tableofcontents"))
                state, found = 1, True
            continue
        if b.get("t") == "Header" and "TOC-Heading" in b["c"][1][1]:
            continue
        state = 0
        out.append(b)
    return out, found


def take_front(blocks, styles, meta, author_styles):
    """문서 앞머리의 저자·날짜 스타일 문단을 front matter 로 옮긴다."""
    authors, date, i = [], "", 0
    while i < len(blocks) and blocks[i]["t"] == "Para":
        style = (styles.get(id(blocks[i])) or "").lower()
        if style not in author_styles:
            break
        text = stringify(blocks[i]).strip()
        if DATE_RE.search(text) and not date:
            date = text
        else:
            authors.append(text)
        i += 1
    if authors and not meta.get("author"):
        meta["author"] = ", ".join(authors)
    if date and not meta.get("date"):
        meta["date"] = date
    return blocks[i:]


def all_bold(block):
    if block["t"] != "Para":
        return False
    parts = [x for x in block["c"] if x["t"] not in ("Space", "SoftBreak")]
    return bool(parts) and all(x["t"] == "Strong" for x in parts)


def guess_headings(blocks, meta):
    """제목 스타일이 하나도 없는 문서에서, 통째로 굵은 짧은 문단을 제목으로 본다."""
    if any(b["t"] == "Header" for b in blocks):
        return blocks
    if blocks and all_bold(blocks[0]) and not meta.get("title"):
        text = stringify(blocks[0]).strip()
        if not NUMBERED_RE.match(text) and text.lower() not in PLAIN_HEADINGS:
            meta["title"] = text
            blocks = blocks[1:]
    out = []
    for b in blocks:
        if all_bold(b):
            text = stringify(b).strip()
            m = NUMBERED_RE.match(text)
            level = m.group(1).count(".") + 1 if m else (1 if text.lower() in PLAIN_HEADINGS else 0)
            if level and len(text) <= 120:
                inlines = []
                for x in b["c"]:
                    inlines.extend(x["c"] if x["t"] == "Strong" else [x])
                b = {"t": "Header", "c": [min(level, 4), ["", [], []], inlines]}
        out.append(b)
    return out


def fix_lists(node):
    """항목 사이의 빈 줄을 없애고(Para→Plain) 번호 모양을 1. 로 맞춘다."""
    if isinstance(node, list):
        for x in node:
            fix_lists(x)
        return
    if not isinstance(node, dict):
        return
    t = node.get("t")
    if t in ("BulletList", "OrderedList"):
        items = node["c"] if t == "BulletList" else node["c"][1]
        if t == "OrderedList":
            start, style, _ = node["c"][0]
            if style["t"] not in ("Decimal", "DefaultStyle"):
                warn(f"번호 모양 {style['t']} 는 아라비아 숫자로 바꿨습니다.")
            if start != 1:
                warn(f"번호 목록이 {start}에서 시작하지만 ndhmd4tex 은 1부터 매깁니다.")
            node["c"][0] = [start, {"t": "Decimal"}, {"t": "Period"}]
        for item in items:
            paras = [b for b in item if b["t"] in ("Para", "Plain")]
            if len(paras) > 1 or any(b["t"] not in ("Para", "Plain", "BulletList", "OrderedList") for b in item):
                warn("목록 항목 안의 여러 문단·블록은 ndhmd4tex 에서 목록 밖으로 나갑니다: "
                     + stringify(item)[:40])
            else:
                for b in item:
                    if b["t"] == "Para":
                        b["t"] = "Plain"
    for v in node.values():
        fix_lists(v)


def greek_to_math(node):
    """본문의 그리스 문자를 수식으로. 코드·수식 노드는 Str 이 아니라서 그대로 남는다."""
    if isinstance(node, list):
        out = []
        for x in node:
            if isinstance(x, dict) and x.get("t") == "Str":
                for i, part in enumerate(GREEK_RE.split(x["c"].replace("−", "-"))):
                    if not part:
                        continue
                    if i % 2:
                        tex = " ".join(GREEK[ch] for ch in part)
                        out.append({"t": "Math", "c": [{"t": "InlineMath"}, tex]})
                    else:
                        out.append({"t": "Str", "c": part})
            else:
                out.append(greek_to_math(x))
        return out
    if isinstance(node, dict):
        for k, v in node.items():
            node[k] = greek_to_math(v)
    return node


def plain_cells(node):
    """칸에 문단이 하나뿐이면 Plain 으로 바꾼다. 그래야 pandoc 이 파이프 표를 쓴다."""
    if isinstance(node, list):
        if len(node) == 1 and isinstance(node[0], dict) and node[0].get("t") == "Para":
            node[0]["t"] = "Plain"
        for x in node:
            plain_cells(x)
    elif isinstance(node, dict):
        for v in node.values():
            plain_cells(v)


def hoist(node):
    """ndhmd4tex 은 굵게·기울임 안쪽을 다시 해석하지 않으므로 첨자·수식·각주·링크를 밖으로 뺀다."""
    if isinstance(node, dict):
        for k, v in node.items():
            node[k] = hoist(v)
        return node
    if not isinstance(node, list):
        return node
    out = []
    for x in node:
        x = hoist(x)
        if not (isinstance(x, dict) and x.get("t") in ("Emph", "Strong", "Strikeout")
                and any(c["t"] in HOISTED for c in x["c"])):
            out.append(x)
            continue
        run = []

        def flush():
            head, tail = [], []
            while run and run[0]["t"] in ("Space", "SoftBreak"):
                head.append(run.pop(0))
            while run and run[-1]["t"] in ("Space", "SoftBreak"):
                tail.insert(0, run.pop())
            out.extend(head + ([{"t": x["t"], "c": run[:]}] if run else []) + tail)
            run.clear()

        for c in x["c"]:
            if c["t"] in HOISTED:
                flush()
                out.append(c)
            else:
                run.append(c)
        flush()
    return out


def set_images(node, width):
    if isinstance(node, list):
        for x in node:
            set_images(x, width)
    elif isinstance(node, dict):
        if node.get("t") == "Image":
            attr, _, (src, _) = node["c"]
            m = re.match(r"([\d.]+)in$", dict(attr[2]).get("width", ""))
            ratio = min(1.0, float(m.group(1)) / width) if m and width > 0 else 0.75
            attr[2] = [["width", f"{max(1, round(ratio * 100))}%"]]
            if Path(src).suffix.lower() in (".emf", ".wmf", ".svg", ".gif", ".tif", ".tiff", ".bmp"):
                warn(f"LaTeX 이 바로 읽지 못할 수 있는 그림 형식: {src}")
        else:
            for v in node.values():
                set_images(v, width)


def figure_captions(blocks):
    """그림만 있는 문단 뒤의 '그림 1. …' 문단을 그림의 캡션으로 옮긴다."""
    out, i = [], 0
    while i < len(blocks):
        b = blocks[i]
        if (b["t"] == "Para" and len(b["c"]) == 1 and b["c"][0]["t"] == "Image"
                and i + 1 < len(blocks) and blocks[i + 1]["t"] == "Para"
                and FIG_CAP_RE.match(stringify(blocks[i + 1]))):
            b["c"][0]["c"][1] = strip_prefix(blocks[i + 1]["c"], FIG_CAP_RE)
            out.append(b)
            i += 2
            continue
        out.append(b)
        i += 1
    return out


def strip_prefix(inlines, regex):
    """'표 1 ' 같은 손번호를 인라인 목록 앞에서 떼어 낸다(LaTeX 이 다시 매긴다)."""
    m = regex.match(stringify(inlines))
    if not m:
        return inlines
    left, rest = len(m.group(0)), list(inlines)
    while rest and left > 0:
        head = rest[0]
        size = len(stringify(head))
        if size <= left:
            left -= size
            rest.pop(0)
        elif head["t"] == "Str":
            rest[0] = {"t": "Str", "c": head["c"][left:]}
            left = 0
        elif head["t"] in ("Strong", "Emph"):
            rest[0] = {"t": head["t"], "c": strip_prefix(head["c"], re.compile(".{%d}" % left, re.S))}
            left = 0
        else:
            break
    return rest


def inline_markdown(inlines, api):
    doc = {"pandoc-api-version": api, "meta": {}, "blocks": [{"t": "Plain", "c": inlines}]}
    return fix_markdown(pandoc(["-f", "json", "-t", WRITER, "--wrap=none"], json.dumps(doc))).strip()


def raw(text):
    return {"t": "RawBlock", "c": ["markdown", text]}


def walk_tables(node):
    if isinstance(node, list):
        for x in node:
            yield from walk_tables(x)
    elif isinstance(node, dict):
        if node.get("t") == "Table":
            yield node
        for v in node.values():
            yield from walk_tables(v)


def table_captions(blocks, api, long_rows):
    """표 캡션(캡션 스타일 또는 바로 앞의 '표 1 …' 문단)을 ndhmd 문법으로 감싼다."""
    out = []
    for b in blocks:
        if b["t"] != "Table":
            out.append(b)
            continue
        cap = []
        long_cap = b["c"][1][1]
        if long_cap:
            cap = strip_prefix(long_cap[0].get("c", []), TABLE_CAP_RE)
            b["c"][1] = [None, []]
        elif out and out[-1]["t"] == "Para" and TABLE_CAP_RE.match(stringify(out[-1])):
            cap = out.pop()["c"]
        text = inline_markdown(strip_prefix(cap, TABLE_CAP_RE), api) if cap else ""
        text = text.replace('"', "''")
        rows = sum(len(body[3]) for body in b["c"][4]) + len(b["c"][3][1])
        if long_rows and rows >= long_rows:
            attrs = "env=long" + (f', caption="{text}"' if text else "")
            out += [b, raw("{" + attrs + "}")]
        elif text:
            out += [raw(':::{table place="htbp", caption="' + text + '"}'), b, raw(":::")]
        else:
            out.append(b)
    return out


# ---------------------------------------------------------------- 마크다운 손질

# 손대지 않을 구간: 코드 블록, 디스플레이 수식, 인라인 코드, 인라인 수식, 링크 주소
PROTECT_RE = re.compile(
    r"(^\\begin\{(?:long)?tblr\}.*?^\\end\{(?:long)?tblr\}[ \t]*$|^```.*?^```[ \t]*$|^~~~.*?^~~~[ \t]*$|(?<!\\)\$\$.+?(?<!\\)\$\$|(`+).+?\2"
    r"|(?<![\\$])\$(?=\S)(?:\\.|[^$\n\\])+(?<=\S)\$|<https?://[^>\s]+>|\]\([^)\n]*\))",
    re.S | re.M)


def outside_protected(text, func):
    out, pos = [], 0
    for m in PROTECT_RE.finditer(text):
        out += [func(text[pos:m.start()]), m.group(0)]
        pos = m.end()
    out.append(func(text[pos:]))
    return "".join(out)


def unescape(chunk):
    # 줄 첫머리의 "1\." "\-" 는 ndhmd 방식({1}. {-})으로
    chunk = re.sub(r"(?m)^([ \t]*)(\d+)\\([.)])", r"\1{\2}\3", chunk)
    chunk = re.sub(r"(?m)^([ \t]*)\\([-+])(?=\s)", r"\1{\2}", chunk)
    # 줄 끝 "\" (강제 줄바꿈) 는 공백 두 칸으로
    chunk = re.sub(r"(?<!\\)\\\n", "  \n", chunk)
    # ndhmd 에서 다른 뜻이 되거나(\[ 는 수식 시작) 글자로 남는 이스케이프를 푼다
    chunk = re.sub(r"""(?<!\\)\\([\[\]'"<>\-.()!+@])""", "\x00\\1", chunk)
    # 별표는 그 줄에 하나뿐일 때만 (짝이 생기면 기울임이 된다)
    return "\n".join(line.replace(r"\*", "\x00*") if line.count("*") == 1
                     else line.replace(r"\*", r"\textasteriskcentered{}")
                     for line in chunk.split("\n"))


def pad_cells(line):
    """표 줄에서는 지운 글자 수만큼 칸 끝에 빈칸을 넣어 세로줄 위치를 지킨다."""
    if "\x00" not in line:
        return line
    if not line.startswith("|"):
        return line.replace("\x00", "")
    cells = re.split(r"(?<!\\)\|", line)
    return "|".join(c.replace("\x00", "") + " " * c.count("\x00") for c in cells)


def fix_markdown(text):
    text = outside_protected(text, unescape)
    return "\n".join(pad_cells(line) for line in text.split("\n"))


def yaml_quote(s):
    s = re.sub(r"(?<!\\)([%&#_$])", r"\\\1", s)
    return "'" + s.replace("'", "''") + "'"


def tblr_pass(blocks, docx, api, mode, long_rows):
    """표를 tabularray 원문으로 바꾼다. mode: auto(복잡한 표만) / tblr(모두) / pipe(안 바꿈).
    pandoc 의 Table 노드를 XML 의 같은 순서 표와 짝지어, 같은 자리에서 RawBlock 으로 치환한다.
    돌려주는 값: front matter 의 preamble 줄들."""
    if mode == "pipe":
        return []
    if docx2tblr is None:
        warn("docx2tblr.py 를 찾지 못해 tblr 표를 만들 수 없습니다.")
        return []
    ctx = docx2tblr.Context(docx, api, long_rows, prep=lambda bl: bl if args_keep_unicode[0] else greek_to_math(bl))
    found = []                                     # (목록, 위치)

    def walk(lst):
        for i, x in enumerate(lst):
            if isinstance(x, dict):
                if x.get("t") == "Table":
                    found.append((lst, i))
                elif x.get("t") != "Note":
                    for v in x.values():
                        walk(v if isinstance(v, list) else [v]) if isinstance(v, (list, dict)) else None
            elif isinstance(x, list):
                walk(x)
    walk(blocks)
    if len(found) != len(ctx.tables):
        warn(f"문서 XML 의 표({len(ctx.tables)}개)와 pandoc 의 표({len(found)}개)가 맞지 않아(글상자 속 표 등) 표를 tblr 로 바꾸지 않았습니다.")
        return []
    done = 0
    for k in reversed(range(len(found))):
        lst, i = found[k]
        table = lst[i]
        why = docx2tblr.complexity(table)
        if mode == "auto" and not why:
            continue
        cap = []
        if table["c"][1][1]:
            cap = strip_prefix(table["c"][1][1][0].get("c", []), TABLE_CAP_RE)
        elif i > 0 and lst[i - 1].get("t") == "Para" and TABLE_CAP_RE.match(stringify(lst[i - 1])):
            cap = strip_prefix(lst[i - 1]["c"], TABLE_CAP_RE)
        tex = docx2tblr.table_tex(ctx, ctx.tables[k], table, cap)
        if tex is None:
            continue
        if cap and not table["c"][1][1]:
            lst.pop(i - 1)
            i -= 1
        lst[i] = raw(tex)
        done += 1
        if mode == "auto":
            warn(f"{k + 1}번째 표는 복잡해서({why}) tabularray 로 냈습니다.")
    return (["\\usepackage{tabularray}"] + ctx.preamble) if done else []


def front_matter(meta, cls, preamble=()):
    lines = ["---"]
    for key in ("title", "subtitle", "author", "date"):
        if meta.get(key):
            lines.append(f"{key}: {yaml_quote(meta[key])}")
    lines.append(f"class: {cls}")
    if meta.get("title"):
        lines.append("maketitle: true")
        if not meta.get("date"):
            lines.append("date: ''")
    if preamble:
        lines += ["preamble+: |"] + ["  " + p for p in preamble]
    lines += ["mappingrule: |", "  tilde: pandoc", "  wavedash: 301C", "---", "", ""]
    return "\n".join(lines)


def meta_text(value):
    if value["t"] == "MetaList":
        return ", ".join(meta_text(v) for v in value["c"])
    if value["t"] == "MetaString":
        return value["c"]
    return stringify(value["c"]).strip()


def convert(docx, out, args):
    outdir = out.parent if out else Path.cwd()
    stem = out.stem if out else docx.stem
    media = f"{stem}_media"
    cmd = [str(docx.resolve()), "-f", "docx+styles", "-t", "json"]
    # 표준 출력으로 낼 때도 글에 그림 링크가 있으므로 그림은 꺼내야 한다
    cmd.append(f"--extract-media={media}")
    doc = json.loads(pandoc(cmd, cwd=outdir))
    styles = {}
    top, toc = replace_toc(doc["blocks"], args.documentclass)
    blocks = unwrap(top, styles)
    meta = {k: meta_text(v) for k, v in unwrap(doc["meta"], {}).items()
            if k in ("title", "subtitle", "author", "date")}
    api = doc["pandoc-api-version"]

    author_styles = {s.lower() for s in (*AUTHOR_STYLES, *args.author_style)}
    blocks = take_front(blocks, styles, meta, author_styles)
    args_keep_unicode[0] = args.keep_unicode
    preamble = tblr_pass(blocks, docx, api, args.table, args.long_table_rows)
    if args.headings == "auto":
        blocks = guess_headings(blocks, meta)
    fix_lists(blocks)
    if not args.keep_unicode:
        blocks = greek_to_math(blocks)
    blocks = hoist(blocks)
    set_images(blocks, text_width_inches(docx))
    blocks = figure_captions(blocks)
    blocks = table_captions(blocks, api, args.long_table_rows)
    for b in walk_tables(blocks):
        plain_cells(b["c"][3:])

    body = pandoc(["-f", "json", "-t", WRITER + "+raw_attribute", "--wrap=none"],
                  json.dumps({"pandoc-api-version": api, "meta": {}, "blocks": blocks}))
    # RawBlock("markdown") 이 ```{=markdown} 울타리로 나오면 벗긴다
    body = re.sub(r"(?ms)^```+ ?\{=markdown\}\n(.*?)\n```+$", r"\1", body)
    body = fix_markdown(body)
    body = re.sub(r'\{width="(\d+)%"\}',
                  lambda m: "{width=%g\\linewidth}" % (int(m[1]) / 100), body)
    # 표 속성 줄은 표 마지막 줄 바로 다음에 있어야 한다
    body = re.sub(r"(?m)^([|+].*)\n\n(\{env=long[^\n]*\})$", r"\1\n\2", body)
    return front_matter(meta, args.documentclass, preamble) + body


def main():
    p = argparse.ArgumentParser(description="docx 를 ndhmd4tex 용 마크다운으로 바꿉니다.")
    p.add_argument("docx", type=Path)
    p.add_argument("-o", "--output", type=Path, help="출력 파일 (없으면 표준 출력, 그림은 현재 폴더에 꺼냄)")
    p.add_argument("-V", "--version", action="version", version=__version__)
    p.add_argument("--class", dest="documentclass", default="oblivoir")
    p.add_argument("--headings", choices=("auto", "style"), default="auto",
                   help="auto: 제목 스타일이 없으면 굵은 문단으로 추정 (기본)")
    p.add_argument("--author-style", action="append", default=[], metavar="이름",
                   help="저자·날짜로 볼 문단 스타일 이름 (여러 번 가능)")
    p.add_argument("--long-table-rows", type=int, default=30, metavar="N",
                   help="행이 N 개 이상이면 longtblr (0 이면 끔)")
    p.add_argument("--table", choices=("auto", "pipe", "tblr"), default="auto",
                   help="auto: 보통 표는 마크다운(pipe/grid), 복잡한 표(그림·중첩 표·칸 안 목록)만 tabularray / "
                        "pipe: 모두 마크다운 / tblr: 모든 표를 tabularray (테두리·바탕색·병합 보존)")
    p.add_argument("--keep-unicode", action="store_true", help="그리스 문자를 수식으로 바꾸지 않음")
    args = p.parse_args()
    if not args.docx.is_file():
        sys.exit(f"파일이 없습니다: {args.docx}")
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
    result = convert(args.docx, args.output, args)
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    else:
        sys.stdout.write(result)
    for w in dict.fromkeys(warnings):
        print("[docx2ndhmd] 주의:", w, file=sys.stderr)


if __name__ == "__main__":
    main()
