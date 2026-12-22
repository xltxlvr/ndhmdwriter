#!/usr/bin/env python3
"""docx2tblr: docx 의 표를 tabularray(tblr / longtblr) 코드로 바꾼다.

글(칸 안의 내용)은 pandoc 이 읽은 AST 에서 오고, 테두리·바탕색·세로 정렬·머리글 행·표 스타일은
docx 의 XML 에서 읽는다. docx2ndhmd 가 불러 쓰며(`Converter`), 단독으로 표 목록을 볼 수도 있다.
"""
import collections
import copy
import json
import re
import subprocess
import sys
import zipfile
from xml.etree import ElementTree as ET

__version__ = "0.0.2"

W = "http://schemas.openxmlformats.org/wordprocessingml/2006/main"


def q(tag):
    return "{%s}%s" % (W, tag)


def attr(el, name, default=None):
    return el.get(q(name), default) if el is not None else default


SIDES = {"top": "top", "left": "left", "start": "left", "bottom": "bottom", "right": "right",
         "end": "right", "insideH": "insideH", "insideV": "insideV"}
HALIGN = {"left": "l", "start": "l", "both": "l", "distribute": "l", "center": "c", "right": "r", "end": "r"}
VALIGN = {"top": "t", "center": "m", "bottom": "b"}
TWIP_MM = 25.4 / 1440


class Context:
    """docx 하나에 대한 공통 정보와, 표를 만들면서 모은 '필요한 것'."""

    def __init__(self, docx, api, long_rows=30, prep=None):
        self.api, self.long_rows = api, long_rows
        self.prep = prep or (lambda blocks: blocks)          # 칸 안 블록 목록을 미리 손질하는 함수(그리스 문자 -> 수식 등)
        self.preamble, self.warnings = [], []
        with zipfile.ZipFile(docx) as z:
            self.root = ET.fromstring(z.read("word/document.xml"))
            self.styles = (ET.fromstring(z.read("word/styles.xml")) if "word/styles.xml" in z.namelist() else None)
        self.parent = {c: p for p in self.root.iter() for c in p}
        self.textwidth_mm = self._textwidth()
        self.tables = self._top_level_tables()
        self.style_borders = {}

    def need(self, line):
        if line not in self.preamble:
            self.preamble.append(line)

    def warn(self, msg):
        if msg not in self.warnings:
            self.warnings.append(msg)

    def _textwidth(self):
        sect = next(self.root.iter(q("sectPr")), None)
        try:
            size, mar = sect.find(q("pgSz")), sect.find(q("pgMar"))
            return (int(attr(size, "w")) - int(attr(mar, "left")) - int(attr(mar, "right"))) * TWIP_MM
        except (AttributeError, TypeError, ValueError):
            return 159.0

    def _top_level_tables(self):
        out = []
        for t in self.root.iter(q("tbl")):
            node, ok = self.parent.get(t), True
            while node is not None:
                if node.tag in (q("tc"), q("txbxContent")) or node.tag.endswith("}Fallback"):
                    ok = False
                    break
                node = self.parent.get(node)
            if ok:
                out.append(t)
        return out

    # -- 문단 스타일의 가로 정렬 (basedOn 을 따라가며, 스타일이 없으면 기본 문단 스타일)
    def style_jc(self, style_id, depth=0):
        if self.styles is None or depth > 8:
            return None
        key = ("jc", style_id)
        if key in self.style_borders:
            return self.style_borders[key]
        found = None
        for st in self.styles.iter(q("style")):
            hit = attr(st, "styleId") == style_id if style_id else (attr(st, "type") == "paragraph" and attr(st, "default") == "1")
            if hit:
                jc = st.find(q("pPr") + "/" + q("jc")) if st.find(q("pPr")) is not None else None
                found = attr(jc, "val") if jc is not None else self.style_jc(attr(st.find(q("basedOn")), "val"), depth + 1) if st.find(q("basedOn")) is not None else None
                break
        self.style_borders[key] = found
        return found

    # -- 표 스타일의 테두리 (basedOn 을 따라가며)
    def table_style_borders(self, style_id, depth=0):
        if not style_id or self.styles is None or depth > 5:
            return {}
        if style_id in self.style_borders:
            return self.style_borders[style_id]
        found = {}
        for st in self.styles.iter(q("style")):
            if attr(st, "styleId") == style_id:
                found = dict(self.table_style_borders(attr(st.find(q("basedOn")), "val"), depth + 1))
                found.update(parse_borders(st.find(q("tblPr") + "/" + q("tblBorders"))
                                           if st.find(q("tblPr")) is not None else None))
        self.style_borders[style_id] = found
        return found


def parse_borders(el):
    """tblBorders / tcBorders -> {변: None(선 없음) | (종류, 굵기 mm, 색)}"""
    out = {}
    if el is None:
        return out
    for child in el:
        name = SIDES.get(child.tag.rsplit("}", 1)[-1])
        if not name:
            continue
        val = attr(child, "val", "nil")
        if val in ("nil", "none"):
            out[name] = None
            continue
        sz = int(attr(child, "sz", "4") or 4)
        color = (attr(child, "color", "000000") or "000000").upper()
        out[name] = (val, round(max(sz / 8 * 0.3528, 0.05), 2), "000000" if color == "AUTO" else color)
    return out


class XCell:
    pass


def parse_table(tbl, ctx):
    """w:tbl -> 격자 열 너비(twips), 행 목록. 행마다 {hdr, cells[XCell]}."""
    grid = [int(attr(g, "w", "0")) for g in tbl.find(q("tblGrid"))] if tbl.find(q("tblGrid")) is not None else []
    tpr = tbl.find(q("tblPr"))
    borders = dict(ctx.table_style_borders(attr(tpr.find(q("tblStyle")), "val") if tpr is not None else None))
    borders.update(parse_borders(tpr.find(q("tblBorders")) if tpr is not None else None))
    mar = {}
    cm = tpr.find(q("tblCellMar")) if tpr is not None else None
    if cm is not None:
        for e in cm:
            try:
                mar[e.tag.rsplit("}", 1)[-1]] = int(attr(e, "w", "0")) * TWIP_MM
            except ValueError:
                pass
    ctx.last_margins = mar
    rows = []
    for tr in tbl.findall(q("tr")):
        pr = tr.find(q("trPr"))
        x = int(attr(pr.find(q("gridBefore")), "val", "0")) if pr is not None and pr.find(q("gridBefore")) is not None else 0
        row = {"hdr": pr is not None and pr.find(q("tblHeader")) is not None, "cells": []}
        for tc in tr.findall(q("tc")):
            cpr = tc.find(q("tcPr"))
            c = XCell()
            c.el, c.x = tc, x
            c.cs = int(attr(cpr.find(q("gridSpan")), "val", "1")) if cpr is not None and cpr.find(q("gridSpan")) is not None else 1
            vm = cpr.find(q("vMerge")) if cpr is not None else None
            c.vmerge = None if vm is None else ("restart" if attr(vm, "val") == "restart" else "cont")
            shd = cpr.find(q("shd")) if cpr is not None else None
            fill = (attr(shd, "fill") or "").upper() if shd is not None else ""
            c.fill = fill if re.fullmatch(r"[0-9A-F]{6}", fill) else None
            c.borders = parse_borders(cpr.find(q("tcBorders")) if cpr is not None else None)
            va = cpr.find(q("vAlign")) if cpr is not None else None
            c.valign = VALIGN.get(attr(va, "val"), "t") if va is not None else "t"
            votes = collections.Counter()
            for p in tc.findall(q("p")):
                ppr = p.find(q("pPr"))
                jc = ppr.find(q("jc")) if ppr is not None else None
                val = attr(jc, "val") if jc is not None else ctx.style_jc(attr(ppr.find(q("pStyle")), "val") if ppr is not None and ppr.find(q("pStyle")) is not None else None)
                n = len("".join(t.text or "" for t in p.iter(q("t"))).strip())
                if n:
                    votes[HALIGN.get(val, "l")] += n
            c.align = votes.most_common(1)[0][0] if votes else None
            c.rs = 1
            row["cells"].append(c)
            x += c.cs
        rows.append(row)
    nc = max([c.x + c.cs for r in rows for c in r["cells"]] + [len(grid)])
    while len(grid) < nc:
        grid.append(grid[-1] if grid else 2000)
    for r, row in enumerate(rows):                       # 세로 병합의 높이
        for c in row["cells"]:
            if c.vmerge == "restart":
                k = r + 1
                while k < len(rows) and any(d.x == c.x and d.vmerge == "cont" for d in rows[k]["cells"]):
                    k += 1
                c.rs = k - r
    return grid, rows, borders, nc


# ---------------------------------------------------------------- AST 쪽

def ast_rows(table):
    """pandoc Table -> 행 목록 (머리, 본문 안의 머리, 본문, 꼬리 순). 행 = 칸 목록."""
    _, _, _, head, bodies, foot = table["c"]
    rows = list(head[1])
    for body in bodies:
        rows += list(body[2]) + list(body[3])
    rows += list(foot[1])
    return [r[1] for r in rows]


def has_table(blocks):
    return any(b["t"] == "Table" for b in blocks)


def complexity(table):
    """표준 pipe/grid 표로는 담기 어려운 이유를 돌려준다(없으면 '')."""
    why = set()

    def walk(node):
        if isinstance(node, list):
            for x in node:
                walk(x)
        elif isinstance(node, dict):
            t = node.get("t")
            if t == "Image":
                why.add("칸 안의 그림")
            elif t in ("BulletList", "OrderedList", "BlockQuote", "CodeBlock", "DefinitionList", "LineBlock"):
                why.add("칸 안의 목록·인용·코드")
            elif t == "Table" and node is not table:
                why.add("중첩 표")
            for v in node.values():
                walk(v)
    for row in ast_rows(table):
        for cell in row:
            walk(cell[4])
    cols = len(table["c"][2])
    if cols > 12:
        why.add(f"열이 {cols}개")
    return ", ".join(sorted(why))


# ---------------------------------------------------------------- 칸 글을 LaTeX 로

def prepare(node, ctx):
    """칸 안 AST 를 LaTeX 로 내기 좋게 손질한다: 그림→includegraphics, 각주→괄호 글, 곧은 따옴표."""
    if isinstance(node, list):
        out = []
        for x in node:
            if isinstance(x, dict) and x.get("t") == "Image":
                out.append(image_tex(x, ctx))
            elif isinstance(x, dict) and x.get("t") == "Note":
                text = " ".join(stringify(x["c"]).split())
                ctx.warn("표 안의 각주는 위첨자 괄호 글로 풀었습니다.")
                out.append({"t": "Superscript", "c": [{"t": "Str", "c": f"({text})"}]})
            else:
                out.append(prepare(x, ctx))
        return out
    if isinstance(node, dict):
        if node.get("t") == "Str":
            node["c"] = node["c"].replace("\u223c", "\u301c")
            node["c"] = re.sub(r'(^|[(\[{<])"', "\\1\u201c", node["c"]).replace('"', "\u201d")
            node["c"] = re.sub(r"(^|[(\[{<])'", "\\1\u2018", node["c"]).replace("'", "\u2019")
        else:
            for k, v in node.items():
                node[k] = prepare(v, ctx)
    return node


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
    return stringify(c) if c is not None else ""


UNIT_IN = {"in": 1.0, "cm": 1 / 2.54, "mm": 1 / 25.4, "px": 1 / 96, "pt": 1 / 72.27, "emu": 1 / 914400}
LATEX_IMAGE_EXT = (".png", ".jpg", ".jpeg", ".pdf")


def image_tex(img, ctx):
    attrs, _, (src, _) = img["c"]
    given = dict(attrs[2]).get("width", "")
    m = re.fullmatch(r"([\d.]+)(%|in|cm|mm|px|pt)", given)
    if not src.lower().endswith(LATEX_IMAGE_EXT):
        ctx.warn(f"표 안의 그림 {src.rsplit('/', 1)[-1]} 는 LaTeX 가 읽지 못하는 형식이라 자리 표시 상자로 대신했습니다.")
        return {"t": "RawInline", "c": ["latex", r"\fbox{[그림 %s]}" % src.rsplit("/", 1)[-1].replace("_", r"\_")]}
    ctx.need(r"\usepackage{graphicx}")
    if m:
        mm = (float(m[1]) / 100 * ctx.textwidth_mm) if m[2] == "%" else float(m[1]) * UNIT_IN[m[2]] * 25.4
        width = r"\dimexpr\ifdim %.1fmm>\linewidth\linewidth\else %.1fmm\fi\relax" % (mm, mm)
    else:
        width = r"0.9\linewidth"
    return {"t": "RawInline", "c": ["latex", r"\includegraphics[width=%s,keepaspectratio]{%s}" % (width, src)]}


SEP = "%%DOCX2TBLR-CELL%%"


def latex_texts(batches, ctx):
    """칸마다의 블록 목록 -> 칸마다의 LaTeX. pandoc 을 한 번만 부른다."""
    blocks = []
    for bl in batches:
        blocks += bl + [{"t": "RawBlock", "c": ["latex", SEP]}]
    doc = {"pandoc-api-version": ctx.api, "meta": {}, "blocks": blocks}
    r = subprocess.run(["pandoc", "-f", "json", "-t", "latex", "--wrap=none"], input=json.dumps(doc),
                       capture_output=True, text=True, encoding="utf-8")
    if r.returncode:
        raise RuntimeError(r.stderr)
    parts = r.stdout.split(SEP)
    return [p.strip() for p in parts[:len(batches)]]


def cell_text(tex, ctx):
    """pandoc 의 LaTeX 를 tblr 칸 한 줄로."""
    if r"\textsubscript" in tex:
        ctx.need(r"\providecommand{\textsubscript}[1]{\ensuremath{{}_{\text{#1}}}}")
    if r"\st{" in tex:
        ctx.need(r"\usepackage[normalem]{ulem}")
        tex = tex.replace(r"\st{", r"\sout{")
    paras = [" ".join(p.split()) for p in re.split(r"\n\s*\n", tex) if p.strip()]
    if re.search(r"\\begin\{(itemize|enumerate|description|quote)\}", tex):
        text = r" \par ".join(paras)
        if r"\tightlist" in text:
            ctx.need(r"\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}")
    elif len(paras) > 1:
        text = "{" + r" \\ ".join(paras) + "}"
    else:
        text = paras[0] if paras else ""
    def brace(m):          # 수식 안의 & 는 칸 나눔으로 읽히지 않게 중괄호로 감싼다
        return "{" + m[0] + "}" if "&" in m[0] else m[0]
    text = re.sub(r"\\\(.*?\\\)|\\\[.*?\\\]", brace, text, flags=re.S)
    if text.startswith(("[", "*")):
        text = "{}" + text
    return text


# ---------------------------------------------------------------- tblr 만들기

def runs(idx):
    out, i, idx = [], 0, sorted(idx)
    while i < len(idx):
        j = i
        while j + 1 < len(idx) and idx[j + 1] == idx[j] + 1:
            j += 1
        out.append("%d" % (idx[i] + 1) if i == j else "%d-%d" % (idx[i] + 1, idx[j] + 1))
        i = j + 1
    return ",".join(out)


def line_style(side, ctx):
    if not side:
        return None
    kind, wd, color = side
    parts = []
    if kind.startswith("double") or kind.startswith("triple") or kind.startswith("thick"):
        wd = round(max(wd * 2.5, 0.4), 2)
    elif kind in ("dashed", "dashSmallGap", "dashDotStroked", "dotDash", "dotDotDash"):
        parts.append("dashed")
    elif kind in ("dotted",):
        parts.append("dotted")
    parts.insert(0, "wd=%gmm" % wd)
    if color != "000000":
        ctx.need(r"\usepackage{xcolor}")
        ctx.need(r"\providecolor{docx%s}{HTML}{%s}" % (color, color))
        parts.append("docx" + color)
    return ", ".join(parts)


def edge_matrices(rows, borders, nr, nc, ctx):
    """격자 위치마다 그 자리 칸의 변 정의를 모아 수평선 H[y][x], 수직선 V[y][x] 를 만든다."""
    at = [[None] * nc for _ in range(nr)]
    for r, row in enumerate(rows):
        for c in row["cells"]:
            for x in range(c.x, min(c.x + c.cs, nc)):
                at[r][x] = c

    def resolve(cands, default):
        explicit = [s for s in cands if s is not False]            # False = 그 변을 적지 않음
        lines = [s for s in explicit if s]
        if lines:
            return max(lines, key=lambda s: s[1])
        if explicit:                                               # 명시적으로 '없음'
            return None
        return default

    H = [[None] * nc for _ in range(nr + 1)]
    V = [[None] * (nc + 1) for _ in range(nr)]
    for y in range(nr + 1):
        for x in range(nc):
            up, dn = (at[y - 1][x] if y > 0 else None), (at[y][x] if y < nr else None)
            cands = [up.borders.get("bottom", False) if up else False, dn.borders.get("top", False) if dn else False]
            default = borders.get("top" if y == 0 else "bottom" if y == nr else "insideH")
            H[y][x] = line_style(resolve(cands, default), ctx)
    for y in range(nr):
        for x in range(nc + 1):
            lf, rt = (at[y][x - 1] if x > 0 else None), (at[y][x] if x < nc else None)
            cands = [lf.borders.get("right", False) if lf else False, rt.borders.get("left", False) if rt else False]
            default = borders.get("left" if x == 0 else "right" if x == nc else "insideV")
            V[y][x] = line_style(resolve(cands, default), ctx)
    return H, V


def line_specs(H, V, nr, nc):
    out, groups = [], collections.OrderedDict()
    for y in range(nr + 1):
        by = collections.defaultdict(list)
        for x in range(nc):
            if H[y][x]:
                by[H[y][x]].append(x)
        for st, xs in by.items():
            groups.setdefault((st, runs(xs)), []).append(y)
    out += ["hline{%s}={%s}{%s}" % (",".join(str(y + 1) for y in ys), rr, st) for (st, rr), ys in groups.items()]
    groups = collections.OrderedDict()
    for x in range(nc + 1):
        by = collections.defaultdict(list)
        for y in range(nr):
            if V[y][x]:
                by[V[y][x]].append(y)
        for st, ys in by.items():
            groups.setdefault((st, runs(ys)), []).append(x)
    out += ["vline{%s}={%s}{%s}" % (",".join(str(x + 1) for x in xs), rr, st) for (st, rr), xs in groups.items()]
    return out


def build(ctx, xml_tbl, table, caption_tex="", depth=0):
    """XML 표와 같은 표의 pandoc AST 를 합쳐 tblr 문자열을 낸다. 짝이 안 맞으면 None."""
    grid, rows, borders, nc = parse_table(xml_tbl, ctx)
    mar = dict(ctx.last_margins)
    arows = ast_rows(table)
    if len(arows) != len(rows):
        ctx.warn(f"표의 행 수가 XML({len(rows)})과 pandoc({len(arows)})이 달라 tblr 로 바꾸지 못했습니다.")
        return None
    pairs = []                                            # (XCell, AST 칸)
    for r, (row, arow) in enumerate(zip(rows, arows)):
        real = [c for c in row["cells"] if c.vmerge != "cont"]
        if len(real) != len(arow):
            ctx.warn(f"표 {r + 1}행의 칸 수가 XML({len(real)})과 pandoc({len(arow)})이 달라 tblr 로 바꾸지 못했습니다.")
            return None
        for c, a in zip(real, arow):
            c.row = r
            pairs.append((c, a))
    nr = len(rows)
    # --- 칸 글
    batches = []
    for c, a in pairs:
        blocks = ctx.prep(copy.deepcopy(a[4]))
        nested = [b for b in c.el.findall(q("tbl"))]
        out = []
        for b in blocks:
            if b["t"] == "Table" and nested:
                inner = build(ctx, nested.pop(0), b, "", depth + 1)
                out.append({"t": "RawBlock", "c": ["latex", inner or ""]} if inner else b)
            else:
                out.append(prepare(b, ctx))
        batches.append(out)
    texts = [cell_text(t, ctx) for t in latex_texts(batches, ctx)]
    text_of = {id(c): t for (c, _), t in zip(pairs, texts)}
    for c, a in pairs:
        c.rs = max(c.rs, a[2])
        c.cs = max(c.cs, a[3]) if a[3] > c.cs else c.cs
    # --- 열 정렬(단일 열 칸의 다수결)
    votes = [collections.Counter() for _ in range(nc)]
    for c, _ in pairs:
        if c.cs == 1 and c.align:
            votes[c.x][c.align] += 1
    colal = [v.most_common(1)[0][0] if v else "l" for v in votes]
    # --- 환경과 열 설정
    is_long = bool(depth == 0 and ctx.long_rows and nr >= ctx.long_rows)
    env = "longtblr" if depth == 0 and (is_long or caption_tex) else "tblr"
    name = "sub" * depth + "tblr" if depth else env
    if depth:
        ctx.need(r"\NewTblrEnviron{%s}" % name)
    total = sum(grid) or 1
    tot_mm = total * TWIP_MM
    has_list = any(re.search(r"\\begin\{(itemize|enumerate|description)\}", t) for t in texts)
    if has_list:       # X 열은 칸 너비를 먼저 재느라 칸 안에서 목록을 못 쓴다: 칸 너비를 mm 로 고정한 Q 열로
        avail = ctx.textwidth_mm if not depth else tot_mm
        scale = min(1.0, avail / tot_mm)
        spec = "".join("Q[%s,wd=%.1fmm]" % (colal[x], max(grid[x] * TWIP_MM * scale - 4.4, 5.0)) for x in range(nc))
        keys = ["colspec={%s}" % spec]
    else:
        spec = "".join("X[%s,co=%.2f]" % (colal[x], max(grid[x] / total * 100, 0.5)) for x in range(nc))
        width = r"width=\linewidth" if depth or tot_mm >= ctx.textwidth_mm * 0.98 else "width=%.1fmm" % tot_mm
        keys = ["colspec={%s}" % spec, width]
    hdr = 0
    if env == "longtblr":
        for row in rows:
            if row["hdr"]:
                hdr += 1
            else:
                break
        hdr = min(hdr, nr - 1)
        if hdr:
            keys.append("rowhead=%d" % hdr)
    # --- 칸 서식
    gv = collections.Counter(c.valign for c, _ in pairs).most_common(1)[0][0] if pairs else "t"
    keys.append("cells={valign=%s}" % gv)
    lr = [mar[k] for k in ("left", "start", "right", "end") if k in mar]
    if lr:
        keys.append("colsep=%.2fmm" % max(sum(lr) / len(lr), 0.3))
    tb = [mar[k] for k in ("top", "bottom") if k in mar]
    if tb:
        keys.append("rowsep=%.2fmm" % max(sum(tb) / len(tb), 0.2))             # 늘 적는다: tblr 기본은 기준선 맞춤이라 그림 옆 글이 아래로 내려간다
    sets = collections.defaultdict(list)
    for c, _ in pairs:
        d = []
        if c.align and c.align != colal[c.x] and c.cs == 1:
            d.append("halign=%s" % c.align)
        elif c.align and c.cs > 1:
            d.append("halign=%s" % c.align)
        if c.valign != gv:
            d.append("valign=%s" % c.valign)
        if c.fill:
            ctx.need(r"\usepackage{xcolor}")
            ctx.need(r"\providecolor{docx%s}{HTML}{%s}" % (c.fill, c.fill))
            d.append("bg=docx" + c.fill)
        if d:
            sets[", ".join(d)].append(c)
    for st, cs in sets.items():
        byrow = collections.defaultdict(list)
        for c in cs:
            byrow[c.row].append(c.x)
        rg = collections.OrderedDict()
        for r, xs in sorted(byrow.items()):
            rg.setdefault(tuple(sorted(xs)), []).append(r)
        for xs, rs in rg.items():
            keys.append("cell{%s}{%s}={%s}" % (runs(rs), runs(xs), st))
    spans = collections.defaultdict(list)
    for c, _ in pairs:
        if c.rs > 1 or c.cs > 1:
            o = (["r=%d" % c.rs] if c.rs > 1 else []) + (["c=%d" % c.cs] if c.cs > 1 else [])
            spans[",".join(o)].append(c)
    for st, cs in spans.items():
        byrow = collections.defaultdict(list)
        for c in cs:
            byrow[c.row].append(c.x)
        rg = collections.OrderedDict()
        for r, xs in sorted(byrow.items()):
            rg.setdefault(tuple(sorted(xs)), []).append(r)
        for xs, rs in rg.items():
            keys.append("cell{%s}{%s}={%s}{}" % (runs(rs), runs(xs), st))
    H, V = edge_matrices(rows, borders, nr, nc, ctx)
    keys += line_specs(H, V, nr, nc)
    # --- 행
    lines = []
    for r in range(nr):
        row = [""] * nc
        for c in rows[r]["cells"]:
            if c.vmerge != "cont" and c.x < nc:
                row[c.x] = text_of.get(id(c), "")
        lines.append(" & ".join(row).rstrip() + r" \\")
    cap = "[caption={%s}]" % caption_tex if (env == "longtblr" and caption_tex) else \
          ("[entry=none,label=none]" if env == "longtblr" else "")
    body = "\\begin{%s}%s{ %s }\n%s\n\\end{%s}" % (name, cap, ", ".join(keys), "\n".join(lines), name)
    return re.sub(r"\n[ \t]*\n", "\n", body)


def table_tex(ctx, xml_tbl, table, caption_inlines=None):
    """docx2ndhmd 가 부르는 입구: 표 하나 -> tblr/longtblr 원문(실패하면 None)."""
    cap = ""
    if caption_inlines:
        cap = latex_texts([[{"t": "Plain", "c": caption_inlines}]], ctx)[0]
        cap = " ".join(cap.split())
    try:
        return build(ctx, xml_tbl, table, cap)
    except (RuntimeError, ValueError, KeyError, IndexError) as e:
        ctx.warn(f"tblr 변환 실패({type(e).__name__}: {e}); 마크다운 표로 둡니다.")
        return None


def main():
    if len(sys.argv) != 2:
        sys.exit("사용: python3 docx2tblr.py 문서.docx   (표 목록을 보여 줍니다)")
    raw = subprocess.run(["pandoc", sys.argv[1], "-t", "json"], capture_output=True, text=True, check=True).stdout
    api = json.loads(raw)["pandoc-api-version"]
    ctx = Context(sys.argv[1], api)
    print(f"본문 표 {len(ctx.tables)}개 (XML 기준)")
    for i, t in enumerate(ctx.tables, 1):
        grid, rows, borders, nc = parse_table(t, ctx)
        merged = sum(1 for r in rows for c in r["cells"] if c.cs > 1 or c.vmerge)
        print(f"{i:3d}  {len(rows)}행 {nc}열  병합 {merged}  머리글 {sum(r['hdr'] for r in rows)}행")


if __name__ == "__main__":
    main()
