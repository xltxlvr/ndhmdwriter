#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ndh-chart — ```external 블록의 자료로 차트(PDF·PNG·SVG)를 그린다. matplotlib 필요.

    external:
      chart:
        run: "python3 ndh-chart.py %(src)s %(out)s"
        ext: txt
        result: pdf
        deps: [ndh-chart.py]        # data: 로 읽는 파일도 여기에 적는다

ndhmdWriter 의 조각 그림 종류로도 쓴다(README.md 참고).

블록: 앞쪽에 `이름: 값` 설정, 이어서 CSV 자료(이름, 값[, 값 …]).
"""

import argparse
import csv
import io
import os
import sys

__version__ = "0.2.0"

TYPES = ("pie", "donut", "bar", "hbar", "stacked", "line", "area", "scatter")
KEYS = ("type", "title", "xlabel", "ylabel", "unit", "size", "values", "legend",
        "colors", "sort", "data", "font", "ymin", "ymax")
PALETTE = ["#257de0", "#f47230", "#00b894", "#f2a600", "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]
GRAYS = ["#333333", "#999999", "#cccccc", "#666666", "#e4e4e4", "#000000", "#b3b3b3", "#808080"]
HATCHES = ["", "///", "", "...", "", "\\\\\\", "xx", "++"]
INK, MUTED, GRID = "#191919", "#666666", "#dddddd"
KOREAN_FONTS = ["Apple SD Gothic Neo", "AppleGothic", "Malgun Gothic", "NanumGothic",
                "NanumBarunGothic", "Noto Sans CJK KR", "Noto Sans KR", "Noto Sans CJK JP"]


class ChartError(Exception):
    pass


def number(text):
    t = text.strip().replace(",", "").rstrip("%").strip()
    if t in ("", "-"):
        return None
    return float(t)


def is_number(text):
    try:
        number(text)
        return True
    except ValueError:
        return False


def read_text(path):
    with open(path, "rb") as f:
        raw = f.read()
    for enc in ("utf-8-sig", "cp949"):
        try:
            return raw.decode(enc)
        except UnicodeDecodeError:
            pass
    raise ChartError(f"{path}: UTF-8 도 CP949 도 아닙니다")


def read_sheet(path, sheet):
    """xlsx 의 한 시트를 글자 칸의 줄들로(수식은 저장된 계산값)."""
    try:
        import openpyxl
    except ImportError:
        raise ChartError("xlsx 를 읽으려면 openpyxl 이 필요합니다 (pip install openpyxl)")
    book = openpyxl.load_workbook(path, read_only=True, data_only=True)
    try:
        if sheet and sheet not in book.sheetnames:
            raise ChartError(f"{path}: 시트 {sheet!r} 이(가) 없습니다 ({', '.join(book.sheetnames)})")
        ws = book[sheet] if sheet else book.worksheets[0]
        rows = [["" if v is None else str(v) for v in r] for r in ws.iter_rows(values_only=True)]
    finally:
        book.close()
    # 오른쪽의 빈 열은 버린다
    width = max((i + 1 for r in rows for i, c in enumerate(r) if c.strip()), default=0)
    return [r[:width] for r in rows]


def find_data(name):
    """data: 파일. 지금 폴더에 없으면 Writer(조각 그림)가 알려 주는 검색 폴더에서 찾는다
    — 조각 그림은 임시 폴더에서 돌고, 그림 폴더·작업공간은 GNUPLOT_LIB 에 담겨 온다."""
    if os.path.isfile(name) or os.path.isabs(name):
        return name
    for d in os.environ.get("GNUPLOT_LIB", "").split(os.pathsep):
        if d and os.path.isfile(os.path.join(d, name)):
            return os.path.join(d, name)
    raise ChartError(f"자료 파일이 없습니다: {name}")


def parse(source):
    """(설정, 계열 이름, 항목 이름, 계열별 값)"""
    opts, lines = {}, source.replace("\r", "").split("\n")
    i = 0
    while i < len(lines):
        line = lines[i].strip()
        key, colon, value = line.partition(":")
        if line and not line.startswith("#"):
            if not (colon and key.strip().lower() in KEYS):
                if colon and "," not in line:
                    raise ChartError(f"모르는 설정입니다: {key.strip()!r} (쓸 수 있는 것: {', '.join(KEYS)})")
                break
            opts[key.strip().lower()] = value.strip()
        i += 1
    table_text = "\n".join(lines[i:])
    if "data" in opts:
        if table_text.strip():
            raise ChartError("data: 로 파일을 읽을 때는 블록에 자료를 적지 않습니다")
        name, _bang, sheet = opts["data"].partition("!")
        name = find_data(name)
        if name.lower().endswith((".xlsx", ".xlsm")):
            raw = read_sheet(name, sheet)
        else:
            raw = csv.reader(io.StringIO(read_text(name)),
                             delimiter="\t" if name.lower().endswith(".tsv") else ",", skipinitialspace=True)
    else:
        raw = csv.reader(io.StringIO(table_text), skipinitialspace=True)
    rows = [[c.strip() for c in r] for r in raw
            if any(c.strip() for c in r) and not r[0].lstrip().startswith("#")]
    if not rows or len(rows[0]) < 2:
        raise ChartError("자료가 없습니다. `이름, 값` 꼴의 줄을 적으십시오")
    header = None
    if not all(is_number(c) for c in rows[0][1:]) or (opts.get("type") == "scatter" and not is_number(rows[0][0])):
        header, rows = rows[0], rows[1:]
    if not rows:
        raise ChartError("열 이름 아래에 자료가 없습니다")
    width = len(header or rows[0])
    names, series = [], [[] for _ in range(width - 1)]
    for r in rows:
        if len(r) != width:
            raise ChartError(f"칸 수가 다릅니다: {', '.join(r)} (필요한 칸 {width}). "
                             f"값에 쉼표가 있으면 \"1,200\" 처럼 따옴표로 묶으십시오")
        names.append(r[0])
        for s, cell in zip(series, r[1:]):
            if not is_number(cell):
                raise ChartError(f"수가 아닙니다: {cell!r} ({r[0]})")
            s.append(number(cell))
    labels = header[1:] if header else [""] * (width - 1)
    if len(series) > len(PALETTE):
        raise ChartError(f"계열은 {len(PALETTE)}개까지입니다. 표를 나누거나 합치십시오")
    return opts, labels, names, series


def flag(opts, key, default):
    v = opts.get(key, "").lower()
    return default if v in ("", "auto") else v in ("on", "yes", "true", "1")


def pick_font(wanted):
    from matplotlib import font_manager
    have = {f.name for f in font_manager.fontManager.ttflist}
    if wanted:
        if os.path.isfile(wanted):
            font_manager.fontManager.addfont(wanted)
            return font_manager.FontProperties(fname=wanted).get_name()
        if wanted not in have:
            raise ChartError(f"글꼴을 찾지 못했습니다: {wanted}")
        return wanted
    return next((n for n in KOREAN_FONTS if n in have), None)


def is_cff(path):
    """CFF 윤곽(OTF) 글꼴인가. 이런 글꼴은 PDF 에 TrueType(42)으로 넣을 수 없다."""
    with open(path, "rb") as f:
        head = f.read(16)
        if head[:4] == b"ttcf":
            f.seek(int.from_bytes(head[12:16], "big"))
            head = f.read(4)
    return head[:4] == b"OTTO"


def fmt(v, unit):
    s = f"{v:,.0f}" if v == int(v) else f"{v:,.2f}".rstrip("0")
    return s + unit


def draw(opts, labels, names, series, out):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib import font_manager
    from matplotlib.ticker import FuncFormatter

    kind = opts.get("type", "bar").lower()
    if kind not in TYPES:
        raise ChartError(f"type: {kind} 은(는) 없습니다 ({', '.join(TYPES)})")
    font = pick_font(opts.get("font"))
    if font:
        plt.rcParams["font.family"] = [font, "DejaVu Sans"]
    cff = bool(font) and is_cff(font_manager.findfont(font))
    plt.rcParams.update({"axes.unicode_minus": False, "pdf.fonttype": 3 if cff else 42,
                         "svg.fonttype": "path", "font.size": 10, "text.color": INK,
                         "axes.labelcolor": MUTED, "xtick.color": MUTED, "ytick.color": MUTED,
                         "hatch.linewidth": 0.6, "text.parse_math": False})
    try:
        w, h = (float(x) / 2.54 for x in opts.get("size", "12x8").lower().split("x"))
    except ValueError:
        raise ChartError("size: 는 12x8 처럼 적습니다(단위 cm)")
    gray = opts.get("colors", "").lower() in ("gray", "grey")
    if opts.get("colors") and not gray:
        colors = [c.strip() for c in opts["colors"].split(",")]
    else:
        colors = GRAYS if gray else PALETTE
    unit = opts.get("unit", "")
    show = flag(opts, "values", kind in ("pie", "donut", "bar", "hbar"))
    sort = opts.get("sort", "").lower()
    if sort in ("asc", "desc"):
        order = sorted(range(len(names)), key=lambda i: series[0][i] or 0, reverse=sort == "desc")
        names = [names[i] for i in order]
        series = [[s[i] for i in order] for s in series]
    fig, ax = plt.subplots(figsize=(w, h), layout="constrained")

    def style(i):
        return {"color": colors[i % len(colors)], "hatch": HATCHES[i % len(HATCHES)] if gray else None}

    if kind in ("pie", "donut"):
        if len(series) > 1:
            raise ChartError("pie·donut 은 값 열이 하나여야 합니다")
        pairs = [(n, v) for n, v in zip(names, series[0]) if v]
        if any(v < 0 for _, v in pairs) or not pairs:
            raise ChartError("pie·donut 에는 양수 값이 필요합니다")
        if len(pairs) > len(PALETTE):       # 색을 돌려 쓰지 않고 나머지를 '기타'로 합친다
            pairs = pairs[:len(PALETTE) - 1] + [("기타", sum(v for _, v in pairs[len(PALETTE) - 1:]))]
        total = sum(v for _, v in pairs)
        def label(n, v):
            pct = f"{v / total:.0%}"
            text = fmt(v, unit)
            return f"{n}\n{text}" if unit == "%" and text == pct else f"{n}\n{text} ({pct})"

        names_full = [label(n, v) if show else n for n, v in pairs]
        crowded = any(v / total < 0.04 for _, v in pairs)   # 좁은 조각이 있으면 이름표가 겹친다
        wedges = ax.pie(
            [v for _, v in pairs], startangle=90, counterclock=False,
            colors=[colors[i % len(colors)] for i in range(len(pairs))],
            wedgeprops={"edgecolor": "white", "linewidth": 1.5, **({"width": 0.42} if kind == "donut" else {})},
            labels=None if crowded else names_full,
            labeldistance=1.12)[0]
        if crowded or flag(opts, "legend", False):
            fig.legend(wedges, [t.replace("\n", "  ") for t in names_full], loc="outside right center",
                       frameon=False)
        if gray:
            for i, wd in enumerate(wedges):
                wd.set_hatch(HATCHES[i % len(HATCHES)])
        ax.set_aspect("equal")
    else:
        xs = list(range(len(names)))
        if kind == "scatter":
            try:
                x = [number(n) for n in names]
            except ValueError:
                raise ChartError("scatter 의 첫 열은 수여야 합니다")
            for i, s in enumerate(series):
                ax.scatter(x, s, s=36, color=colors[i % len(colors)], marker="osD^vP*X"[i],
                           edgecolors="white", linewidths=1, label=labels[i])
        elif kind in ("line", "area"):
            for i, s in enumerate(series):
                y = [float("nan") if v is None else v for v in s]
                ax.plot(xs, y, color=colors[i % len(colors)], linewidth=2, marker="osD^vP*X"[i],
                        markersize=5, linestyle=["-", "--", "-.", ":"][i % 4] if gray else "-", label=labels[i])
                if kind == "area":
                    ax.fill_between(xs, y, color=colors[i % len(colors)], alpha=0.15, linewidth=0)
                if show:
                    for xi, v in zip(xs, s):
                        if v is not None:
                            ax.annotate(fmt(v, unit), (xi, v), xytext=(0, 5), textcoords="offset points",
                                        ha="center", fontsize=8, color=MUTED)
        else:
            horizontal, stacked = kind == "hbar", kind == "stacked"
            thick = 0.7 if stacked or len(series) == 1 else 0.8 / len(series)
            base = [0.0] * len(names)
            neg = [0.0] * len(names)
            for i, s in enumerate(series):
                v = [x or 0 for x in s]
                pos = xs if stacked else [x + (i - (len(series) - 1) / 2) * thick for x in xs]
                start = [base[k] if v[k] >= 0 else neg[k] for k in xs] if stacked else None
                kw = dict(edgecolor="white", linewidth=1, label=labels[i], **style(i))
                bars = (ax.barh(pos, v, height=thick, left=start, **kw) if horizontal
                        else ax.bar(pos, v, width=thick, bottom=start, **kw))
                if stacked:
                    base = [b + max(x, 0) for b, x in zip(base, v)]
                    neg = [b + min(x, 0) for b, x in zip(neg, v)]
                if show:
                    ax.bar_label(bars, labels=["" if x is None or (stacked and not x) else fmt(x, unit) for x in s],
                                 label_type="center" if stacked else "edge", padding=0 if stacked else 2,
                                 fontsize=8, color=INK,
                                 **({"bbox": dict(fc="white", ec="none", pad=1)} if stacked else {}))
        if kind != "scatter":
            if kind == "hbar":
                ax.set_yticks(xs, names)
                ax.invert_yaxis()
            else:
                ax.set_xticks(xs, names)
        for side in ("top", "right"):
            ax.spines[side].set_visible(False)
        for side in ("left", "bottom"):
            ax.spines[side].set_color("#aaaaaa")
        value_axis = ax.xaxis if kind == "hbar" else ax.yaxis
        value_axis.set_major_formatter(FuncFormatter(lambda v, _p: fmt(round(v, 6), unit)))
        ax.grid(axis="x" if kind == "hbar" else "y", color=GRID, linewidth=0.6)
        ax.set_axisbelow(True)
        ax.tick_params(length=0)
        if kind != "scatter":
            ax.margins(**({"x": 0.12} if kind == "hbar" else {"y": 0.12}))
        lo, hi = opts.get("ymin"), opts.get("ymax")
        if lo or hi:
            (ax.set_xlim if kind == "hbar" else ax.set_ylim)(number(lo) if lo else None, number(hi) if hi else None)
        ax.set_xlabel(opts.get("xlabel", ""))
        ax.set_ylabel(opts.get("ylabel", ""))
        if flag(opts, "legend", len(series) > 1) and any(labels):
            fig.legend(loc="outside lower center", ncols=min(len(series), 4), frameon=False)
    if opts.get("title"):
        fig.suptitle(opts["title"], fontsize=12, fontweight="bold")
    # 같은 입력이면 같은 파일이 나오도록 날짜를 넣지 않는다
    meta = {"CreationDate": None} if out.lower().endswith(".pdf") else None
    fig.savefig(out, dpi=200, metadata=meta)
    plt.close(fig)


def main(argv=None):
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(prog="ndh-chart", description="자료로 차트를 그린다.")
    ap.add_argument("source", help="블록 내용 파일")
    ap.add_argument("out", help="결과 파일(.pdf .png .svg)")
    ap.add_argument("--version", action="version", version=__version__)
    a = ap.parse_args(argv)
    try:
        draw(*parse(read_text(a.source)), a.out)
    except ImportError as e:
        print(f"ndh-chart: matplotlib 이 필요합니다 (pip install matplotlib): {e}", file=sys.stderr)
        return 1
    except (ChartError, OSError, ValueError) as e:
        print(f"ndh-chart: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
