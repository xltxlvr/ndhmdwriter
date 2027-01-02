---
class: article
mappingrule+: |
  external:
    chart:
      run: "python3 ndh-chart.py %(src)s %(out)s"
      ext: txt
      result: pdf
      deps: [ndh-chart.py, sales.csv, scores.xlsx]
preamble: |
  \usepackage{kotex}
  \usepackage{graphicx}
  \usepackage{float}
---

# 원 그래프

```external tool=chart caption="좋아하는 과일" place=H
type: pie
unit: 명
사과, 40
배, 30
포도, 18
감, 12
```

# 도넛

```external tool=chart caption="예산 비중" place=H
type: donut
unit: %
인건비, 52
재료비, 28
기타, 20
```

# 묶은 막대 (CSV 파일에서)

```external tool=chart caption="분기별 매출" place=H
type: bar
data: sales.csv
unit: 억
```

# 가로 막대

```external tool=chart caption="통학 수단" place=H
type: hbar
sort: desc
unit: 명
버스, 34
지하철, 41
도보, 17
자전거, 8
```

# 쌓은 막대와 꺾은선

```external tool=chart caption="누적 매출" place=H
type: stacked
data: sales.csv
```

```external tool=chart caption="추이" place=H
type: line
data: sales.csv
ylabel: 매출(억)
```

# 엑셀 시트에서

```external tool=chart caption="xlsx 에서 읽기" place=H
type: bar
data: scores.xlsx!중간
```

# 흑백 인쇄용

```external tool=chart caption="흑백" place=H
type: pie
colors: gray
A, 5
B, 4
C, 3
D, 2
```
