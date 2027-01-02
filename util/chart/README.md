# ndh-chart — 자료로 차트를 그리는 도구

적은 자료(또는 CSV·TSV·xlsx 파일)로 차트를 그린다. 쓰는 길이 둘이다.

- **A. ndhmdWriter 의 조각 그림** — 창에서 자료를 적고 미리 본 뒤 그림으로 삽입한다.
- **B. ndhmd4tex 의 external 도구** — 원고의 ` ```external ` 블록을 컴파일할 때 그린다.

Python 3 와 matplotlib 이 필요하다(xlsx 를 읽으려면 openpyxl 도).

```
pip install matplotlib openpyxl
```

블록 쓰는 법과 설정은 두 길이 같다(아래 "블록 쓰는 법", "설정").

## A. ndhmdWriter 에서 쓰기 (조각 그림)

[도구 ▶ 외부 도구]는 선택한 **글을 글로** 바꾸는 기능이라 그림을 만들 수 없다.
대신 **조각 그림**의 종류로 더한다. Writer 를 고칠 필요는 없다.

### 등록 (한 번)

1. `ndh-chart.py` 를 늘 둘 곳에 복사한다(책 폴더 바깥이어도 된다).
2. 환경설정 `컴파일·도구` 탭의 `조각 그림 종류` 칸에 `writer-kind.json` 의 내용을
   붙여 넣고 두 곳을 고친다.
   - `/경로/ndh-chart.py` → 복사한 파일의 전체 경로. Windows 에서도 `/` 를 쓴다
     (`C:/tools/ndh-chart.py`). JSON 에서 `\` 하나는 잘못이 된다.
   - Windows 에서는 `python3` → `python`.
3. 이미 다른 종류를 적어 두었다면 `{ … }` 항목만 그 목록에 더한다.

### 쓰기

1. **[도구 ▶ 조각 그림 만들기]** (`Ctrl+Alt+J`), `종류`에서 `차트`.
2. `소스` 칸에 자료를 적는다(처음에는 원 그래프 예제가 채워진다).
3. `미리보기`(`Ctrl+Enter`). 처음 한 번은 실행할 명령을 확인받는다.
4. `저장하고 삽입` — 그림 폴더에 `이름.pdf` 와 소스 `이름.chart` 가 생기고, 커서 자리에
   `![""](이름.pdf)` 가 들어간다. `HTML용 PNG도 만들기`를 켜 두면 PNG 도 생긴다.
5. 고칠 때는 그 그림 줄에 커서를 두고 `Ctrl+Alt+Shift+J`, 고친 뒤 `재생성`.

- `data: sales.csv` 처럼 읽는 파일은 **그림 폴더나 작업공간 폴더**에 둔다.
  하위 폴더에 있으면 `data: 자료/sales.csv` 처럼 작업공간 기준 경로로 적는다.
- 자료 파일을 고쳐도 그림은 저절로 바뀌지 않는다. 그림을 다시 열어 `재생성`한다.
- 캡션·폭은 원고의 그림 줄에서 준다: `![좋아하는 과일](이름.pdf){width=9cm}`.
- `--external` 옵션은 필요 없다. 원고에는 보통 그림만 남는다.
- `caption=`·`place=H` 는 B 방식의 펜스 옵션이라 여기서는 쓰지 않는다.

## B. ndhmd4tex 의 external 도구로 쓰기

```
ndhmd4tex chart.md --external --pdflua
```

### 등록

`ndh-chart.py` 를 원고와 같은 폴더에 두고 front matter 에 적는다.

```yaml
mappingrule+: |
  external:
    chart:
      run: "python3 ndh-chart.py %(src)s %(out)s"
      ext: txt
      result: pdf
      deps: [ndh-chart.py]
```

- Windows 에서는 `python3` 대신 `python` 을 쓴다.
- **`data:` 로 읽는 파일은 `deps` 에도 적는다.** 적지 않으면 파일을 고쳐도
  `_external/` 에 남은 옛 그림을 다시 쓴다.
- ndhmd2html 에서는 PDF 를 PNG 로 바꿔 쓴다(PySide6, pdftocairo, pdftoppm, gs 중 하나 필요).

## 블록 쓰는 법

위에는 `이름: 값` 설정을, 그 아래에는 자료를 CSV 로 적는다. A 방식에서는 펜스 안의 내용만
`소스` 칸에 적는다.

````markdown
```external tool=chart caption="좋아하는 과일"
type: pie
unit: 명
사과, 40
배, 30
```
````

계열이 둘 이상이면 첫 줄에 열 이름을 적는다.

```
type: bar
분기, 국내, 해외
1분기, 120, 80
2분기, 135, 95
```

## 설정

| 이름 | 뜻 | 기본값 |
|---|---|---|
| `type` | `pie` `donut` `bar` `hbar` `stacked` `line` `area` `scatter` | `bar` |
| `title` | 그림 안의 제목(캡션은 펜스의 `caption=`) | 없음 |
| `data` | 자료 파일. `표.csv`, `표.tsv`, `표.xlsx`, `표.xlsx!시트` | 블록에 적은 자료 |
| `unit` | 값 뒤에 붙일 단위(`명`, `%`) | 없음 |
| `size` | 가로x세로(cm) | `12x8` |
| `values` | 값 표시 `on`/`off` | 원·막대는 `on` |
| `legend` | 범례 `on`/`off` | 계열이 둘 이상이면 `on` |
| `sort` | `asc`/`desc`(첫 계열 기준) | 적은 순서 |
| `xlabel`, `ylabel` | 축 이름 | 없음 |
| `ymin`, `ymax` | 값 축의 범위 | 자동 |
| `colors` | `gray`(흑백, 무늬 사용) 또는 `#257de0, #f47230, …` | 기본 색 |
| `font` | 글꼴 이름 또는 글꼴 파일 경로 | 설치된 한글 글꼴 |

- 값에 천 단위 쉼표를 쓰려면 `"1,200"` 처럼 따옴표로 묶는다.
- 원 그래프의 항목이 여덟을 넘으면 뒤의 것들을 `기타`로 합친다. 큰 것부터
  남기려면 `sort: desc` 를 쓴다.
- 4% 미만의 조각이 있으면 이름표 대신 범례를 붙인다.
- `#` 으로 시작하는 줄은 주석이다.

LaTeX 에서 그림이 떠다니지 않게 하려면 preamble 에 `\usepackage{float}` 를 넣고
펜스에 `place=H` 를 적는다.
