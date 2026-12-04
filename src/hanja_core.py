"""한자 변환 코어 — Qt 없이 쓰는 사전 조회와 후보 찾기.

사전은 libhangul 의 hanja.txt (`한글:한자:뜻풀이`, 파일 순서가 곧 빈도순)이다.
같은 꼴의 기호 사전 mssymbol.txt(`ㄱ:…:명칭`, 윈도 입력기의 ㄱ+한자 기호표)도 읽는다. 기호는
`kind = 1` 로 표시해 한자와 구별한다: 키는 자모(`ㄱ`)이고, 명칭(`로마숫자일` → ⅰ)은 훈음처럼
공백이 없어도 그대로 찾는다.
  · 음          `가`        → 可 家 加 歌 …
  · 단어        `국가`      → 國家 國歌
  · 훈음        `노래 가`   → 歌 哥          (뜻풀이가 `노래 가` 인 한자)

사전 DB(읽기 전용)와 사용자 DB(최근 기록)를 따로 둔다. 앱을 묶으면 설치 폴더는 읽기 전용이기
때문에, 만든 사전 DB 와 최근 기록은 쓸 수 있는 곳(사용자 폴더)에 둔다.

사용자 한자 사전(0.4.0)은 이 둘과 또 따로 JSON 파일(`hanja_custom.json`)에 둔다 — libhangul 에 없는
고유명사 따위를 사용자가 등록한다. 사전 DB 를 다시 만들어도 지워지지 않고, 같은 읽기의 후보에서
사용자 항목이 사전 항목보다 앞에 나온다.

Copyright (c) 2005,2006 Choe Hwanjin (hanja.txt, BSD), 2005-2014 (mssymbol.txt, BSD) — 사전 파일 첫머리의 문구를 지우지 말 것.
"""
import json
import os
import sqlite3

__version__ = "0.4.0"

SCHEMA_VERSION = 5
MAX_KEY = 12            # 커서 앞에서 거슬러 올라가 볼 최대 글자 수(공백 포함)


def _split_meanings(meaning):
    """`값 가, 값/성 가` → ["값 가", "값/성 가"]. 훈음 하나가 한 덩어리이다."""
    out = []
    for alt in meaning.split(","):
        alt = " ".join(alt.split())
        if alt:
            out.append(alt)
    return out


def dict_is_ready(db_path, want_symbols=False):
    """같은 버전의 사전 DB 가 있는지. want_symbols 인데 DB 에 기호가 없으면(기호 파일을 나중에
    둔 경우) 다시 만들어야 하므로 False."""
    if not os.path.isfile(db_path):
        return False
    try:
        conn = sqlite3.connect(db_path)
        try:
            if conn.execute("PRAGMA user_version").fetchone()[0] != SCHEMA_VERSION:
                return False
            if want_symbols:
                return conn.execute("SELECT COUNT(*) FROM hanja_dict WHERE kind = 1").fetchone()[0] > 0
            return True
        finally:
            conn.close()
    except sqlite3.Error:
        return False


def build_dict(txt_path, db_path, symbol_path=None):
    """hanja.txt → SQLite 사전 DB. 임시 파일에 만들고 끝나면 바꿔 치우므로, 만들다 멈춰도
    반쯤 만든 DB 가 남지 않는다. 별도 스레드에서 불러도 된다(자기 연결을 쓴다)."""
    os.makedirs(os.path.dirname(os.path.abspath(db_path)), exist_ok=True)
    tmp = db_path + ".building"
    if os.path.exists(tmp):
        os.remove(tmp)
    conn = sqlite3.connect(tmp)
    try:
        cur = conn.cursor()
        cur.executescript("""
            CREATE TABLE hanja_dict (id INTEGER PRIMARY KEY, hangul TEXT NOT NULL,
                                     hanja TEXT NOT NULL, meaning TEXT NOT NULL,
                                     kind INTEGER NOT NULL DEFAULT 0);
            CREATE TABLE hun (alt TEXT NOT NULL, hanja TEXT NOT NULL, id INTEGER NOT NULL,
                              kind INTEGER NOT NULL DEFAULT 0);
        """)
        rows = []
        for path, kind in ((txt_path, 0), (symbol_path, 1)):
            if not path:
                continue
            with open(path, "r", encoding="utf-8") as f:
                for line in f:
                    line = line.rstrip("\n")
                    if not line or line.startswith("#"):
                        continue
                    parts = line.split(":", 2)
                    if len(parts) < 3:
                        continue
                    # 기호 사전의 전각 공백(U+3000)처럼 "공백인 기호"가 있다 — str.strip() 은 이것까지
                    # 지워 빈 글자가 되므로, 기호는 ASCII 공백·탭만 다듬는다.
                    sym = parts[1].strip(" \t\r") if kind == 1 else parts[1].strip()
                    rows.append((parts[0].strip(), sym, parts[2].strip(), kind))
        cur.executemany("INSERT INTO hanja_dict (hangul, hanja, meaning, kind) VALUES (?, ?, ?, ?)", rows)
        huns = []
        for rid, hanja, meaning, kind in cur.execute(
                "SELECT id, hanja, meaning, kind FROM hanja_dict WHERE meaning != ''").fetchall():
            for alt in _split_meanings(meaning):
                huns.append((alt, hanja, rid, kind))
        cur.executemany("INSERT INTO hun (alt, hanja, id, kind) VALUES (?, ?, ?, ?)", huns)
        cur.execute("CREATE INDEX idx_hangul ON hanja_dict (hangul)")
        cur.execute("CREATE INDEX idx_hanja ON hanja_dict (hanja)")
        cur.execute("CREATE INDEX idx_hun ON hun (alt)")
        cur.execute(f"PRAGMA user_version = {SCHEMA_VERSION}")
        conn.commit()
    finally:
        conn.close()
    os.replace(tmp, db_path)
    return len(rows)


# ── 사용자 한자 사전 ──────────────────────────────────────────────

CUSTOM_VERSION = 1


def custom_meaning(entry):
    """후보 창에 보일 뜻풀이: 사용자 사전의 것임을 알리고, 메모가 있으면 덧붙인다."""
    memo = (entry.get("memo") or "").strip()
    return "사용자 사전" + (" — " + memo if memo else "")


class CustomDict:
    """사용자 한자 사전 — 사전 DB 와 따로 둔 JSON 파일. 항목은 `{hangul, hanja, memo}` 이고
    같은 한글에 한자를 여럿 둘 수 있다(등록 순서가 후보 순서). 한글 + 한자 한 쌍이 키이다.
    파일이 바뀌었으면(다른 창·손으로 고침) 조회·변경 전에 다시 읽는다. 깨진 파일은 덮어쓰기 전에
    `.broken` 으로 남긴다."""

    def __init__(self, path):
        self.path = str(path)
        self.entries = []
        self.load_error = None
        self._stamp = None
        self.load()

    def _stat(self):
        try:
            st = os.stat(self.path)
            return (st.st_mtime_ns, st.st_size)
        except OSError:
            return None

    def load(self):
        self._stamp = self._stat()
        self.entries = []
        self.load_error = None
        if self._stamp is None:
            return
        try:
            with open(self.path, "r", encoding="utf-8") as f:
                data = json.load(f)
            rows = data.get("entries", []) if isinstance(data, dict) else data
            for e in rows:
                hangul = " ".join(str(e.get("hangul", "")).split())
                hanja = str(e.get("hanja", "")).strip()
                if hangul and hanja and not any(x["hangul"] == hangul and x["hanja"] == hanja
                                                for x in self.entries):
                    self.entries.append({"hangul": hangul, "hanja": hanja,
                                         "memo": str(e.get("memo", "")).strip()})
        except (OSError, ValueError, AttributeError, TypeError) as err:
            self.entries = []
            self.load_error = str(err)

    def refresh(self):
        if self._stat() != self._stamp:
            self.load()

    def save(self):
        os.makedirs(os.path.dirname(os.path.abspath(self.path)), exist_ok=True)
        if self.load_error and os.path.exists(self.path):
            try:
                os.replace(self.path, self.path + ".broken")
            except OSError:
                pass
            self.load_error = None
        tmp = self.path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"version": CUSTOM_VERSION, "entries": self.entries}, f,
                      ensure_ascii=False, indent=1)
            f.write("\n")
        os.replace(tmp, self.path)
        self._stamp = self._stat()

    # -- 조회 ----------------------------------------------------------------

    def all(self):
        self.refresh()
        return [dict(e) for e in self.entries]

    def __len__(self):
        self.refresh()
        return len(self.entries)

    def by_key(self, key):
        self.refresh()
        return [e for e in self.entries if e["hangul"] == key]

    def by_hanja(self, hanja):
        self.refresh()
        return [e for e in self.entries if e["hanja"] == hanja]

    # -- 변경 ----------------------------------------------------------------

    @staticmethod
    def check(hangul, hanja):
        """(정리한 한글, 정리한 한자). 잘못이면 ValueError(사용자에게 보일 문구)."""
        hangul = " ".join((hangul or "").split())
        hanja = (hanja or "").strip()
        if not hangul:
            raise ValueError("한글(읽기)을 적어 주세요.")
        bad = sorted({c for c in hangul if not is_key_char(c)})
        if bad:
            raise ValueError("한글 칸에는 한글만 쓸 수 있습니다: " + " ".join(bad))
        if not hanja:
            raise ValueError("한자 칸이 비어 있습니다.")
        if "\n" in hanja or "\r" in hanja:
            raise ValueError("한자 칸은 한 줄이어야 합니다.")
        return hangul, hanja

    def add(self, hangul, hanja, memo=""):
        self.refresh()
        hangul, hanja = self.check(hangul, hanja)
        if any(e["hangul"] == hangul and e["hanja"] == hanja for e in self.entries):
            raise ValueError("이미 등록되어 있습니다: %s → %s" % (hangul, hanja))
        e = {"hangul": hangul, "hanja": hanja, "memo": (memo or "").strip()}
        self.entries.append(e)
        self.save()
        return dict(e)

    def update(self, old_hangul, old_hanja, hangul, hanja, memo=""):
        """항목 하나를 고친다. 한글·한자가 그대로면 제자리에서, 바뀌면 같은 자리에서 바꾼다
        (등록 순서 = 후보 순서를 지킨다)."""
        self.refresh()
        hangul, hanja = self.check(hangul, hanja)
        idx = next((i for i, e in enumerate(self.entries)
                    if e["hangul"] == old_hangul and e["hanja"] == old_hanja), None)
        if idx is None:
            raise ValueError("고칠 항목을 찾지 못했습니다(다른 곳에서 바뀌었을 수 있습니다).")
        if (hangul, hanja) != (old_hangul, old_hanja) and any(
                e["hangul"] == hangul and e["hanja"] == hanja for e in self.entries):
            raise ValueError("이미 등록되어 있습니다: %s → %s" % (hangul, hanja))
        self.entries[idx] = {"hangul": hangul, "hanja": hanja, "memo": (memo or "").strip()}
        self.save()
        return dict(self.entries[idx])

    def delete(self, hangul, hanja):
        self.refresh()
        n = len(self.entries)
        self.entries = [e for e in self.entries if not (e["hangul"] == hangul and e["hanja"] == hanja)]
        if len(self.entries) != n:
            self.save()
            return True
        return False

    def clear(self):
        """전부 지운다. 지운 개수."""
        self.refresh()
        n = len(self.entries)
        self.entries = []
        self.save()
        return n


class Hanja:
    """사전 DB(읽기)와 사용자 DB(최근 기록)를 묶은 조회 객체. 쓰는 스레드에서 만들 것.
    custom 은 사용자 한자 사전(CustomDict 또는 그 파일 경로) — 있으면 조회에서 사전보다 앞선다."""

    def __init__(self, db_path, user_path, custom=None):
        self.custom = CustomDict(custom) if isinstance(custom, (str, os.PathLike)) else custom
        self.conn = sqlite3.connect(db_path)
        os.makedirs(os.path.dirname(os.path.abspath(user_path)), exist_ok=True)
        self.user = sqlite3.connect(user_path)
        self.user.execute("""CREATE TABLE IF NOT EXISTS recent (
            hangul TEXT NOT NULL, hanja TEXT NOT NULL, last_used INTEGER NOT NULL,
            PRIMARY KEY (hangul, hanja))""")
        self.user.commit()
        self._tick = int(self.user.execute("SELECT COALESCE(MAX(last_used), 0) FROM recent").fetchone()[0])

    def close(self):
        for c in (self.conn, self.user):
            try:
                c.close()
            except sqlite3.Error:
                pass

    def lookup(self, key, recent_first=False):
        """key(한글·`훈 음`·기호 명칭) → [(한자, 읽기, 뜻풀이, kind)] — 사전 순(빈도순). kind 0 = 한자,
        1 = 기호. recent_first 이면 최근에 고른 것이 같은 읽기 안에서 앞선다."""
        c = self.conn
        out = []
        for hanja, meaning, rid, kind in c.execute(
                "SELECT hanja, meaning, id, kind FROM hanja_dict WHERE hangul = ? ORDER BY id", (key,)):
            out.append([hanja, key, meaning, rid, kind])
        # 훈음 `노래 가` 는 공백이 있는 키만, 기호 명칭 `로마숫자일` 은 공백이 없어도 찾는다.
        seen = {o[0] for o in out}
        for hanja, rid, kind in c.execute(
                "SELECT hanja, id, kind FROM hun WHERE alt = ? ORDER BY id", (key,)):
            if hanja in seen or (kind == 0 and " " not in key):
                continue
            seen.add(hanja)
            out.append([hanja, key.rsplit(" ", 1)[-1] if kind == 0 else key, key, rid, kind])
        if recent_first and out:
            readings = sorted({o[1] for o in out})
            used = {}
            for hangul, hanja, ts in self.user.execute(
                    "SELECT hangul, hanja, last_used FROM recent WHERE hangul IN (%s)"
                    % ",".join("?" * len(readings)), readings):
                used[(hangul, hanja)] = ts
            out.sort(key=lambda o: ((0, -used[(o[1], o[0])]) if (o[1], o[0]) in used else (1, 0), o[3]))
        res = [(h, r, m, k) for h, r, m, _, k in out]
        if self.custom is not None:
            mine = self.custom.by_key(key)
            if mine:                         # 사용자 사전이 같은 읽기의 사전 항목보다 앞선다
                head = [(e["hanja"], key, custom_meaning(e), 0) for e in mine]
                taken = {e["hanja"] for e in mine}
                res = head + [x for x in res if x[0] not in taken]
        return res

    def reverse(self, hanja):
        """한자(글자 또는 단어) → [(음/읽기, 훈음 뜻풀이)] — 사전 순(사용자 사전이 먼저). 없으면 []. 기호는 제외한다."""
        mine = []
        if self.custom is not None:
            mine = [(e["hangul"], custom_meaning(e)) for e in self.custom.by_hanja(hanja)]
        taken = {h for h, _ in mine}
        return mine + [(h, m) for h, m in self.conn.execute(
            "SELECT hangul, meaning FROM hanja_dict WHERE hanja = ? AND kind = 0 ORDER BY id", (hanja,))
            if h not in taken]

    def remember(self, hangul, hanja):
        self._tick += 1
        self.user.execute("INSERT OR REPLACE INTO recent (hangul, hanja, last_used) VALUES (?, ?, ?)",
                          (hangul, hanja, self._tick))
        self.user.commit()

    def forget_recent(self):
        self.user.execute("DELETE FROM recent")
        self.user.commit()
        self._tick = 0


def is_key_char(ch):
    return ch == " " or "가" <= ch <= "힣" or "ㄱ" <= ch <= "ㆎ"


def find_candidates(h, text_before, selected="", recent_first=False):
    """후보 목록 [(바꿀 글자 수, 한자, 읽기, 뜻풀이, 뒤에 남는 글자 수, kind)] (kind 1 = 기호).
    선택이 있으면 선택 전체를 한 덩어리로 찾는다(뒤에 남는 글자 0).
    없으면 커서 앞의 한글 낱말(공백 없는 덩어리)을 **앞에서부터** 가장 긴 접두부터 한 글자까지 줄여 가며
    찾는다: `한자입력` 이면 `한자` 를 먼저 보이고(뒤의 `입력` 은 그대로 남는다), 바꾼 뒤 다시 누르면
    `입력` 차례가 된다. 낱말이 한 글자이고 앞에 낱말이 있으면 훈음(`노래 가`)을 가장 먼저 보인다."""
    if selected:
        key = " ".join(selected.split())
        return [(len(selected), hj, r, m, 0, k) for hj, r, m, k in h.lookup(key, recent_first)]
    run = []
    for ch in reversed(text_before):
        if not is_key_char(ch) or len(run) >= MAX_KEY:
            break
        run.append(ch)
    run = "".join(reversed(run))
    word = run.split(" ")[-1]
    out, seen = [], set()

    def add(key, n, tail):
        for hj, r, m, k in h.lookup(key, recent_first):
            if (hj, n, tail) in seen:
                continue
            seen.add((hj, n, tail))
            out.append((n, hj, r, m, tail, k))

    if len(word) == 1 and len(run) > 2 and run[-2] == " ":
        prev = run[:-2].split(" ")[-1]
        if prev:                                   # 훈음: `노래 가`
            add(prev + " " + word, len(prev) + 2, 0)
    for end in range(len(word), 0, -1):
        add(word[:end], end, len(word) - end)
    return out


def is_hanja_char(ch):
    """BMP 의 한자(CJK 통합·확장 A·호환)."""
    return "\u4e00" <= ch <= "\u9fff" or "\u3400" <= ch <= "\u4dbf" or "\uf900" <= ch <= "\ufaff"


def find_reverse(h, text_before, selected=""):
    """한자 → 음 후보 [(글자 수, 한자, 음, 훈음, 뒤에 남는 글자 수, 2)]  (kind 2 = 역조회).
    선택이 있으면 선택 전체(한자로만 이뤄졌을 때), 없으면 커서 앞의 한자 낱말을 **앞에서부터**
    가장 긴 접두부터 한 글자까지 줄여 가며 찾는다(`漢字入力` 이면 `漢字` 먼저, 뒤의 `入力` 은 남는다). 한자가 아니면 None(= 역조회 대상이 아님),
    한자인데 사전에 없으면 [] 를 돌려준다."""
    if selected:
        txt = selected.strip()
        if not txt or not all(is_hanja_char(c) for c in txt):
            return None
        run = txt
        exact = True
    else:
        r = []
        for ch in reversed(text_before):
            if not is_hanja_char(ch) or len(r) >= MAX_KEY:
                break
            r.append(ch)
        if not r:
            return None
        run = "".join(reversed(r))
        exact = False
    out = []
    if exact:
        ends = [len(run)]
    else:                                    # 한자 변환과 같게: 낱말 앞에서부터 가장 긴 접두부터
        ends = range(len(run), 0, -1)
    for end in ends:
        key = run[:end]
        for reading, meaning in h.reverse(key):
            out.append((end, key, reading, meaning, len(run) - end, 2))
    return out
