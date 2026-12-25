#!/usr/bin/env python3
"""Verify (library yaml) across HE, PeTTa and Prime against PyYAML 6's safe
loader over libyaml: what PyYAML loads is loaded alike, and what it refuses,
or loads as a value holding itself, is refused.  Written cases cover each rule;
seeded random scalars and documents cover their combinations.

usage: check_yaml_v1.py <cetta-binary>   (the interpreter needs PyYAML 6)
"""
from __future__ import annotations

import datetime
import random
import subprocess
import sys
from pathlib import Path

from cetta_atoms import atoms, boolean, canonical_float
from engine_features import languages



# ── the values PyYAML gives, in the same form ────────────────────────────────

def expected(value, dialect, open_values=()):
    """PyYAML's value as a printed atom reads, or None for one holding itself."""
    if value is None:
        return "Word:YamlNullV1"
    if isinstance(value, bool):
        return boolean(value, dialect)
    if isinstance(value, int):
        return value
    if isinstance(value, float):
        return canonical_float(value)
    if isinstance(value, str):
        return value.encode("utf-8")
    if isinstance(value, bytes):
        return ["Word:YamlBinaryV1", value]
    if isinstance(value, datetime.date):
        kind = "date" if not isinstance(value, datetime.datetime) else "datetime-offset" if value.tzinfo else "datetime"
        return ["Word:YamlTemporalV1", "Word:" + kind, value.isoformat().encode()]
    if id(value) in open_values:
        return None
    inner = (*open_values, id(value))
    if isinstance(value, dict):
        pairs = [(expected(k, dialect, inner), expected(v, dialect, inner)) for k, v in value.items()]
        name, parts = "YamlMapV1", [["Word:YamlPairV1", k, v] for k, v in pairs]
        held = [v for pair in pairs for v in pair]
    elif isinstance(value, (set, frozenset)):
        name, held = "YamlSetV1", sorted((expected(v, dialect, inner) for v in value), key=repr)
        parts = held
    elif value and all(isinstance(v, tuple) for v in value):
        pairs = [(expected(k, dialect, inner), expected(v, dialect, inner)) for k, v in value]
        name, parts = "YamlPairsV1", [["Word:YamlPairV1", k, v] for k, v in pairs]
        held = [v for pair in pairs for v in pair]
    else:
        name, parts = "YamlSeqV1", [expected(v, dialect, inner) for v in value]
        held = parts
    return None if any(v is None for v in held) else ["Word:" + name, parts]


def settled(value):
    """Python's sets have no order, and an empty !!omap is an empty list."""
    if not isinstance(value, list):
        return value
    value = [settled(v) for v in value]
    if len(value) == 2 and value[0] == "Word:YamlSetV1":
        value[1] = sorted(value[1], key=repr)
    if value == ["Word:YamlPairsV1", []]:
        value[0] = "Word:YamlSeqV1"
    return value


# ── cases ────────────────────────────────────────────────────────────────────

WRITTEN = [
    '- ! "7\\n"\n- ! "1.5\\n"\n- ! "~\\n"\n- ! "2026-12-04\\n"\n- ! "\\n"\n- ! "a\\n"',
    '! "true\\n"',
    "# only a comment",
    "---",
    "---\n...",
    "~",
    '"null"',
    "!!null anything",
    '- yes\n- Yes\n- NO\n- true\n- FALSE\n- on\n- Off\n- y\n- n\n- "true"\n- !!str true\n- !!bool yES',
    "- 0\n- -0\n- 0_\n- 42\n- +42\n- 1_000\n- 1__0\n- 1_\n- 0b1010\n- -0b11_00\n- 010\n- -010\n- 08\n- 0o10\n- 0x1a\n- -0xFF_00",
    "- 1208925819614629174706193\n- -1267650600228229401496703205379\n- 1:30\n- 1:02:03\n- -1:00\n- 1:5\n- 1_:30\n- 0:30\n- 1:60",
    '- !!int "010"\n- !!int "0x10"\n- !!int "0b101"\n- !!int "1:60"\n- !!int "1_0:30"\n- ! 123\n- ! "123"\n- !!str 123',
    "- 0.0\n- -0.0\n- 1.\n- 1._\n- .5\n- .5_\n- 1_000.25\n- 1.e+5\n- 1.0e-5\n- .5e+2\n- 1.0e+400\n- -1.0e+400\n- 1.0e-400",
    "- 0:30.5\n- 1:02:03.25\n- 1:30.\n- -0:30.5\n- .inf\n- +.inf\n- -.INF\n- .NaN\n- 1e5\n- 1.0e5\n- -.5\n- ._5\n- +.nan",
    '- !!float "1"\n- !!float "-0"\n- !!float "1e5"\n- !!float "inf"\n- !!float "1e400"\n- !!float "1:60.5"\n- !!float "--1"',
    'utf8: "γ-ray příliš žluťoučký kůň"\nescaped: "a\\n\\t\\"q\\"\\\\"\nnul: "x\\0y"\n=: 1\nlit: |\n  first\n  second\nfold: >\n  a\n  b',
    "- 2026-12-04\n- 2026-1-1\n- 2001-12-14t21:59:43.10-05:00\n- 2001-12-14 21:59:43.1\n- 2001-12-15 2:59:43.10\n- 2001-12-14T21:59:43Z",
    "!!timestamp 2026-1-1",
    '!!timestamp "2001-12-14 21:59:43 +5:99"',
    '!!timestamp "nonsense"',
    "2026-02-30",
    "- 2000-02-29\n- 2024-02-29\n- 2023-02-28",
    "1900-02-29",
    "2026-12-04 24:00:00",
    "!!binary R0lGODlhAQ==",
    "!!binary |\n  R0lG\n  ODlh",
    '!!binary "QUJ"',
    '!!binary "Q*U=JD"',
    "!!set {a, b: ~, a}",
    "!!omap [a: 1, b: [2], a: 3]",
    "!!pairs [[1]: 2]",
    "!!omap []",
    "!!omap [{a: 1, b: 2}]",
    "a: &k hello\n*k : *k",
    "base: &b\n  x: 1\n  y: [2, 3]\nfirst: *b\nsecond: *b",
    "a: &a [1, 2]\nb: &b [*a, *a]\nc: [*b, *b]",
    "base: &b\n  x: 1\n  y: 2\nchild:\n  <<: *b\n  y: 20\n  z: 3",
    "a: &a {x: 1, y: 2}\nb: &b {y: 20, z: 30}\nc: {w: 0, <<: [*a, *b], z: 300}",
    "a: &a {x: 1, y: 2}\nb: &b {y: 20, z: 30}\nc: {<<: *a, <<: *b}",
    "a: &a {x: 1, y: 2}\nb: &b {<<: *a, y: 20, z: 30}\nc: {<<: *b, z: 300}",
    'a: &m {x: 1}\nb: {<<: *m, "<<": literal}',
    'a: &m {x: 1, y: 2}\nb: {!!merge "<<": *m, y: 9}',
    "a: {<<: !custom {x: 1}}",
    "a: &m\n  k: 1\n  <<: *m",
    "a: &m\n  k: 1\n  <<: [*m]\n  j: 2",
    "a: &m\n  k: {<<: *m}\n  j: 2",
    "a: {<<: 1}",
    "a: &m {x: 1}\nb: {<<: [*m, 1]}",
    '{1: a, 1.0: b, true: c, 01: d, 0x1: e, "1": f}',
    "{0: a, -0.0: b, false: c}",
    "{9007199254740993: a, 9007199254740992.0: b, 9007199254740992: c}",
    "{1.0e+20: a, 100000000000000000000: b, 100000000000000000001: c}",
    "{.nan: a, .nan: b, !!float nan: c, &n !!float nan: d, *n : e}",
    "{2001-12-14T21:59:43Z: a, 2001-12-14T16:59:43-05:00: b, 2001-12-14T21:59:43: c, 2001-12-14: d}",
    "{!!binary QQ==: a, A: b, !!binary QQ==: c}",
    '{null: a, ~: b, "": c, ? : d}',
    "b: 1\na: 2\nb: 3",
    "!!str {=: text, a: 1}",
    "!!int {=: 5}",
    "!!str {a: 1}",
    "!!str [1, 2]",
    "!!int {a: 1}",
    '!!seq "abc"',
    "!!map [1, 2]",
    "!!seq {a: 1}",
    "{a: =}",
    "{a: <<}",
    "[{? &k = : 1}, *k ]",
    "[{? &k = : 1}, [*k ]]",
    "[[{? &k = : 1}], [*k ]]",
    "{? &k = : 1, b: *k }",
    "&a\n- *a",
    "&m\nk: *m",
    "a: &x\n  b: &y\n    c: *x",
    '!!python/object/apply:os.system ["echo hi"]',
    '! "!"',
    '! "&"',
    "!custom 123",
    "!custom [1, 2]",
    '!!bool "1"',
    '!!bool ""',
    "!!int 08",
    '!!int ""',
    '!!int "+"',
    '!!int "0x"',
    '!!int "0o17"',
    '!!int "0x0x1f"',
    '!!int " 12 "',
    '!!int "٣٩"',
    '!!int "\U0001D7D7\U0001D7D8\U0001D7E1"',
    '!!float "٣.٥"',
    '!!int "1²"',
    "0b_",
    "0x_",
    '!!float ""',
    '!!float "+"',
    '!!float "abc"',
    '!!float "0x1p3"',
    "? [1, 2]\n: v",
    "? {a: 1}\n: v",
    "a: &s [1, 2]\n? *s\n: v",
    "a: [1, 2",
    "a: 1\n---\nb: 2",
    "---\n---\n",
    "a: *missing",
    "[&x 1, &x 2]",
    'a: "\\x00\\u263a\\U0001F600"',
    '"\\ud800"',
    '{a: 1, a b: 2, "c":3}',
    "[a, [b, [c, {d: e}]], {}, []]",
    "%YAML 1.1\n---\na: 1",
    '%TAG !y! tag:yaml.org,2002:\n---\n!y!int "7"',
    "",
]


SCALAR_PIECES = ["0", "1", "7", "9", "12", "59", "60", "0x", "0b", "0o", "-", "+", ".", "_", ":", "e", "E", "e+", "e-",
                 "inf", "nan", "Inf", "true", "no", "ON", "~", "null", "=", "<<", "T", "t", "Z", " ", "a", "f", "\n",
                 "2026-12-04", "2026-1-4", "21:59:43", ".5", "-05:00", "+5", "٣", "QUJD", "="]


def random_scalar(rng):
    text = "".join(rng.choice(SCALAR_PIECES) for _ in range(rng.randint(1, 5)))
    tag = rng.choice(["!", "!", "!", "!!int", "!!float", "!!timestamp", "!!bool", "!!binary"])
    return f'{tag} "{text}"'.replace("\n", "\\n")


def random_document(rng):
    """A flow document whose collections anchor and alias one another."""
    anchors = []

    def scalar():
        return rng.choice(["1", "1.0", "true", "a", "b", '"1"', "~", "0x1", "2001-01-01", "!!str 1", ".nan", "=", "x"])

    def node(depth):
        roll = rng.random()
        if anchors and roll < 0.25:
            return f"*{rng.choice(anchors)} "
        anchor = ""
        if rng.random() < 0.6:
            name = f"a{len(anchors)}"
            anchor = f"&{name} "
        if depth == 0 or roll < 0.45:
            if anchor:
                anchors.append(name)
            return anchor + scalar()
        if anchor:
            anchors.append(name)
        if roll < 0.6:
            return anchor + "[" + ", ".join(node(depth - 1) for _ in range(rng.randint(0, 3))) + "]"
        pairs = []
        for _ in range(rng.randint(0, 4)):
            merge = rng.random() < 0.35
            key = "<<" if merge else f"? {node(0)}" if rng.random() < 0.2 else scalar()
            pairs.append(f"{key} : {node(depth - 1)}")
        return anchor + "{" + ", ".join(pairs) + "}"

    return node(4)


def cases():
    rng = random.Random(20261204)
    yield from WRITTEN
    for _ in range(1200):
        yield random_scalar(rng)
    for _ in range(600):
        yield random_document(rng)


# ── the check ────────────────────────────────────────────────────────────────

def literal(text: str) -> str:
    escaped = text.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    return f'"{escaped}"'


def run_cetta(binary: Path, dialect: str, code: str) -> subprocess.CompletedProcess:
    if dialect == "prime":
        code = "(scope:profile lexical-fresh per-call reference)\n" + code
    return subprocess.run([str(binary), "--quiet", "--lang", dialect, "/dev/stdin"],
                          input=code.encode("utf-8"), capture_output=True, timeout=600)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    try:
        import yaml
        loader = yaml.CSafeLoader
    except (ImportError, AttributeError):
        print("yaml: ERROR, the oracle interpreter needs PyYAML 6 with libyaml", file=sys.stderr)
        return 2
    binary = Path(sys.argv[1]).resolve()
    dialects = languages(binary)
    texts = list(cases())
    values = []
    for text in texts:
        try:
            values.append((yaml.load(text, Loader=loader),))
        except Exception:
            values.append(None)
    many = "--- 1\n--- [a, true]\n---\n...\n--- {b: 2}\n"
    code = "\n".join(["!(import! &self (library yaml))", "(= (emit $id $value) (println! (Case $id $value)))",
                      *(f"!(emit {i} (yaml:safe-load {literal(text)}))" for i, text in enumerate(texts)),
                      f"!(emit all (yaml:safe-load-all {literal(many)}))",
                      '!(emit none (yaml:safe-load-all ""))', "!(emit symbol (yaml:safe-load notText))"]) + "\n"
    checks = failures = 0

    def check(label, cond, detail=""):
        nonlocal checks, failures
        checks += 1
        if not cond:
            failures += 1
            print(f"FAIL {label}: {detail}", file=sys.stderr)

    for dialect in dialects:
        p = run_cetta(binary, dialect, code)
        check(f"{dialect} rc==0", p.returncode == 0, p.stderr[-400:])
        got = {atom[1]: settled(atom[2]) for atom in atoms(p.stdout)
               if isinstance(atom, list) and len(atom) == 3 and atom[0] == "Word:Case"}
        loaded = 0
        for i, text in enumerate(texts):
            answer, want = got.get(i), values[i] and settled(expected(values[i][0], dialect))
            loaded += want is not None
            if want is None:
                check(f"{dialect} refuses {text!r}", isinstance(answer, list) and answer[0] == "Word:yaml:failed", answer)
            else:
                check(f"{dialect} loads {text!r}", answer == want, (answer, want))
        documents = [settled(expected(value, dialect)) for value in yaml.load_all(many, Loader=loader)]
        check(f"{dialect} safe-load-all", got.get("Word:all") == ["Word:YamlDocumentsV1", documents], got.get("Word:all"))
        check(f"{dialect} no documents", got.get("Word:none") == ["Word:YamlDocumentsV1", []], got.get("Word:none"))
        symbol = got.get("Word:symbol")
        check(f"{dialect} a symbol is not text", isinstance(symbol, list) and symbol[1] == "Word:yaml:invalid-argument", symbol)
    print(f"yaml: {checks} checks ({', '.join(dialects)}; {loaded} documents loaded, "
          f"{len(texts) - loaded} refused by PyYAML), {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
