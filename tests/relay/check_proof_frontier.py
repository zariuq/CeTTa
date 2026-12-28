"""Cross-check proof streams against independent one-shot questions, fork and ownership laws."""
import argparse
import json
from pathlib import Path
import sys

from check_together import check, run


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import Symbol, parse_sexprs


DIAMOND = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort D T)
(rewrite ab (at T (A) ~> (B)))
(rewrite bc (at T (B) ~> (C)))
(rewrite ad (at T (A) ~> (D)))
(rewrite dc (at T (D) ~> (C)))
"""
HO = """(step one)
(native-binder lam)
(result-sort A T)
(result-sort B T)
(result-sort Box T)
(congruence Box 0 (Arrow T T) (body T))
(rewrite Abstraction (at T (A) ~> (Box (x. x))))
(rewrite Opening (at T (Box (x. x)) ~> (B)))
"""
LOOP = """(step one)
(result-sort A T)
(rewrite repeat (at T (A) ~> (A)))
(derivations T (A) ~>* (A))"""


def read(row):
    if not row.startswith("[") or not row.endswith("]"):
        raise AssertionError(row)
    result, = parse_sexprs(row[1:-1])
    return result


def compare(binary, program, budget, chunk, size):
    src = json.dumps(program)
    once, *rows = run(binary, f"""
!(transform:outcomes {src} "budget={budget}")
!(bind! &stream (transform:frontier {src} {budget}))
""" + f"!(take &stream {size} {chunk})\n!(work:view &stream)\n" * 24)
    *claims, (tag, verdict, (_, cost)) = read(once)
    if tag != Symbol("derivations") or verdict.text not in ("complete", "unfinished"):
        raise AssertionError(once)
    expected = [claim for edge, claim in claims]
    terminal = Symbol("complete" if verdict.text == "complete" else "incomplete")
    prior = None
    actual = []
    for page, info in zip(rows[::2], rows[1::2], strict=True):
        kind, data, status = read(page)
        view = read(info)
        _, count, ticks, spent, left, available = view
        actual.extend(data)
        if (kind != Symbol("Page") or view[0] != Symbol("ProofFrontier") or
                len(data) > size or count != len(actual) or left + spent != budget or
                ticks > (prior[2] if prior else 0) + chunk):
            raise AssertionError((program, budget, prior, page, info))
        if prior and prior[-1] != Symbol("more") and (data or prior != view):
            raise AssertionError((prior, page, info))
        if status != available and not (status == Symbol("paused") and available == Symbol("more")):
            raise AssertionError((page, info))
        prior = view
    if actual != expected or prior[-1] != terminal or prior[3] != cost:
        raise AssertionError((program, budget, once, actual, prior))


def ownership(binary):
    q = json.dumps(DIAMOND + "(derivations T (A) ~>* (C))")
    rows = run(binary, f"""
!(bind! &s (transform:frontier {q} 500))
!(work:view &s)
!(take &s 1 0)
!(take &s 0 1)
!(work:view &s)
!(take &s 1 1)
!(bind! &t (work:fork &s))
!(work:view &t)
!(bind! &first (take &s 1))
!(work:view &t)
!(bind! &last (take &s 2))
!(work:view &s)
!(bind! &u (work:transfer &t))
!(take &t 1)
!(work:cancel &t)
!(let* (((Page $xs more) &first) ((Page $ys complete) &last)
        ((Page $both complete) (take &u 3)))
    (Same (== $both (union-atom $xs $ys)) (size-atom $both)))
!(work:view &u)
!(work:freeze &u)
!(work:cancel &s)
!(work:view &s)
!(take &u 1)
!(work:cancel &u)
""")
    if (len(rows) != 17 or rows[0] != rows[3] or rows[5] != rows[6] or rows[7] != rows[11]
            or rows[1:3] != ["[(Page () paused)]", "[(Page () more)]"]
            or rows[4] != "[(Page () paused)]" or rows[8:11] != ["[moved]", "[moved]", "[(Same True 2)]"]
            or rows[12:] != ["[protected]", "[cancelled]", "[cancelled]", "[(Page () complete)]", "[cancelled]"]):
        raise AssertionError(rows)
    for code, expected in [
            ('!(take (quote (NativeHandle "relay-proof-work" 1)) 1)', "ExpectedWorkOwner"),
            ('!(collapse (take &s 1))', "ReadOnlyCollection"),
            ('!(take &s 1 -1)', "ExpectedWorkBudget")]:
        result = run(binary, f"!(bind! &s (transform:frontier {q} 500))\n" + code)
        if len(result) != 1 or expected not in result[0]:
            raise AssertionError((code, result))
    check(binary, f"""
!(bind! &s (transform:frontier {json.dumps(LOOP)} 1000))
!(let* (((Page $a more) (take &s 2 4))
        ((Page $b more) (take &s 1 4)))
   (map-atom (union-atom $a $b) $q (- (size-atom (index-atom $q 5)) 1)))
!(work:cancel &s)
""", "(0 1 2)", "cancelled")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    ownership(binary)
    queries = [
        DIAMOND + "(derivations T (A) ~>* (C))",
        DIAMOND + "(derivations T (A) ~>* (C) (proofs 1))",
        DIAMOND + "(derivations T (A) ~> (C))",
        DIAMOND + "(derivations T (A))",
        HO + "(derivations T (A) ~>* (B))",
        HO + "(derivations T (A) ~> (Box (z. z)))",
        DIAMOND.replace("rewrite", "equation").replace("~>", "=") +
        "(derivations T (A) = (C))",
    ]
    n = 0
    for program in queries:
        for budget in (6, 57, 78, 89, 90, 6000):
            for chunk, size in [(1, 1), (2, 3)]:
                compare(binary, program, budget, chunk, size)
                n += 1
    print(f"PASS: {n} proof streams, split allowances, transfer, fork, cancellation and repeated proofs")


if __name__ == "__main__":
    main()
