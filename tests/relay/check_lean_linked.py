#!/usr/bin/env python3
"""Exercise the examples printed by scripts/relay_linked_articles.lean.

The two earlier definitions are ordinary code in the tested module. The
test receives only the new clause bodies, expected decisions and values.
No candidate plan from the generator is installed.
"""
import argparse
from pathlib import Path
import subprocess
import sys

from check_lean_equations import numeral

ROOT = Path(__file__).resolve().parents[2]
HELPERS = """(Record (: rec.plus (Pi m Nat (Pi n Nat Nat))))
(Record (= (rec.plus zero $x) $x))
(Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))
(Record (: rec.times (Pi m Nat (Pi n Nat Nat))))
(Record (= (rec.times (succ $i) $y) (rec.plus $y (rec.times $i $y))))
(Record (= (rec.times zero $x) zero))"""


def check(binary, row, reverse, held):
    base, step, wrapped, under, decision, *points = row.split("\t")
    if held:
        clauses = [f"(Record (= (rec.mix zero) (fn x Nat {wrapped})))",
                   f"(Record (= (rec.mix (succ $k)) (fn x Nat {under})))"]
    else:
        clauses = [f"(Record (= (rec.mix zero $x) {base}))",
                   f"(Record (= (rec.mix (succ $k) $x) {step}))"]
    if reverse:
        clauses.reverse()
    source = [f"""!(import-as! &self equations eqs)
        !(import-as! &self affine aff)
        !(import! &self link)
        !(bind! &m (eqs:install (quote (Source {HELPERS}
            (Record (: rec.mix (Pi n Nat (Pi m Nat Nat))))
            {' '.join(clauses)}))))
        !(let (Linked $entries) (link:summary &m) (link:find $entries rec.mix))"""]
    expected = ["[()]"]*4
    declined = decision == "-"
    if declined:
        expected.append("<declined>")
    else:
        expected.append("[(Map " + decision.replace(",", " ") + ")]")
        calls = " ".join(f"(rec.mix {x}) (rec.mix (Depth {n}))"
                         for n, x, _ in (p.split(",") for p in points))
        source.append(f"!(bind! &plans (link:prepare-many &m (quote ({calls}))))")
        expected.append("[()]")
    for pos, point in enumerate(points):
        n, x, value = map(int, point.split(","))
        live = (f"(App (rec.mix {numeral(n)}) {numeral(x)})" if held else
                f"(rec.mix {numeral(n)} {numeral(x)})")
        for code in (live, f"(Ref rec.mix {numeral(n)} {numeral(x)})"):
            source.append(f"!(module:query &m (quote {code}))")
            expected.append(f"[(Answers ({numeral(value)}))]")
        if not declined:
            for index, value_in in ((pos*2, n), (pos*2+1, x)):
                source.append(f"!(aff:apply (index-atom &plans {index}) {value_in})")
                expected.append(f"[{value}]")
                source.append(f"!(aff:stats (index-atom &plans {index}))")
                expected.append("[(Executions 1 0 0 native)]")
    proc = subprocess.run([binary, "--lang", "relay", "-e", "\n".join(source)],
                          cwd=ROOT, capture_output=True, text=True, timeout=30, check=True)
    got = proc.stdout.splitlines()
    if declined and got[4:5] in (["[NotTranslation]"], ["[Nonlinear]"], ["[Outside]"]):
        got[4] = "<declined>"
    if proc.stderr or got != expected:
        raise AssertionError((row, reverse, held, expected, got, proc.stderr))
    return 2*len(points) if not declined else 0


def cutoff(binary, d):
    # Two total functions that agree through d on every second argument.
    # Their first possible difference is d+1, on both execution paths.
    count = 0
    for layers in (d, d + 1):
        body = "(succ $k)"
        for _ in range(layers):
            body = f"(rec.pred {body} $b)"
        source = [f"""!(import-as! &self equations eqs)
          !(import! &self link)
          !(bind! &m (eqs:install (quote (Source
            (Record (: rec.pred (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.pred zero $x) zero))
            (Record (= (rec.pred (succ $k) $b) $k))
            (Record (: rec.strip (Pi n Nat (Pi m Nat Nat))))
            (Record (= (rec.strip zero $x) zero))
            (Record (= (rec.strip (succ $k) $b) {body}))))))
          !(link:prepare &m rec.strip 2)"""]
        expected = ["[()]", "[()]", "[()]", "[Outside]"]
        for n in range(d + 2):
            for head in ("rec.strip", "Ref rec.strip"):
                source.append(f"!(module:query &m (quote ({head} {numeral(n)} {numeral(n%3)})))")
                expected.append(f"[(Answers ({numeral(max(0, n-layers))}))]")
                count += 1
        proc = subprocess.run([binary, "--lang", "relay", "-e", "\n".join(source)],
                              cwd=ROOT, capture_output=True, text=True, timeout=30, check=True)
        if proc.stderr or proc.stdout.splitlines() != expected:
            raise AssertionError((layers, expected, proc.stdout, proc.stderr))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    rows = [line.rstrip() for line in sys.stdin]
    if len(set(rows)) != 60 or len(rows) != 60 or any(len(row.split("\t")) != 9 for row in rows):
        raise AssertionError("expected 60 distinct linked programs, four inputs apiece")
    negatives = sum(cutoff(binary, d) for d in (1, 4, 8))
    native = 0
    for held in (False, True):
        total = sum(check(binary, row, reverse, held) for row in rows for reverse in (False, True))
        if total != 448:
            raise AssertionError(f"expected 448 native answers for held={held}, got {total}")
        native += total
    print("PASS: 60 linked programs, direct and curried, both orders, 1920 equation and checked answers, "
          f"{native} native results with route checks; {negatives} threshold answers")


if __name__ == "__main__":
    main()
