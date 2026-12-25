"""Coverage against direct stock execution and omitted alternatives."""
from itertools import product
from pathlib import Path
import subprocess

from check_sessions import SETUP, PROJECT, answers, emit, fact, nat, options


ROOT = Path(__file__).resolve().parents[2]


def example(r):
    run = subprocess.run([r.binary, "--quiet", "--lang", "relay",
                          str(ROOT / "examples/relay/checked_frontier.metta")],
                         capture_output=True, text=True, timeout=30, check=True)
    expected = [
        "((Cut Return 1) (Cut Return 1) (Cut Return 1) (Cut AskFor 2) (Cut AskFor 3))",
        "Plan", "True", "Plan",
        "(Refused (Uncovered 0 (Test use-other ((Input zero veto) (Input (succ zero) pass)) () ())))",
        "(Refused missing-child)", "Refused",
        "((Start lab) (Reply lab zero veto) (Reply lab (succ zero) pass))",
        "(Committed (Observed (Returned lab outcome use-other)))",
        "((Returned lab outcome use-other))",
    ]
    if run.stdout.splitlines() != [f"[{s}]" for s in expected]:
        raise AssertionError((run.stdout, run.stderr))
    r.count += len(expected)
    r.check("""
!(include "examples/relay/checked_frontier.metta")
!(import! &self relay (reverse))
!(import! &self cover)
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps ())))
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps (cdr-atom $cs))))
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps (quote (bad)))))
!(let (Article $ps $cs) &paper (car-atom (cover:verify &schema &ss (Article (cons-atom () $ps) $cs))))
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps (quote ((Cut () ((Action x () () (Produced)))))))))
!(let (Article $ps $cs) &paper (cover:verify &schema &ss (Article $ps (quote ((Cut () ((Action x $u () ()))))))))
!(let (Article $ps $cs) &paper (car-atom (cover:verify &schema &ss (Article (reverse $ps) $cs))))
!(car-atom (cover:verify &schema (session:with-reasons &ss) &paper))
!(add-atom &self (: note (Definition Nat zero)))
!(cover:verify &schema &ss &paper)
!(car-atom (cover:compile lab &ss &paper))
""", "(Refused missing-root)", "(Refused missing-child)", "(Refused cut)", "Rejected",
            "(Refused actions)", "(Outside open)", "Plan", "Refused", "ChangedDeclarations",
            "Requires", args=("--quiet",))


def compare(r, p, menu, stocks):
    base = SETUP + PROJECT.replace("(outcome:compile task $session)", "$session")
    text = base + f"""
!(import-as! &self mathematics math)
!(import! &self frontier)
!(import! &self cover)
!(bind! &ss (station (quote {emit(p)}) (quote {options(menu)})))
!(bind! &frozen (math:freeze))
!(bind! &book (cover:build &frozen &ss))
!(bind! &request (cover:compile task &ss &book))
!(== &request (frontier:compile task &ss))
!(let (Article $ps $cs) &book
    (let $slots (range-atom 0 (size-atom $ps))
       (Removed (map-atom $slots $i
          (let* (($others (filter-atom $slots $j (not (== $i $j))))
                 ($subset (map-atom $others $k (index-atom $ps $k))))
             (car-atom (cover:verify &frozen &ss (Article $subset $cs))))))))
"""
    expected = ["True"]
    images = []
    witnesses = set()
    for stock in stocks:
        rows = list(answers(p, stock, menu))
        visible = set()
        for value, rest in rows:
            if rest is not None:
                count = [rest.count(x) for x in product(range(2), ("pass", "veto"))]
                start = tuple(stock.count(x) for x in product(range(2), ("pass", "veto")))
                consumed = tuple(x - y for x, y in zip(start, count))
                witnesses.add((value, consumed, start))
                visible.add(f"(Outcome {nat(value)} {' '.join(map(str, count))})")
        images.append(sorted(visible) or ("no-match" if rows else "NoListedPath"))
        state = " ".join(map(fact, stock))
        text += f"!(summarize &request (quote ((Start task) {state})))\n"
    # Derive the number of indispensable alternatives from the observed
    # responses, not from compiler output. Stocks include every minimal
    # enabling bag for these programs. No larger stock is needed.
    minimal = sum(not any(a == b and spent == paid and need != have
                          and all(x <= y for x, y in zip(need, have))
                          for b, paid, need in witnesses)
                  for a, spent, have in witnesses)
    expected.append("(Removed (" + " ".join(["Refused"] * minimal) + "))")
    r.check(text, *expected, *images, args=("--quiet",))


def coverage(r):
    example(r)
    menu = "pass", "veto"
    stocks = [[(0, v) for v, n in zip(menu, ns) for _ in range(n)]
              for ns in product(range(3), repeat=2)]
    for first, last in product(("look", "spend"), repeat=2):
        second = last, 0, 0, 1
        compare(r, (first, 0, second, second), menu, stocks)
    compare(r, ("choose", ("look", 0, 0, 1), 0), menu, stocks)
    compare(r, ("look", 0, 1, None), ("pass", "pass"), stocks)
    compare(r, ("look", 0, 1, None), (), stocks)
    compare(r, None, menu, stocks)
    compare(r, ("choose", 0, ("choose", 0, 0)), menu, [[]])
