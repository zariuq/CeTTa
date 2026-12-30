#!/usr/bin/env python3
"""Exercise ordinary equations in native Relay, with no guest or guest evaluator."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys

from ordinary_cases import (
    case_values, equations, expected_cases, expected_gp, expected_mc_cases, expected_ov_ms,
)
from ordinary_checks import (
    ROOT, CheckFailure, check, check_eq, multiset, nat_sexp, parse_sexps, run_relay_snippet,
)


# Current observations of the caller's syntax when no equation applies.
# A held lambda here retains its original binder depth.
MISSES = {
    "f1-true": ("f1", True),
    "f1-pair": ("f1", ("Pair", "zero", "zero")),
    "f1-fn": ("f1", ("Lam", ("idx", 0))),
    "addr-true": ("add-r", nat_sexp(1), True),
    "addr-evalarg": ("add-r", nat_sexp(1), False),
    "mul-true": ("mul-mc", True, nat_sexp(1)),
    "alt3-false": ("alt3", nat_sexp(1), ("Pair", "zero", True), False),
    "even-true": ("even-mc", True),
    "odd-false": ("odd-mc", False),
    "even-mix-true": ("even-mix", True, nat_sexp(1)),
}

PATTERN_MISSES = {
    "miss-only-true": ("only-true", False),
    "miss-nested-inner": ("nested", ("Pair", True, "zero")),
    "miss-nested-outer": ("nested", True),
    "miss-deep-depth3": ("deep", ("Pair", ("Pair", True, nat_sexp(1)), ("Pair", False, ("Pair", "zero", True)))),
    "miss-combine-slot1": ("combine", False, True),
    "miss-combine-fn": ("combine", ("Lam", ("idx", 0)), "zero"),
    "miss-ov-neither": ("ov", nat_sexp(1), False),
    "miss-f-empty": ("f-empty", True),
}

# These describe the current evaluator. In particular, selection on a
# residual application is still an open design question.
CALLS = {
    "case-true": (),
    "case-on-miss": (),
    "lazy-skip": "zero",
    "lazy-take": ("add-r", nat_sexp(1), True),
    "nest-miss": ("f1", ("f1", True)),
    "over-app": (("f1", True), "zero"),
    "carry-miss": ("succ", ("f1", True)),
    "partial-slot0-val": ("mul-mc", True),
    "partial-slot0-apply": (("mul-mc", True), nat_sexp(1)),
    "partial-slot0-empty": (),
    "partial-empty-true": (),
    "partial-slot1-miss": (("add-r", nat_sexp(1)), True),
}

PATTERNS = {
    **{tag: (value,) for tag, value in case_values.items()},
    "case-bool-miss": (),
    "case-nested-miss": (),
    "case-commit-empty": (),
    "case-if-sep": (("if", "zero", "zero", nat_sexp(1)),),
    "order-ov-ae": (),
    "order-ov-ea": (),
}

# Two identical alternatives give two occurrences. Independent choices
# in the two argument positions produce all four combinations.
DUPLICATES = {
    "dup2": [("add-r", "zero", True)] * 2,
    "dup4": [("add-r", n, b) for n in ("zero", nat_sexp(1)) for b in (True, False)],
}


def verify(rows: list) -> int:
    groups = {
        "Case": expected_cases,
        "McCase": expected_mc_cases,
        "Miss": MISSES,
        "CaseSep": CALLS,
        "GpCase": expected_gp,
        "GpMiss": PATTERN_MISSES,
        "GenCase": PATTERNS,
        "OvCase": expected_ov_ms,
        "DupCase": DUPLICATES,
    }
    remaining = {(g, t): v for g, cases in groups.items() for t, v in cases.items()}
    for row in rows:
        check(isinstance(row, tuple) and len(row) == 3, f"malformed observation {row!r}")
        group, tag, observed = row
        key = group, tag
        check(key in remaining, f"unexpected or repeated observation {key!r}")
        expected = remaining.pop(key)
        if group in ("OvCase", "DupCase"):
            check(isinstance(observed, tuple), f"expected a bag in {key!r}")
            check_eq(multiset(observed), multiset(expected), f"occurrences for {key!r}")
        else:
            check_eq(observed, expected, f"value for {key!r}")
    check(not remaining, f"missing observations {list(remaining)}")
    return len(rows)


def explicit_fallback(binary: Path) -> None:
    # A fallback for a closed empty input observes the producer before
    # the value arms run. This example needs neither a variable arm nor
    # any assumption about the treatment of an unresolved application.
    rows = run_relay_snippet(binary, """
!(NoInput (answers:values (reify (let $x (fail) (fail)))))
!(Dropped (answers:values (reify (let $x ready (fail)))))
!(NoInputCase (answers:values (reify (case (fail) ((Empty absent) (ready (fail)))))))
!(DroppedCase (answers:values (reify (case ready ((Empty absent) (ready (fail)))))))
!(AllFail (answers:values (reify (case (amb (fail) (fail)) ((Empty absent) (ready (fail)))))))
!(OneHit (answers:values (reify (case (amb ready (fail)) ((Empty absent) (ready (fail)))))))
!(TwoHits (answers:values (reify (case (amb ready ready) ((Empty absent) (ready seen))))))
""")
    check_eq(rows, [
        ("NoInput", ()), ("Dropped", ()),
        ("NoInputCase", ("absent",)), ("DroppedCase", ()),
        ("AllFail", ("absent",)), ("OneHit", ()), ("TwoHits", ("seen", "seen")),
    ], "the continuation can erase a distinction needed by a fallback")

    # Check the two possible writes across interruptions. This is a
    # separate observation from the mathematical result about bags.
    jobs = """
!(let $p (work:live (case (amb ready (fail))
                  ((Empty (add-atom &self (fired absent)))
                   (ready (let $_ (add-atom &self (fired seen)) (fail))))))
    (let $before (take $p 2 GRANT) (Pages $before (take $p 2 1000))))
!(match &self (fired $x) (Writes $x))
!(let $p (work:live (case (amb (fail) (fail))
                  ((Empty (let $_ (add-atom &self (fallback fired)) absent))
                   (ready (fail)))))
    (let $before (take $p 2 GRANT) (Pages $before (take $p 2 1000))))
!(match &self (fallback $x) (Fallback $x))
"""
    states = [set(), set()]
    for grant in range(25):
        rows = run_relay_snippet(binary, jobs.replace("GRANT", str(grant)))
        check_eq(len(rows), 4, f"two jobs and two write observations at {grant}")
        check_eq(rows[1::2], [("Writes", "seen"), ("Fallback", "fired")],
                 f"each job writes exactly once at {grant}")
        for i, expected in enumerate(((), ("absent",))):
            tag, first, last = rows[2 * i]
            check_eq((len(first), len(last)), (3, 3), "two well-formed pages")
            check_eq((tag, first[0], last[0], last[2]), ("Pages", "Page", "Page", "complete"),
                     f"final page of job {i} at {grant}")
            states[i].add(first[2])
            if first[2] == "complete":
                check_eq(last[1], (), "a finished job stays finished")
            check_eq(first[1] + last[1], expected, f"delivery of job {i} at {grant}")
    check_eq(states, [{"paused", "complete"}] * 2, "each job pauses and can also finish in one visit")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    args = parser.parse_args()
    probes = parse_sexps('(Pair False 1) (Pair 0 1) (Pair False True) zero "zero"')
    check_eq(len(multiset(probes)), 5, "distinct native atoms must survive bag comparison")
    source = "".join(equations(name) for name in ("recursive", "clauses", "misses", "patterns"))
    calls = Path(__file__).with_name("ordinary") / "native.metta"
    binary = args.binary.resolve(strict=True)
    rows = run_relay_snippet(binary, source + calls.read_text())
    n = verify(rows)
    explicit_fallback(binary)
    print(f"PASS: {n} native Relay programs, 7 fallback observations and 25 pairs of live jobs")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except CheckFailure as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
