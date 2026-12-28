#!/usr/bin/env python3
"""Check guest continuations with live senders and independently computed histories."""
from __future__ import annotations

import argparse
from pathlib import Path

from check_experiment_plans import (
    VPASS, build_finite_matrix, outcome, plan_to_metta, py_eval_plan, py_type_plan,
    run_with_module, val_to_metta,
)
from transport_support import ROOT, check

EXAMPLE = ROOT / "examples/relay/experiments_in_flight.metta"
LIVE = """[(Revision (BadReply endpoints) (Selected (Consult 0 () measurement (succ zero))) (Page () (interrupted stale)) ((Open)) (BadReply endpoints) (Asked (Consult 1 () measurement (succ (succ zero))) Initial) (Yielded (Pair (succ (succ zero)) Pass)) 2 (Replayed (Yielded (Pair (succ (succ zero)) Pass))) (ChangedReply 0) (Committed ((Withdrawn))))]
[(AfterEdit (Asked (Consult 1 () measurement (succ zero)) Initial) (Prior (Page () (interrupted stale)) ((Open))) (Split True 1) (Yielded (Pair Fail Pass)) (Replayed (Yielded (Pair Fail Pass))) (ChangedReply 1) (HandBack two-readings))]""".splitlines()

CONTROLS = """
!(let* (((Launched $h) (start (intent:start probe 1) &strict))
        ((Queued $item $selected) (queue $h (pull $h) False))
        ($withdraw (consult:withdraw $item))
        ($again (pull $h)))
   (Interrupted $withdraw (consult:describe $again) (consult:events $again)))
!(let* (((Launched $h) (start (intent:start prior 1) &strict))
        ((Queued $item $selected) (queue $h (pull $h) False))
        ($past (consult:events (pull $h)))
        ((Launched $later) (start (intent:start replacement 1) (after "LenientLab" &stage $past))))
    (Conflict (reread &strict $past) (reread &lenient $past) (pull $later)))
!(let (Lab $choose) &lab (App $choose (quote (Prepare "StrictLab" (Return zero) 0))))
!(case (prepare "StrictLab" (quote (Measure Pass (fn b (Return b)))))
   (((TypeUnproved (NotDerived $why)) IllTyped) ($other $other)))
!(reread &strict ())
!(reread &strict (quote (bad)))
!(reread &strict (quote (($x))))
!(reread (prepare "StrictLab" (quote (Abort TCount))) ())
!(reread (prepare "StrictLab" (quote (Return zero))) (quote (extra)))
!(reread &strict (quote ((Observed (Consult 0 () measurement (succ zero)) observer (Pair False (Refl False)) wrong False))))
!(reread &strict (quote ((Observed (Consult 0 () measurement zero) observer (Pair False (Refl False)) wrong False))))
"""
EXPECTED = """[(Interrupted (Committed ((Withdrawn))) (Asked (Consult 0 () measurement (succ zero)) stale) ())]
[(Conflict (Next (Consult 1 () measurement zero)) (ChangedReply 0) (Page ((ChangedReply 0)) complete))]
[(TypeUnproved (Pending budget))]
[IllTyped]
[(Next (Consult 0 () measurement (succ zero)))]
[MalformedHistory]
[MalformedHistory]
[(Replayed Halted)]
[TrailingEvents]
[(ChangedReading 0)]
[(ChangedRequest (Consult 0 () measurement (succ zero)) (Consult 0 () measurement zero))]""".splitlines()


def history(events):
    # Generate the expected protocol data from the oracle, never from
    # a receipt emitted by the engine being checked.
    terms = []
    for i, (dose, reply) in enumerate(events):
        bit = str(reply == VPASS)
        raw = f"(Pair {bit} (Refl {bit}))"
        terms.append(f"(Observed (Consult {i} () measurement {val_to_metta(dose)}) "
                     f"observer {raw} (Sigma b Bool (Id Bool b {bit})) {raw})")
    return "(" + " ".join(terms) + ")"


def matrix(binary: Path) -> int:
    # Drive a prefix at a time. An answer alone misses both a spurious
    # question in an unused arm and a missing question before an abort.
    header = """
!(import! &self experiment)
!(bind! &lab (experiment:book (document:text &source)))
(= (probe $name $plan $histories)
   (let (Lab $choose) &lab
     (case (App $choose (quote (Prepare $name $plan 200000)))
       (((Prepared $info $worker $replay) (map-atom $histories $past (App $replay $past)))
        ((TypeUnproved (NotDerived $why)) IllTyped)
        ($other $other)))))
"""
    count = 0
    for policy in ("StrictLab", "LenientLab"):
        source, expected = [header], []
        for name, plan in build_finite_matrix():
            events = []
            if py_type_plan(plan, {}) is None:
                answer = "IllTyped"
            else:
                value, _ = py_eval_plan(plan, policy, {}, events)
                answers = [f"(Next (Consult {i} () measurement {val_to_metta(dose)}))"
                           for i, (dose, _) in enumerate(events)]
                answers.append(f"(Replayed {outcome(value)})")
                answer = "(" + " ".join(answers) + ")"
            prefixes = " ".join(history(events[:i]) for i in range(len(events) + 1))
            source.append(f'!(Test {name} (probe "{policy}" (quote {plan_to_metta(plan)}) '
                          f'(quote ({prefixes}))))')
            expected.append(f"[(Test {name} {answer})]")
        actual = run_with_module(binary, "\n".join(source))
        check(len(actual) == len(expected), (policy, len(expected), len(actual), actual[-2:]))
        for line, want in zip(actual, expected, strict=True):
            check(line == want, (policy, want, line))
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve()
    live = run_with_module(binary, EXAMPLE)
    check(live == LIVE, ("live", LIVE, live))
    prelude, marker, _ = EXAMPLE.read_text().partition("; Replace a policy")
    check(marker, "missing live example prelude")
    seen = run_with_module(binary, prelude + CONTROLS)
    check(seen == EXPECTED, ("control", EXPECTED, seen))
    count = matrix(binary)
    print(f"PASS: {len(live)} live revisions, {len(seen)} controls, "
          f"{count} guest/policy pairs with all typed prefixes")


if __name__ == "__main__":
    main()
