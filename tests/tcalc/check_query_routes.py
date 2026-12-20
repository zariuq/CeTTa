#!/usr/bin/env python3
"""Check composition through an intermediate table with a different signature."""

import argparse
import json
from pathlib import Path
import subprocess

from check_ordered_schedules import (
    A, B, BLUE, BUDGET, D, EQUATIONAL, MODULES, ROOT, WRAPPED, action,
    ctor, projection, query_plan, typed_values, want,
)
from guest_derivations import compile_theory, display, forms


SOURCE = MODULES / "QueryPorts.module"
FILE = json.dumps(str(SOURCE))
LIBRARY = json.dumps(str(ROOT / "lib/tcalc_gslt_ind.metta"))


def single(stage):
    return f"(diagram (stages {stage}) (arrows) (cone {stage} (routes (word))))"


def along(start, end, mapping):
    return f"(along {single(start)} (legs (via (to {end} {mapping}))) {single(end)})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    binary, work = args.cetta.resolve(strict=True), args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def evaluate(name, *commands):
        path = work / f"{name}.metta"
        path.write_text("\n".join((f"!(import! &self {LIBRARY})", *commands, "")))
        result = subprocess.check_output([binary, path], cwd=ROOT, text=True)
        path.with_suffix(".out").write_text(result)
        loaded, *answers = forms(result)
        assert loaded == "true" and len(answers) == len(commands), (name, result[:250])
        return answers

    first = query_plan()
    second = ('(interpret (sorts) (operators) (judgments ("got" "kept" (ports "port3" "port0"))) '
              '(rewrites ("Issued" "Publish")))')
    direct = action({"A": '"Wrap"("C"())', "B": '"D"()'}, [("want", "kept")], [("Grant", "Publish")])
    final = work / "Published.tcalc"
    compiled, kinds = evaluate("kinds", compile_theory(SOURCE, "Published", final),
        f'''!(let (TheoryMapWitnesses (MapSource $syntax $_ $_ $_ $_) $_ $_ $_)
               (gslt:check-transform-map ({FILE} "Caller") ({FILE} "Receiver") LNil {first} "{BUDGET}")
              (kinds (gslt:stage-kind $syntax ("query" "want"))
                     (gslt:stage-kind $syntax (QueryTypes "want"))
                     (gslt:stage-kind $syntax ("body" "Box" 0))
                     (gslt:stage-kind $syntax (HashBag "T"))
                     (gslt:stage-kind $syntax (HashSet "T"))))''')
    assert compiled[:2] == ("compiled", '"Published"')
    assert kinds == ("kinds", "none", "none", "none", ("some", "bag"), ("some", "set"))

    for name, converted in (("literal", False), ("converted", True)):
        old, selected = (B, D) if converted else (A, WRAPPED)
        before = typed_values("want", ["T", "Tag"], [(old, BLUE)])
        mid = typed_values("got", ["Tag", "T", "T", "T"], [projection(selected)])
        after = typed_values("kept", ["T", "Tag"], [(selected, BLUE)])
        sender = f'(stage {FILE} "Caller" (relations {before}))'
        middle = f'(stage {FILE} "Receiver" (relations {mid}))'
        receiver = f'(stage {FILE} "Published" (relations {after}))'
        route = f"(then-map {along(sender, middle, first)} {along(middle, receiver, second)})"
        start, end = ctor("Run", A, BLUE), ctor("Out", BLUE)
        question = f'(between (at {sender} "T" {start}) (at {sender} "T" {end}))'
        step = f'(prove "T" {start} ~> {end} (witness (rewrite "Grant" (at) {end} (premises {want(converted)}))))'
        proof = f'(prove "T" {start} ~>* {end} (witness {step}))'
        effort = "(work 50000 (internal equational))" if converted else "50000"
        transport = f"!(gslt:transport-transform-at {route} {question} {proof} LNil {effort})"
        [answer] = evaluate(name, transport)
        assert answer[0] == "found", display(answer)[:300]
        path = display(answer[-1])
        assert f'(fact "kept" (sorts "T" "Tag") (tuple {selected} {BLUE}))' in path
        assert path.count('(forward "Rename"') == int(converted)
        program = final.read_text() + after + f"\n(check-proof {path})\n"
        profile = EQUATIONAL if converted else BUDGET
        replay = subprocess.check_output([binary, "--lang", "tcalc", "--profile", profile, "/dev/stdin"],
                                         input=program, cwd=ROOT, text=True)
        assert replay.startswith("(proof checked "), replay
        if converted:
            equivalent = along(sender, receiver, direct)
            [agree] = evaluate("composition", f"!(gslt:compare-transform-maps {route} {equivalent} LNil 50000)")
            assert agree[0] == "Ok" and agree[1][0] == "same-syntax-action"
            # Every field in the selected reply is needed in the middle,
            # even though the last action keeps only positions 3 and 0.
            stale = typed_values("got", ["Tag", "T", "T", "T"], [projection(WRAPPED)])
            [bad] = evaluate("stale", transport.replace(mid, stale))
            assert bad[:2] == ("gslt:refused", '"the receiving stage drops a relation declaration or fact"')
    print("Both routes replayed after composition. A missing intermediate reply was refused.")


if __name__ == "__main__":
    main()
