#!/usr/bin/env python3
"""Check dependent provider images, multiplicity and empty table signatures."""

import argparse
from dataclasses import replace
import json
from pathlib import Path
import subprocess

from check_ordered_schedules import (
    BUDGET, ROOT, Request, Runner, action, ctor, declaration,
    phase, plan, query_plan, typed_values,
)
from guest_derivations import display, forms


STAGES = {
    "DependentRows": ("Source", "Target", "Fixed", "Adapters"),
    "QueryIndices": ("Old", "New"),
    "QueryPorts": ("Caller", "Receiver"),
}
ZERO = ctor("Zero")
SUCC = ctor("Succ", ZERO)
LOAD = f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_stage_search.metta"))})'


def mark(*values):
    return typed_values("mark", ["Nat"], [(x,) for x in values])


def indexed(value, count=0, key="view"):
    header = f'(sorts "Nat" ("TagValue" {value}))'
    row = f' (tuple {value} ("Tag" {value}))'
    return f'(relation-table "{key}" {header}{row * count})'


def ports(*fields, source="mark", target="view"):
    templates = " ".join(map(json.dumps, fields))
    return f'(interpret (sorts) (operators) (judgments ("{source}" "{target}" (ports {templates}))))'


SPLIT = ports("port0", '"Tag"(port0)')
WIDEN = ports('"Succ"(port0)', '"Tag"("Succ"(port0))')
FIXED = ports('"Zero"()', '"Tag"("Zero"())')


def arrow(old, new, mapping, before, after):
    def stage(name, rows):
        return f'(stage {declaration(name, STAGES)[1:-1]} (relations {rows}))'
    return f'''!(let (Ok $source) (gslt:compile-probe-stage {stage(old, before)} LNil)
      (case (gslt:checked-arrow $source {stage(new, after)} {mapping} LNil "{BUDGET}")
        (((Ok $map $_)
          (gslt:provider-declarations (gslt:provider-image $map {before}) "{BUDGET}"))
         ($bad $bad))))'''


def tables(*expected):
    result = "LNil"
    for entry in reversed(expected):
        result = ("LCons", forms(entry)[0], result)
    return "Ok", result


def rejected(result):
    assert result[:2] == ("gslt:refused", '"the receiving stage drops a relation declaration or fact"'), result


def split(run):
    before = mark(ZERO, SUCC, ZERO)
    a, b = indexed(ZERO, 2), indexed(SUCC, 1)
    after = a + " " + b
    loaded, projected, missing = run.guest("partition", LOAD,
        arrow("Source", "Target", SPLIT, before, after),
        arrow("Source", "Target", SPLIT, before, a))
    assert loaded == "true" and projected == tables(a, b)
    rejected(missing)
    for rule, x, y, old, new in (("Here", ZERO, SUCC, ("0", "2"), ("0", "1")),
                                 ("Next", SUCC, ZERO, ("1",), ("0",))):
        fact = f'(fact "mark" (sorts "Nat") (tuple {x}))'
        source = f'(prove "Nat" {x} ~> {y} (witness (rewrite "{rule}" (at) {y} (premises {fact}))))'
        run.replay("Source", before, source)
        req = Request("Source", "Target", plan(SPLIT, phase(SPLIT)), source, before, after)
        issued = run.send(rule, req)
        query = issued[1][-1][1][2]
        assert query[0] == "query-use" and query[2] == ("rows", *old)
        assert query[3][1][-1] == ("rows", *new)
        # Interchanging whole tables leaves each local row index intact.
        run.accept(rule + "-reordered", replace(req, after=b + " " + a), issued)
        if rule == "Here":
            fewer = replace(req, after=indexed(ZERO, 1) + " " + b)
            run.refuse("missing-duplicate", fewer, "number of matching replies")
            plain = run.send("membership", replace(fewer, view="native"))
            assert plain[2] == issued[2]
            assert "(fact" in display(plain[2])
    print("Provider rows split by target sort vector and retained their local order.", flush=True)


def empty(run):
    before = typed_values("want", ["T", "Tag"], [])
    after = typed_values("got", ["Tag", "T", "T", "T"], [])
    loaded, closed, fixed, known, wrong, undetermined = run.guest("empty", LOAD,
        arrow("Caller", "Receiver", query_plan(), before, after),
        arrow("Source", "Fixed", FIXED, mark(), indexed(ZERO)),
        arrow("Old", "New", WIDEN, indexed(ZERO, key="mark"), indexed(SUCC)),
        arrow("Old", "New", WIDEN, indexed(ZERO, key="mark"), indexed(ZERO)),
        arrow("Source", "Target", SPLIT, mark(), indexed(ZERO)))
    assert loaded == "true"
    assert closed == tables(after)
    assert fixed == tables(indexed(ZERO))
    assert known == tables(indexed(SUCC))
    rejected(wrong)
    assert undetermined == ("TransportPending", "empty-provider-telescope", '"mark"')
    print("Empty headers used only determined indices. No answering tuple was introduced.", flush=True)


def adapters(run):
    for source, target, projected, kind, provider in (
        ("entry", "item", "flipped", "collection-provider-ports",
         '(collection-members "entry" (sorts (Vec "T") "T"))'),
        ("edge", "incoming", "incoming", "step-provider-ports",
         '(relation-step "edge" (sorts "T" "T") (from "T" 0) (to "T" 1))'),
    ):
        receiving = provider.replace(source, target)
        for instance in (provider, receiving):
            _, status = run.native("Adapters", instance, '(canonical "T" ("A"))')
            assert status[:2] == ("canonical", "checked")
        plain = action({}, [(source, target)])
        template = ports("port1", "port0", source=source, target=projected)
        loaded, renamed, pending = run.guest(source, LOAD,
            arrow("Adapters", "Adapters", plain, provider, receiving),
            arrow("Adapters", "Adapters", template, provider, receiving))
        assert loaded == "true" and renamed == tables(receiving)
        assert pending == ("TransportPending", kind, json.dumps(source))
    print("Provider renamings checked. Non-table port projections retained their own obligations.", flush=True)


def conflicts(run):
    # Repeating the entire declaration is idempotent. Repeating a
    # row within one declaration is observable in the rows view.
    original = mark(ZERO, SUCC, ZERO)
    a, b = indexed(ZERO, 2), indexed(SUCC, 1)
    target = a + " " + b
    different_a = indexed(ZERO, 1)
    different_source = mark(ZERO, SUCC)
    unused = typed_values("unused", ["Nat"], [(ZERO,)])
    other = typed_values("unused", ["Nat"], [(SUCC,)])
    reason = "conflicting interpretations for this relation and signature"

    def stage(name, rows):
        return f'(stage {declaration(name, STAGES)[1:-1]} (relations {rows}))'

    def check(before, after):
        return f'''!(case (gslt:compile-probe-stage {stage("Source", before)} LNil)
          (((Ok $source)
            (case (gslt:checked-arrow $source {stage("Target", after)} {SPLIT} LNil "{BUDGET}")
              (((Ok $_ $_) (admitted)) ($failed $failed))))
           ($error $error)))'''

    def native(name, rows, conflict):
        data = run.files[name].read_text() + rows + f'\n(canonical "Nat" {ZERO})\n'
        result = subprocess.run([run.binary, "--lang", "tcalc", "--profile", BUDGET, "/dev/stdin"],
                                input=data, text=True, capture_output=True, cwd=ROOT)
        if conflict:
            assert result.returncode == 2 and reason in result.stderr, result.stderr
        else:
            assert result.returncode == 0 and "(canonical checked " in result.stdout, result.stderr

    checks = []
    for left, right, failed in (
        (original, target, ""),
        (original + " " + original, target + " " + a, ""),
        (original, target + " " + different_a, "Target"),
        (original, different_a + " " + target, "Target"),
        (original + " " + different_source, target, "Source"),
        (different_source + " " + original, target, "Source"),
        (original, f"{target} {unused} {other}", "Target"),
        (f"{original} {other} {unused}", target, "Source"),
    ):
        native("Source", left, failed == "Source")
        native("Target", right, failed == "Target")
        checks.append(check(left, right))
    loaded, plain, repeated, *invalid = run.guest("conflicts", LOAD, *checks)
    assert loaded == "true" and plain == repeated == ("admitted",)
    assert len(invalid) == 6 and all(item[:2] == ("gslt:refused", json.dumps(reason)) for item in invalid)
    print("Both stage boundaries agree with native acceptance, including unqueried conflicts.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    run = Runner(args.cetta.resolve(strict=True), work, STAGES)
    split(run)
    empty(run)
    adapters(run)
    conflicts(run)


if __name__ == "__main__":
    main()
