#!/usr/bin/env python3
"""Run the same open computation through a diamond and through observed searches."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

from guest_derivations import forms, display
from recorded_actions import words, sequence


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "tcalc_two_visits.metta"
MODULE = ROOT / "examples" / "TwoVisits.module"
PATH = ('(prove "Term" ("Under" (x. ("Under" (y. ("Pair" ("Request" x y) ("Request" x y)))))) '
        '~>* ("Under" (u. ("Under" (v. ("Pair" ("Done" u v) ("Done" u v)))))))')
ACTION = ('(stage.visit walk "Term" (e. ("Under" (x. ("Under" (y. ("Pair" ("Request" x y) ("Request" x y))))))) '
          '(target "Term" (e. ("Under" (x. ("Under" (y. ("Pair" ("Done" x y) ("Done" x y)))))))) '
          'nil (keep (lam (lam (lam ^0))) reached))')
JUDGMENT = '(goal (finish ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed"))) (@ (answer decided)))'


def invoke(binary, *args):
    return subprocess.run([binary, *args], cwd=ROOT, text=True, capture_output=True, check=True).stdout


def export(target):
    return f'''!(let* (((Ok (StageProgram $_ $_1 (StageActions $raw $lang $page $rows)))
                       (gslt:compile-probe-stage (tv:d) LNil))
                 ((Ok $text) (stage:using $raw $lang $page "budget=150000,internal=equational"))
                 ($body (stage:with-operands $text $lang $page {PATH})))
               (fs:write {json.dumps(str(target))} (stage:paths $body $rows)))'''


def verify_movements(receipt, *, recursive=False):
    [actions] = words(receipt)
    if recursive:
        # With recursive premise conversion, Wake fires at the leaf
        # reached by the two binders and the selected Pair arm.
        sites = {"Inside", "First", "Second", "reading.equality.forward.0.Wake",
                 "Admit", "Release", "Open", "Closed"}
        visible = [s for s in actions if s in sites]
        assert visible == [s for arm in ("First", "Second")
                           for s in ("Inside", "Inside", arm, "reading.equality.forward.0.Wake",
                                     "Admit", "Open", "Inside", "Inside", arm, "Release")], visible
        return
    for position, room in enumerate(["First", "Second"]):
        site = f'reading.equality.in."Pair".{position}'
        assert sequence(receipt, 'reading.equality.in."Under".0', "reading.equality.arrow",
                        'reading.equality.in."Under".0', "reading.equality.arrow", site,
                        "reading.equality.forward.0.Wake") == 1, actions
        for rule in ("Admit", "Release"):
            assert sequence(receipt, "Inside", "Inside", room, rule) == 1, actions
    assert actions.count("Open") == 2 and "Closed" not in actions, actions


def compile_and_check(binary, work):
    definitions, main = EXAMPLE.read_text().split("!(tv:check", 1)
    definitions = definitions.replace('"../lib/', '"lib/')
    target = work / "receiving.tcalc"
    # Turn the ticket provider's one step into two, via Red. The map
    # still carries paths but it no longer implements the ticket service.
    slow = work / "Slow.module"
    change = MODULE.read_text().replace("Enabled(Vocabulary)", '''Vocabulary
    Equations { Wake(x:Term, y:Term): "Request"(x,y) = "Job"(x,y); }
    Rewrites { Unlock: "Red"("Zero"()) ~> "Green"("Zero"()); }''')
    assert "Unlock" in change
    slow.write_text(change)
    receiver = json.dumps(str(slow))
    # The only action separating the two sides is on Other. It never occurs in the question.
    questions = [
        "!(tv:check" + main,
        f'!(gslt:rewrite-grades (gslt:check-transform-path-map ("examples/TwoVisits.module" "B") '
        f'({receiver} "C") LNil (tv:id) "budget=100000"))',
        f"""!(let $slow (stage {receiver} "C"
                 (relations (relation-step "mark" (sorts "Nat" ("Ticket" ("Zero")))
                  (from "Nat" 0) (to ("Ticket" ("Zero")) 1))))
                (gslt:check-transform-cone (tv:edge (tv:b) $slow (tv:id)) LNil 100000))""",
        "!(gslt:check-transform-cone (tv:square (tv:id)) LNil 150000)",
        "!(gslt:check-transform-cone (tv:edge (tv:b) (tv:c) (tv:split (operators) 2)) LNil 150000)",
        """!(let* (($q (tv:whole (tv:b)))
                   ($first (tv:one (tv:b)))
                   ($next (tv:edge (tv:b) (tv:c) (tv:split (operators) 1)))
                   ($before (tv:solve $first $q))
                   ($sent (gslt:transport-transform-family (fixed $first) $q $before $next LNil 150000)))
              (gslt:check-transform-family (postcompose (fixed $first) $next) $q $sent LNil 150000))""",
        export(target),
    ]
    outputs = invoke(binary, "--lang", "petta", "-e", definitions + "\n".join(questions)).splitlines()
    loaded, early, joint, paths, blocked, square, forged, carried, write = outputs
    assert paths == "paths" and blocked == '(TransportPending proper-step-image "Nat")', (paths, blocked)
    assert (loaded, early, write) == ("true", "(not-yet 1)", "()"), outputs
    assert 'the two routes give different syntax actions' in square, square
    assert 'the target does not replay the image of the rule' in forged, forged
    for result in (joint, carried):
        assert result.startswith("(Ok (together (prove ") and "(finish " in result, result
        verify_movements(result)
    print("Both occurrences and the judgment replay at D and after transport from B to C.")
    return target.read_text()


def control_programs(binary, program):
    def without(names):
        remaining = [row for row in program.splitlines()
                     if not any(row.startswith(f'(transform "{key}" ') for key in names)]
        assert len(remaining) == len(program.splitlines()) - len(names)
        return "\n".join(remaining)

    def proof(text, goal, witness=None):
        options, prefix = ("record", "") if witness is None else ("replay", display(witness))
        body = text + "\n" + goal + "\n" + prefix + "\n"
        run = subprocess.run([binary, "--lang", "tcalc", "--profile",
                              f"first=answer,{options}=steps,budget=150000", "/dev/stdin"],
                             cwd=ROOT, text=True, input=body, capture_output=True, check=True)
        hdr, *reported, summary = forms(run.stdout)
        assert hdr[0] == "interpretation" and summary[0] == "explored", run.stdout[:200]
        return reported, dict(summary[1:])

    def positive(goal):
        (selected, witness), _ = proof(program, goal)
        assert selected == ("selected", ("answer", "reached")) and witness[0] == "steps"
        read, _ = proof(program, goal, witness)
        assert read == [selected, ("checked", "steps")], read
        return witness

    # A path between equation representatives has two distinct uses
    # of Wake and no proper firing. The step question must fail.
    comparison = ACTION.replace('"Done"', '"Job"')
    converted = positive(comparison)
    labels = [r[1] for r in converted[1:]]
    assert labels.count('"reading.equality.forward.0.Wake"') == 2 and '"stage.move"' not in labels
    for i in [0, 1]:
        assert labels.count(json.dumps(f'reading.equality.in."Pair".{i}')) == 1
    none, summary = proof(program, comparison.replace("visit walk", "visit step"))
    assert not none and summary["finished"] == "true", summary

    witness = positive(ACTION)
    verify_movements(display(("recorded", witness)), recursive=True)
    for old, new in [('Second', 'First'), ('Open', 'Closed')]:
        forged = display(witness).replace(json.dumps(old), json.dumps(new), 1)
        assert forged != display(witness)
        rejected, _ = proof(program, ACTION, forms(forged)[0])
        assert rejected == [("invalid", "steps")], (forged, rejected)
    for omitted in [("reading.equality.forward.0.Wake", "reading.equality.reverse.0.Wake"),
                    ("Open",), ("Release",)]:
        answers, summary = proof(without(omitted), ACTION)
        assert not answers and summary["finished"] == "true", (omitted, answers, summary)


def observed(binary, program, lang, *, history=True):
    def ask(goal, work):
        text = json.dumps(program + "\n" + goal + "\n")
        return f'(tcalc:outcomes {text} "first=answer,budget={work}")'

    def issues(threads, options, budget=150000):
        src = ('!(import! &self tcalc)\n' + f'(= (act) {ask(ACTION, budget)})\n'
               + f'(= (judge) {ask(JUDGMENT, budget)})\n')
        args = ["--lang", lang]
        if options is None:
            src += '!(act)\n!(judge)'
        else:
            args += ["--profile", "extended", "--num-threads", str(threads)]
            policy = f'(control FIFO (demand all) (workers {threads}) (retain True) (quantum 6) {options})'
            src += f'!(select 0 (search-policy {policy}) (superpose ((act) (judge) (act) (judge))))'
        body = invoke(binary, *args, "-e", src).split("\n", 1)[1]
        if lang == "he":
            body = body.strip()[1:-1].replace("]\n[", "\n")
        return forms(body)

    ordinary = issues(1, None)
    assert len(ordinary) == 2, ordinary
    assert [row[1] for row in ordinary] == [("selected", ("answer", "reached")),
                                            ("selected", ("answer", "decided"))], ordinary
    expected = Counter(ordinary * 2)
    costs = "(costs native-events-v1)"
    record = "(receipts True)"
    if history:
        record += " (history (selections 256) (nodes 512) (bytes 1048576) (owners 20000))"
    statuses = set()
    for threads in (1, 2, 4):
        for price in ("", costs):
            for log in ("", record):
                [observation] = issues(threads, f"(budget 10000) {price} {log}")
                assert observation[0] == "Observation" and Counter(observation[1]) == expected, observation[:2]
                fields = dict(observation[2:])
                assert fields["closed"] == "True" and fields["status"] == "closed", fields["status"]
                if price:
                    cost = display(fields["cost"])
                    assert "(trace-status Complete)" in cost and '(work (Exact ' in cost, cost
                    counts = dict(re.findall(r'\(Counter "(worker-dispatch|worker-join)" (\d+)\)', cost))
                    assert counts["worker-dispatch"] == counts["worker-join"], counts
                    assert (int(counts["worker-dispatch"]) > 0) == (threads > 1), counts
                else:
                    assert "cost" not in fields, fields
                if log and history:
                    assert fields["history"][0] == "History"
                    status = next(value[1] for value in fields["history"][1:] if value[0] == "status")
                    assert status in {"Complete", "Incomplete"}, (threads, status)
                    statuses.add(status)
                elif not log:
                    assert "history" not in fields, fields
    if history:
        assert statuses and statuses <= {"Complete", "Incomplete"}, statuses
    for threads in (1, 2, 4):
        for opts in ("", f"{costs} {record}"):
            [early] = issues(threads, f"(budget 3) {opts}")
            assert early[1] == () and ("status", "suspended") in early, (threads, opts, early[:3])
            [limited] = issues(threads, f"(budget 10000) {opts}", 1)
            # A completed host call may report a suspended proof search, never a manufactured proof.
            assert len(limited[1]) == 4 and all(
                len(row) == 2 and row[-1][0] == "explored" and dict(row[-1][1:])["finished"] == "false"
                for row in limited[1]), limited
    report = f"History reported {sorted(statuses)}." if history else "History disabled at build time."
    print(f"{lang} agreed across 12 policies and two budget cuts at 1, 2 and 4 workers. {report}")
    return ordinary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--without-history", action="store_true", help="test a build without the history recorder")
    args = parser.parse_args()
    args.work.mkdir(exist_ok=True, parents=True)
    binary = args.cetta.resolve()
    program = compile_and_check(binary, args.work.resolve())
    control_programs(binary, program)
    # The compiler above runs in the selected dialect. Observe each
    # dialect through its own reader, with its native Boolean spelling.
    if binary == Path(__file__).resolve().with_name("he_engine.py"):
        binary = Path(os.environ["CETTA_ENGINE"]).resolve(strict=True)
    petta = observed(binary, program, "petta", history=not args.without_history)
    assert petta == observed(binary, program, "he", history=not args.without_history)


if __name__ == "__main__":
    main()
