#!/usr/bin/env python3
"""Run the same open computation through a diamond and through observed searches."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

from guest_derivations import execute, forms, display


ROOT = Path(__file__).resolve().parents[2]
EXAMPLE = ROOT / "examples" / "tcalc_two_visits.metta"
MODULE = ROOT / "examples" / "TwoVisits.module"
PATH = ('(prove "Term" ("Under" (x. ("Under" (y. ("Pair" ("Request" x y) ("Request" x y)))))) '
        '~>* ("Under" (u. ("Under" (v. ("Pair" ("Done" u v) ("Done" u v)))))))')
JUDGMENT = '(derive finish ("Request" ("Seed") ("Seed")) ("Done" ("Seed") ("Seed")))'


def invoke(binary, *args):
    return subprocess.run([binary, *args], cwd=ROOT, text=True, capture_output=True, check=True).stdout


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
        f'''!(let (Ok (StageProgram $_ $_ $program)) (gslt:compile-probe-stage (tv:d) LNil)
                 (fs:write {json.dumps(str(target))} $program))''',
    ]
    outputs = invoke(binary, "--lang", "petta", "-e", definitions + "\n".join(questions)).splitlines()
    loaded, early, joint, paths, blocked, square, forged, carried, write = outputs
    assert paths == "paths" and blocked == '(TransportPending proper-step-image "Nat")', (paths, blocked)
    assert (loaded, early, write) == ("true", "(not-yet 1)", "()"), outputs
    assert 'the two routes give different syntax actions' in square, square
    assert 'the target does not replay the image of the rule' in forged, forged
    for result in (joint, carried):
        assert result.startswith("(Ok (together (prove ") and "(finish " in result, result
        for position in range(2):
            for name in ('forward "Wake"', 'rewrite "Admit"', 'rewrite "Release"'):
                assert f'({name} (at 0 0 0 0 {position})' in result, result
        assert '("Green" ("Zero"))' in result and '("Waiting" ^1 ^0)' in result, result
    print("Both occurrences and the judgment replay at D and after transport from B to C.")
    return target.read_text()


def control_programs(binary, program):
    def without(line):
        remaining = [row for row in program.splitlines() if not row.startswith(line)]
        assert len(remaining) == len(program.splitlines()) - 1
        return "\n".join(remaining)

    def proof(text, goal):
        return execute(binary, text, goal, 150000)

    # A path between equation representatives has two distinct uses
    # of Wake and no proper firing. The step question must fail.
    comparison = PATH.replace('"Done"', '"Job"')
    converted, status = proof(program, comparison)
    assert status.startswith("(proof proved ") and converted.count('"Wake"') == 2, status
    assert "(rewrite " not in converted and all(
        f"(at 0 0 0 0 {pos})" in converted for pos in (0, 1)), converted
    assert proof(program, comparison.replace("~>*", "~>"))[-1].startswith("(proof refused ")
    assert proof(program, comparison[:-1] + " " + converted + ")")[-1].startswith("(proof checked ")

    witness, verdict = proof(program, PATH)
    assert verdict.startswith("(proof proved "), verdict
    assert proof(program, PATH[:-1] + " " + witness + ")")[-1].startswith("(proof checked ")
    # Keep both endpoints and the derivation shape. Change only the selected site.
    for original, changed in [('(at 0 0 0 0 1)', '(at 0 0 0 0 0)'),
                              ('rewrite "Open"', 'rewrite "Closed"')]:
        forged = witness.replace(original, changed, 1)
        assert forged != witness
        assert proof(program, PATH[:-1] + " " + forged + ")")[-1].startswith("(proof invalid-witness ")
    for omitted in ['(equation "Wake"', '(rewrite "Open"', '(rewrite "Release"']:
        verdict = proof(without(omitted), PATH)[-1]
        assert verdict.startswith("(proof refused "), (omitted, verdict)


def observed(binary, program, lang, *, history=True):
    def ask(goal, work):
        text = json.dumps(program + "\n" + goal + "\n")
        return f'(tcalc:outcomes {text} "budget={work}")'

    def issues(threads, options, budget=150000):
        src = ('!(import! &self tcalc)\n' + f'(= (act) {ask(PATH, budget)})\n'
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
    assert len(ordinary) == 2 and ordinary[0][-1][:2] == ("proof", "proved"), ordinary
    assert ordinary[1][-1] == ("queried", "finish", "answered"), ordinary[1]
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
            assert Counter(row[-1][:2] for row in limited[1]) == {("proof", "unfinished"): 2, ("queried", "finish"): 2}, (threads, opts, limited[1])
            assert all(row[-1][-1] == "incomplete" for row in limited[1] if row[-1][0] == "queried"), (threads, opts, limited[1])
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
