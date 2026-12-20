#!/usr/bin/env python3
"""Check ordered answers and publication bounds through the authored word compiler."""

import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from check_private_call_artifacts import installed_queries, read_answers, reference_budget


TREE = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(TREE / "tools/rulec"))
from build_private_call_observer import build, export_strategy


def install(args, module, theory, strategy):
    directory = args.work / strategy
    directory.mkdir(parents=True, exist_ok=True)
    artifact = export_strategy(TREE / "tests/tcalc/modules/cek" / module, strategy, theory, [],
                               args.lean_root, directory)
    library = directory / "observer.so"
    build(args.rulec, artifact, library, [args.cc])
    return directory, library, artifact


def query(args, installed, dialect, requests, sort="Term"):
    directory, library, artifact = installed
    packets = installed_queries(TREE, args.cetta, directory, library, dialect, requests, sort=sort)
    return [decode(artifact, packet[3]) for packet in packets]


def decode(artifact, packet):
    status, work, answers, nodes = packet
    return status, work, read_answers(artifact, answers, nodes)


def retained(args, installed, dialect, subject):
    directory, library, _ = installed
    script = directory / f"retained-{dialect}.metta"
    script.write_text(f'''!(import! &self {json.dumps(str(TREE / "lib/tcalc_gslt_private_calls.metta"))})
(= (emit $kind $packet) (println! (json:stringify (JsonArray ($kind $packet)))))
(= (drive $left $state)
   (if (== $left 0) (emit "error" "no completion")
     (case (tcalc:word-resume $state 1)
       (((tcalc:word-suspended $next $paid)
         (if (== $paid 1) (drive (- $left 1) $next) (emit "error" "incorrect charge")))
        ((tcalc:word-suspended $next $paid $publication)
         (if (== $paid 1) (let $_ (emit "append" $publication) (drive (- $left 1) $next))
             (emit "error" "incorrect publication charge")))
        ((tcalc:word-report $theory $mode $sort $packet) (emit "done" $packet))
        ($bad (emit "error" (repr $bad)))))))
!(let* (($program (tcalc:word-install {json.dumps(str(library))}))
        ($run (tcalc:word-start $program "Term" {json.dumps(subject)} (answers all)))
        ($closed (tcalc:word-close $program)))
    (drive 250 $run))
''', encoding="utf-8")
    process = subprocess.run([args.cetta, "--lang", dialect, "--profile", "extended", "--run-contract", script],
                             cwd=TREE, capture_output=True, text=True, timeout=60, check=True)
    packets = []
    for line in process.stdout.splitlines():
        if line.startswith('"['):
            line = json.loads(line)
        if line.startswith('["'):
            packets.append(json.loads(line))
    assert packets and packets[-1][0] == "done", (dialect, process.stdout, process.stderr)
    assert all(kind == "append" for kind, _ in packets[:-1]), (dialect, packets)
    return [packet for _, packet in packets[:-1]], packets[-1][1]


def branching(args, installed, dialect):
    artifact = installed[2]
    subject = '"Both"("Leaf","Leaf")'
    full, first = query(args, installed, dialect, [(subject, "(answers all 1000)"), (subject, "(answers first 1000)")])
    slots = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]
    expected = [
        (["@", "Result", ["@", "Other" if left == 2 else "Ok"]], ([[5, [[left, []], [right, []]]]], []))
        for left, right in slots
    ]
    assert full[0] == "exhausted" and full[2] == expected, full
    assert first[0] == "satisfied" and first[2] == expected[:1] and first[1] < full[1], first
    early, exact = query(args, installed, dialect, [(subject, f"(answers first {first[1] - 1})"),
                                                     (subject, f"(answers first {first[1]})")])
    assert early == ("pending", first[1] - 1, []) and exact == first, (early, exact)
    intervals, outcome = retained(args, installed, dialect, subject)
    prefix = []
    for name, previous, bound, packet in intervals:
        status, _, values = decode(artifact, packet)
        assert name == "ordered-frontier" and previous == len(prefix) and status == "pending" and values
        prefix.extend(values)
        assert prefix == expected[:len(prefix)] and bound == [len(prefix)], (bound, prefix)
    assert intervals and decode(artifact, outcome) == full, (intervals, outcome)
    return first[1], full[1], len(intervals)


def booleans(args, short, eager, dialect):
    request = [('"And"("False","Loop")', "(answers all 1000)")]
    [small] = query(args, short, dialect, request, "Exp")
    [large] = query(args, eager, dialect, request, "Exp")
    assert small[0] == large[0] == "exhausted", (small, large)
    assert small[2] == [(["@", "False"], ([[1, []]], ["PcPort4_0"]))], small
    assert large[2] == [(["@", "False"], ([[2, []], [1, []]], ["PcPort4_0", "PcPort4_1"]))], large


def cycles(args, installed, dialect):
    open_, zero, closed = query(args, installed, dialect, [
        ('"Try"("Spin")', "(answers all 120)"),
        ('"Try"("Quiet")', "(answers all 0)"),
        ('"Try"("Quiet")', "(answers all 120)"),
    ])
    assert open_[:2] == ("pending", 120) and len(open_[2]) > 1, open_
    for depth, (value, (history, visits)) in enumerate(open_[2]):
        assert (value, history, visits) == (["@", "Done"], [[1, [[0, []]]]] * depth + [[2, []]], [])
    assert zero == ("pending", 0, [])
    assert closed[0] == "exhausted" and closed[2] == [(["@", "Try", ["@", "Quiet"]], ([], []))]


def interrupted_menus(args, installed, dialect):
    artifact = installed[2]
    source = '"Tree"(' * 24 + '"Leaf"' + ')' * 24
    tree = ["@", "Leaf"]
    premise = [1, []]
    for _ in range(24):
        tree = ["@", "Tree", tree]
        premise = [0, [premise]]

    def answer(value, *proofs):
        return value, (list(proofs), [])

    early, slow, other = ["@", "Early"], ["@", "Slow", ["@", "Ready"]], ["@", "Other"]
    cases = [
        ("Start", [answer(early, [2, []]), answer(slow, [3, [premise]])]),
        ("Reverse", [answer(slow, [4, [premise]]), answer(early, [5, []])]),
        ("Room", [answer(other, [7, []]), answer(slow, [6, [[1, []]]], [4, [premise]]),
                  answer(early, [6, [[1, []]]], [5, []])]),
        ("Fallback", [answer(["@", "Fallback", tree])]),
    ]
    subjects = [f'"{name}"({source},"Leaf")' if name == "Room" else f'"{name}"({source})'
                for name, _ in cases]
    records = query(args, installed, dialect, [(subject, f"(answers {mode} 1500)")
                                               for subject in subjects for mode in ("first", "all")])
    for index, (_, expected) in enumerate(cases):
        first, full = records[2 * index:2 * index + 2]
        assert first[0] == "satisfied" and first[2] == expected[:1], first
        assert full[0] == "exhausted" and full[2] == expected, full
    cut = max(records[0][1], records[4][1])
    assert cut < min(records[i][1] for i in (1, 2, 5, 6)), records
    sliced = query(args, installed, dialect, [(subject, f"(answers all {cut})") for subject in subjects])
    for index, (_, expected) in enumerate(cases):
        visible = expected[:1] if index in (0, 2) else []
        assert sliced[index] == ("pending", cut, visible), (subjects[index], sliced[index])

    for index, expected_bounds in ((0, [[1]]), (2, [[0, 0], [0, 1]])):
        intervals, outcome = retained(args, installed, dialect, subjects[index])
        prefix, bounds = [], []
        for name, previous, bound, packet in intervals:
            status, _, values = decode(artifact, packet)
            assert name == "ordered-frontier" and previous == len(prefix) and status == "pending" and values
            prefix.extend(values)
            bounds.append(bound)
        assert bounds == expected_bounds and prefix == cases[index][1][:len(bounds)], (bounds, prefix)
        assert decode(artifact, outcome) == records[2 * index + 1], (intervals, outcome)
    return tuple(record[1] for record in records)


def lambda_(body):
    return ["@", "Lam", ["lambda", body]]


def scoped_beta(args, installed, dialect, mode):
    identity = lambda_(["bound", 0])
    cases = [
        ('"Lam"(^x. "Lam"(^y. "App"("Lam"(^z. z), x)))',
         lambda_(lambda_(["@", "App", identity, ["bound", 1]]))),
        ('"Lam"(^x. "Lam"(^x. "App"("Lam"(^z. z), x)))',
         lambda_(lambda_(["@", "App", identity, ["bound", 0]]))),
        ('"Lam"(^x. "App"("Lam"(^z. "Lam"(^y. z)), x))',
         lambda_(["@", "App", lambda_(lambda_(["bound", 1])), ["bound", 0]])),
        ('"Lam"(^x. "App"("Lam"(^z. z), ? "outside"))',
         lambda_(["@", "App", identity, ["free", "outside"]])),
    ]
    requests = [(subject, limit) for subject, _ in cases
                for limit in ("(answers all 1500)", "(limits 32 1500)")]
    records = query(args, installed, dialect, requests)
    for index, (_, source) in enumerate(cases):
        ordered, metered = records[2 * index:2 * index + 2]
        value, proofs, remaining, kind = reference_budget(mode, source, 32, False)
        assert ordered[0] == "exhausted" and len(ordered[2]) == len(metered[2]) == 1, (ordered, metered)
        answer = ordered[2][0]
        assert answer[0] == value and answer[1][0] == proofs, (answer, value, proofs)
        assert metered[2][0] == (*answer, remaining, kind), (metered, answer)
    self_apply = '"Lam"(^x. "App"(x,x))'
    [divergent] = query(args, installed, dialect, [(f'"App"({self_apply},{self_apply})', "(answers all 120)")])
    assert divergent == ("pending", 120, []), (mode, divergent)
    return tuple(record[1] for record in records[::2])


def scoped_branches(args, installed, dialect):
    directory, library, artifact = installed
    subject = '"Lam"(^x. "Lam"(^y. "Choice"("Pair"(x,y),"Pair"(y,x))))'
    outer, inner = ["bound", 1], ["bound", 0]
    left, right = ["@", "Pair", outer, inner], ["@", "Pair", inner, outer]
    visits = ["PcPort0_0", "PcPort0_0"]
    expected = [(lambda_(lambda_(term)), ([[ordinal, [left, right]]], visits))
                for ordinal, term in enumerate([left, left, right])]
    reports = installed_queries(TREE, args.cetta, directory, library, dialect,
                                [(subject, "(answers all 1500)"), (subject, "(answers first 1500)")])
    full_wire, first_wire = (report[3] for report in reports)
    full, first = decode(artifact, full_wire), decode(artifact, first_wire)
    assert full[0] == "exhausted" and full[2] == expected, full
    assert first[0] == "satisfied" and first[2] == expected[:1] and first[1] < full[1], first

    intervals, outcome = retained(args, installed, dialect, subject)
    prefix, bounds = [], []
    for name, previous, bound, packet in intervals:
        status, _, values = decode(artifact, packet)
        assert name == "ordered-frontier" and previous == len(prefix) and status == "pending" and values
        prefix.extend(values)
        bounds.append(bound)
    assert bounds == [[1], [2]] and prefix == expected[:2], (bounds, prefix)
    assert decode(artifact, outcome) == full, (intervals, outcome)

    spin = '"Lam"(^x. "Choice"("Spin", x))'
    use = '"Lam"(^x. "Use"("Lam"(^y. "Pair"(x,y)), x))'
    reports = installed_queries(TREE, args.cetta, directory, library, dialect,
                                [(spin, "(answers all 120)"), (use, "(answers all 1500)")])
    pending_wire, contextual_wire = (report[3] for report in reports)
    pending, contextual = decode(artifact, pending_wire), decode(artifact, contextual_wire)
    assert pending == ("pending", 120, [(lambda_(inner), ([[2, [["@", "Spin"], inner]]], visits[:1]))]), pending
    capture = ["lambda", ["@", "Pair", outer, inner]]
    assert contextual[0] == "exhausted" and contextual[2] == [
        (lambda_(["@", "Pair", inner, inner]), ([[4, [capture, inner]]], visits[:1]))], contextual

    [refused] = installed_queries(TREE, args.cetta, directory, library, dialect,
                                  [('"Lam"("Spin")', "(answers all 1500)")])
    assert refused == ["ScopedChoice", "SearchScopes", "Term",
                       ["refused", "input is outside its declared constructor sort"]], refused
    return (first[1], full[1]), [full_wire, contextual_wire, pending_wire]


def scoped_premise_joins(args, installed, dialect):
    directory, library, artifact = installed
    joined = '"Lam"(^x. "Join"(^y. "Choice"("Pair"(x,y),"Pair"(y,x))))'
    hit = '"Lam"(^x. "Box"(^y. "Same"(x,x)))'
    miss = '"Lam"(^x. "Box"(^y. "Same"(x,y)))'
    requests = [(source, demand) for source in (joined, hit, miss)
                for demand in ("(answers all 1500)", "(limits 16 1500)")]
    requests.append((joined, "(answers first 1500)"))
    wire = [report[3] for report in installed_queries(TREE, args.cetta, directory, library, dialect, requests)]
    ordered, hit_ordered, miss_ordered = (decode(artifact, wire[i]) for i in (0, 2, 4))
    outer, inner = ["bound", 1], ["bound", 0]
    left, right = ["@", "Pair", outer, inner], ["@", "Pair", inner, outer]
    capture = ["lambda", ["@", "Choice", left, right]]

    def evidence(ordinal):
        return ["premise", ["lambda", [ordinal, [left, right]]]]

    pairings = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)]
    expected = [(lambda_(lambda_(left if a < 2 else right)),
                 ([[5, [capture, evidence(a), evidence(b)]]], ["PcPort0_0", "PcPort0_0"])) for a, b in pairings]
    assert ordered[0] == "exhausted" and ordered[2] == expected, ordered
    first = decode(artifact, wire[-1])
    assert first[0] == "satisfied" and first[2] == expected[:1] and first[1] < ordered[1], first

    assert hit_ordered[0] == "exhausted" and [answer[0] for answer in hit_ordered[2]] == [
        lambda_(lambda_(["@", "Ok"]))], hit_ordered
    miss_value = lambda_(["@", "Box", ["lambda", ["@", "Same", outer, inner]]])
    assert miss_ordered[0] == "exhausted" and miss_ordered[2] == [(miss_value, ([], ["PcPort0_0"]))], miss_ordered
    for read, index in zip((ordered, hit_ordered, miss_ordered), (1, 3, 5), strict=True):
        metered = decode(artifact, wire[index])
        assert metered[0] == "table-closed" and [reply[:2] for reply in metered[2]] == read[2], metered

    intervals, outcome = retained(args, installed, dialect, joined)
    prefix = []
    for name, previous, bound, packet in intervals:
        status, _, values = decode(artifact, packet)
        assert name == "ordered-frontier" and previous == len(prefix) and status == "pending" and values
        prefix.extend(values)
        assert bound == [len(prefix)] and prefix == expected[:len(prefix)], (bound, prefix)
    assert intervals and decode(artifact, outcome) == ordered, (intervals, outcome)
    trio = joined.replace('"Join"', '"Trio"')
    [trio_wire] = [report[3] for report in installed_queries(
        TREE, args.cetta, directory, library, dialect, [(trio, "(answers all 1500)")])]
    triple = decode(artifact, trio_wire)
    triples = [*product(range(2), repeat=3), (2, 2, 2)]
    expected_triples = [
        (lambda_(lambda_(left if choices[0] < 2 else right)),
         ([[12, [capture, *[evidence(i) for i in choices]]]], ["PcPort0_0", "PcPort0_0"]))
        for choices in triples
    ]
    assert triple[0] == "exhausted" and triple[2] == expected_triples, triple
    return (first[1], ordered[1], wire[1][1]), [wire[i] for i in (0, 2, 4)] + [trio_wire]


def scoped_premise_prefixes(args, installed, dialect):
    directory, library, artifact = installed

    def tree(index):
        return '"Tree"(' * 24 + f'"Same"(x,{index})' + ')' * 24

    fast = f'"Lam"(^x. "Box"(^y. "FirstChoice"({tree("x")})))'
    reverse = f'"Lam"(^x. "Box"(^y. "LastChoice"({tree("x")})))'

    def guard(index):
        return f'''"Lam"(^x. "StrictBox"(^y. "FirstChoice"({tree(index)}), ^z. "Same"(x,x)))'''

    subjects = (fast, reverse, guard("x"), guard("y"))
    requests = [(subject, f"(answers {mode} 1500)") for subject in subjects for mode in ("first", "all")]
    wire = [report[3] for report in installed_queries(TREE, args.cetta, directory, library, dialect, requests)]
    results = [decode(artifact, packet) for packet in wire]
    fast_first, fast_all, reverse_first, reverse_all, guard_first, guard_all, miss_first, miss_all = results
    early, late = (lambda_(lambda_(["@", value])) for value in ("Early", "Ok"))
    assert [reply[0] for reply in fast_all[2]] == [early, late], fast_all
    assert [reply[0] for reply in reverse_all[2]] == [late, early], reverse_all
    assert [reply[0] for reply in guard_all[2]] == [late], guard_all
    assert len(miss_all[2]) == 1 and miss_all[2][0][0][2][1][:2] == ["@", "StrictBox"], miss_all
    for first, complete in zip(results[::2], results[1::2], strict=True):
        assert first[0] == "satisfied" and complete[0] == "exhausted" and first[2] == complete[2][:1]
    cut = fast_first[1]
    assert cut < min(fast_all[1], reverse_first[1], guard_first[1], miss_first[1]), results
    partial = query(args, installed, dialect, [(subject, f"(answers all {cut})") for subject in subjects])
    assert partial == [("pending", cut, fast_first[2])] + [("pending", cut, [])] * 3, partial
    for subject, complete in zip((fast, subjects[-1]), (fast_all, miss_all), strict=True):
        intervals, final = retained(args, installed, dialect, subject)
        if subject == fast:
            assert len(intervals) == 1 and intervals[0][:3] == ["ordered-frontier", 0, [1]], intervals
            assert decode(artifact, intervals[0][3])[2] == fast_first[2], intervals
        else:
            assert intervals == [], intervals
        assert decode(artifact, final) == complete, (intervals, final)
    return tuple(result[1] for result in results), wire[1::2]


def compound_premise(args, installed, dialect):
    directory, library, artifact = installed
    sources = (
        '"Lam"(^x. "Gather"("Same"(x,x)))',
        '"Lam"(^x. "Lam"(^y. "Gather"("Same"(x,y))))',
    )
    wire = [report[3] for report in installed_queries(
        TREE, args.cetta, directory, library, dialect, [(source, "(answers all 1500)") for source in sources])]
    accepted, refused = (decode(artifact, packet) for packet in wire)
    assert accepted[0] == refused[0] == "exhausted", (accepted, refused)
    assert len(accepted[2]) == len(refused[2]) == 1, (accepted, refused)
    assert accepted[2][0][0] == lambda_(["@", "Ok"]), accepted
    assert refused[2][0] == (
        lambda_(lambda_(["@", "Gather", ["@", "Same", ["bound", 1], ["bound", 0]]])),
        ([], ["PcPort0_0", "PcPort0_0"]),
    ), refused
    return wire


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("rulec", "cetta", "lean_root", "work"):
        parser.add_argument(key, type=lambda s: Path(s).resolve())
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    fork = install(args, "BranchingPremises.module", "Branches", "LeafValue")
    short = install(args, "LocalEvaluationWords.module", "bools.Bool", "Short")
    eager = install(args, "LocalEvaluationWords.module", "bools.Bool", "Eager")
    loop = install(args, "PremiseValueRoots.module", "Cycles", "Watch")
    menus = install(args, "InterruptedRootMenus.module", "Ordered", "Search")
    modes = ("ByName", "ByValue", "HeadSpine", "Normal", "Applicative", "HybridNormal", "HybridApplicative")
    lambda_machines = {mode: install(args, "LocalEvaluationWords.module", "calculus.Lambda", mode) for mode in modes}
    scoped = install(args, "ScopedOrderedFrontier.module", "ScopedChoice", "SearchScopes")
    scoped_premises = install(args, "ScopedPremiseJoins.module", "ScopedCalls", "JoinScopes")
    singleton = install(args, "ScopedPremiseJoins.module", "SingleCalls", "SingleScope")
    observations, transfers, scopes, packets = [], [], [], []
    for dialect in ("he", "petta"):
        observations.append(branching(args, fork, dialect))
        booleans(args, short, eager, dialect)
        cycles(args, loop, dialect)
        transfers.append(interrupted_menus(args, menus, dialect))
        beta = {mode: scoped_beta(args, machine, dialect, mode) for mode, machine in lambda_machines.items()}
        scoped_work, returned = scoped_branches(args, scoped, dialect)
        joined_work, joined = scoped_premise_joins(args, scoped_premises, dialect)
        prefix_work, prefix_packets = scoped_premise_prefixes(args, scoped_premises, dialect)
        compound_packets = compound_premise(args, scoped_premises, dialect)
        directory, library, artifact = singleton
        [sole] = installed_queries(TREE, args.cetta, directory, library, dialect,
                                   [('"Box"(^x. "Leaf")', "(answers all 1500)")])
        assert decode(artifact, sole[3])[2][0][0] == lambda_(["@", "Ok"]), sole
        scopes.append((beta, scoped_work, joined_work, prefix_work))
        packets.append(returned + joined + prefix_packets + compound_packets + [sole[3]])
    assert observations[0] == observations[1], observations
    assert transfers[0] == transfers[1], transfers
    assert scopes[0] == scopes[1], scopes
    native = args.work / "scoped-ordered-replies.json"
    native.write_text(json.dumps(packets), encoding="utf-8")
    certificate_check = TREE / "tests/tcalc/modules/cek/CheckScopedOrderedReplies.lean"
    subprocess.run(["lake", "env", "lean", "--run", certificate_check, native], cwd=args.lean_root,
                   timeout=60, check=True)
    first, all_, intervals = observations[0]
    print(f"HE and PeTTa agree: first {first} ticks, all {all_} ticks, {intervals} retained intervals")
    print(f"Open menus: first/all work in both dialects {transfers[0]}")
    print(f"Seven lambda strategies in both dialects: ordered work {scopes[0][0]}")
    print(f"Scoped choices first/all work in both dialects {scopes[0][1]}")
    print(f"Scoped joins first/all ordered and metered work in both dialects {scopes[0][2]}")
    print(f"Scoped premise prefixes first/all work in both dialects {scopes[0][3]}")


if __name__ == "__main__":
    main()
