"""Recompute finite choices from live observations and exercise checked publication."""
import argparse
from itertools import combinations
from pathlib import Path

from ordinary_checks import parse_sexps
from check_standing_readings import PROBE, ROOT, invoke, relay


def subsets(s):
    return [frozenset(c) for n in range(len(s) + 1) for c in combinations(sorted(s), n)]


def selection(models, live):
    # Direct table of active disqualifications, independent of proof paths.
    against = set()
    if "a" in live:
        against.add("green")
    if "b" in live:
        against.add("blue")
    if "c" in live or {"a", "d"} <= live:
        against.update(("green", "blue"))
    if "e" in live:
        against.add("red")
    left = tuple(m for m in models if m not in against)
    if "blue" in left and "u" in live:
        return ("Pending", "evidence")
    if len(left) == 1:
        return ("Selected", left[0])
    return ("Ambiguous", left) if left else "Inconsistent"


def trials(binary):
    rows = """!(import! &self learn)
!(import-as! &self evidence ev)
(= (judge $m (Against $xs)) (not (ev:has $xs $m)))
(= (judge $m Unresolved) (if (== $m blue) (unknown $m) True))
!(bind! &tests (quote (
  (Trial (Given a) (Against (green)))
  (Trial (Given b) (Against (blue)))
  (Trial (Either (Given c) (Given c)) (Against (blue green)))
  (Trial (Via d (Given a)) (Against (blue)))
  (Trial (Both (Given a) (Given d)) (Against (green)))
  (Trial (Given e) (Against (red)))
  (Trial (Given u) Unresolved))))
"""
    cuts = subsets("abcdeu")
    for models in (["red", "green", "blue"], ["blue", "red", "green", "red"], ["red"], []):
        data = " ".join("(" + " ".join(sorted(s)) + ")" for s in cuts)
        questions = f"""
!(let (Ready $ask) &study
   (map-atom (quote ({data})) $s (Pair ($ask (At $s)) ($ask (Why $s)))))
!(let (Ready $ask) &study ($ask Close))"""
        setup = rows + f"!(bind! &models (quote ({' '.join(models)})))\n"
        program = setup + "!(bind! &study (learn:study &models &tests judge))" + questions
        got = relay(binary, program)
        if len(got) != 2 or got[1] != "[cancelled]":
            raise AssertionError(got[-1][:160] if got else "no answers")
        increment = setup + """
!(bind! &original (learn:study &models (cons-atom (car-atom &tests) ()) judge))
!(bind! &study (let (Ready $ask) &original ($ask (More (cdr-atom &tests)))))"""
        extended = relay(binary, increment + questions + "\n!(let (Ready $ask) &original ($ask Close))")
        if extended != got + ["[cancelled]"]:
            raise AssertionError((models, "batch vs extension", extended[0][:160]))
        [(pairs,)] = parse_sexps(got[0])
        for live, (tag, at, why) in zip(cuts, pairs, strict=True):
            expected = selection(models, live)
            if tag != "Pair" or at != expected:
                raise AssertionError((models, live, at, expected))
            if expected[0] != "Selected":
                if why != at:
                    raise AssertionError((models, live, why, at))
                continue
            # Re-run selection at every subcut. Keep every inclusion minimum,
            # even if a different sufficient set uses fewer sources.
            good = [s for s in subsets(live) if selection(models, s) == at]
            minima = {s for s in good if not any(t < s for t in good)}
            (*picked, (kind, supports)) = why
            if (tuple(picked) != at or kind != "Supports" or len(supports) != len(minima)
                    or any(len(set(s)) != len(s) for s in supports)
                    or set(map(frozenset, supports)) != minima):
                raise AssertionError((models, live, why, minima))
    print("PASS: At and Why over 256 source and candidate sets, including duplicates")


def replacements(binary):
    """Compare edited studies with fresh evaluations over all source subsets."""
    def reports(models, live):
        active = []
        if "a" in live:
            active.append((0, "red"))
        if "b" in live or "c" in live:
            active.append((1, "blue"))
        if {"b", "d"} <= live:
            active.append((1, "red"))
        if {"a", "d"} <= live:
            active.append((0, "red"))
        left = [m for m in models if all(m[i] in (bit, "missing", "unknown") for i, bit in active)]
        if any(m[i] in ("missing", "unknown") for m in left for i, _ in active):
            return ("Pending", "evidence")
        values = tuple(("Program", *m) for m in left)
        if len(values) == 1:
            return ("Selected", values[0])
        return ("Ambiguous", values) if values else "Inconsistent"

    cuts = subsets("abcd")
    table = " ".join("(" + " ".join(sorted(s)) + ")" for s in cuts)
    base = [("red", "blue"), ("red", "red"), ("blue", "blue")]
    def show(m):
        return f"(Program {m[0]} {m[1]})"

    setup = """!(import! &self learn)
(= (ask (Ready $f) $q) ($f $q))
(= (source (Program $a $b) (Test $i $v))
   (let $k (if (== $i East) $a $b)
      (if (== $k missing) (amb) (Use $k))))
(= (judge $k (Test $i $v)) (if (== $k unknown) (amb True True) (== $k $v)))
(= (direct (Program $a $b) (Test $i $v))
   (let $k (if (== $i East) $a $b)
      (if (or (== $k missing) (== $k unknown)) (amb) (== $k $v))))
!(bind! &initial (quote ((Trial (Given a) (Test East red))
                         (Trial (Either (Given b) (Given c)) (Test West blue)))))
!(bind! &extra (quote ((Trial (Both (Given b) (Given d)) (Test West red))
                       (Trial (Via d (Given a)) (Test East red)))))
"""
    for position, old in enumerate(base):
        for chosen in [*base, ("missing", "blue"), ("red", "unknown"), ("unknown", "missing")]:
            models = base[:]
            models[position] = chosen
            source = setup + f"""
!(bind! &s (learn:study (quote ({" ".join(map(show, base))})) &initial judge (By source)))
!(bind! &all (ask &s (More &extra)))
!(bind! &change (ask &all (Replace {position} {show(chosen)})))
!(bind! &first (ask &s (Replace {position} {show(chosen)})))
!(bind! &joined (ask &first (More &extra)))
!(bind! &fresh (learn:study (quote ({" ".join(map(show, models))}))
                      (union-atom &initial &extra) direct))
!(ask &change Comparisons)
!(map-atom (quote ({table})) $live
    (let $q (Why $live) (Check (ask &change (At $live)) (ask &change $q)
                            (ask &joined $q) (ask &fresh $q))))
!(map-atom (&fresh &joined &first &change &all &s) $study (ask $study Close))"""
            got = relay(binary, source)
            missing = 2 * chosen.count("missing")
            kept = 2 * sum(a == b for a, b in zip(old, chosen, strict=True))
            counts = f"[(Comparisons (Run {4-kept-missing}) (Reused {kept}) (Unselected {missing}))]"
            closed = "[(cancelled cancelled cancelled cancelled cancelled cancelled)]"
            if len(got) != 3 or got[0] != counts or got[2] != closed:
                raise AssertionError((position, chosen, counts, [r[:210] for r in got]))
            [(rows,)] = parse_sexps(got[1])
            for live, (tag, result, why, joined, fresh) in zip(cuts, rows, strict=True):
                if tag != "Check" or result != reports(models, live) or why != joined or why != fresh:
                    raise AssertionError((models, live, result, why, joined, fresh))
                if result[0] == "Selected":
                    valid = [s for s in subsets(live) if reports(models, s) == result]
                    expect = {s for s in valid if not any(t < s for t in valid)}
                    if (why[:2] != result or why[2][0] != "Supports" or len(why[2][1]) != len(expect)
                            or set(map(frozenset, why[2][1])) != expect):
                        raise AssertionError((models, live, why, expect))
                elif why != result:
                    raise AssertionError((result, why))
    print("PASS: replacements at three positions over 288 live cuts, extensions in both orders and fresh studies")


def changed_map(binary):
    source = PROBE.with_name("changed_map.metta")
    indent = ["--syntax", "indent", source.with_suffix(".indent.metta")]
    flags = ["--quiet", "--lang", "relay", "--print-syntax", "atoms"]
    if invoke(binary, [*flags, source]) != invoke(binary, [*flags, *indent]):
        raise AssertionError("different candidate revisions")
    expected = [
        "[(Comparisons (Run 10) (Reused 0) (Unselected 0))]",
        "[(Maps (Map (Then twice step)) (Map (Then twice step)) (Supports ((west))))]",
        "[(From (Map (Then twice step)) (Predict 7) (Proposed ((Prediction 3 7))))]",
        "[(Comparisons (Run 1) (Reused 1) (Unselected 0))]",
        "[(Maps (Map (Then step step)) (Map (Then twice step)) (Supports ((west))))]",
        "[Committed]", "[(Earlier (Page () (interrupted stale)) cancelled)]",
        "[(From (Map (Then step step)) (Predict 5) (Proposed ((Prediction 3 5))))]",
        "[(Committed ((Prediction 3 5)))]", "[cancelled]", "[((Samples (seed west)) (Prediction 3 5))]",
        "[cancelled]", "[(Outside cancelled)]", "[cancelled]"]
    for args in ([source], indent):
        actual = invoke(binary, ["--quiet", "--lang", "relay", *args]).splitlines()
        if actual != expected:
            raise AssertionError((args, actual))
    text = source.read_text()
    stopped = relay(binary, text.replace("!(publish-east ", "!(request &first Close)\n!(publish-east "), cwd=source.parent)
    if stopped[9] != "[(Withheld (Outside cancelled))]" or stopped[11] != "[((Samples (seed west)) (Slot 3))]":
        raise AssertionError(stopped)
    print("PASS: replacement of a learned map, changed proposal, rechecked publication and closed parent")


def live_map(binary):
    source = PROBE.with_name("live_map.metta")
    flags = ["--quiet", "--lang", "relay"]
    indent = ["--syntax", "indent", source.with_suffix(".indent.metta")]
    atoms = flags + ["--print-syntax", "atoms"]
    if invoke(binary, [*atoms, source]) != invoke(binary, [*atoms, *indent]):
        raise AssertionError("different live map definitions")
    expected = [
        "[(Comparisons (Run 4) (Reused 0) (Unselected 0))]",
        "[(From (Map (Then twice step)) (Predict 7) (Proposed ((Prediction 3 7))))]",
        "[Editing]", "[Busy]", "[(Withheld (invalidated current))]",
        "[(Comparisons (Run 1) (Reused 1) (Unselected 0))]",
        "[(Maps (Map (Then step step)) (Map (Then twice step)) (Supports ((west))))]",
        "[(Comparisons (Run 4) (Reused 0) (Unselected 0))]",
        "[(True True True True)]", "[Committed]",
        "[(Earlier (Page () (interrupted stale)) cancelled)]",
        "[(From (Map (Then step step)) (Predict 5) (Proposed ((Prediction 3 5))))]",
        "[(Committed ((Prediction 3 5)))]", "[cancelled]", "[((Samples (seed west)) (Prediction 3 5))]",
        "[(cancelled cancelled cancelled cancelled)]", "[(cancelled cancelled cancelled)]"]
    for args in ([source], indent):
        actual = invoke(binary, [*flags, *args]).splitlines()
        if actual != expected:
            raise AssertionError((args, actual))
    text = source.read_text()
    # Remove a dependency after proof acceptance, just before delivery.
    late = text.replace("(deliver $east $west $world $study $g $ticket)",
                        "(let $_edit (remove-atom &west (quote (= (stage twice) twice))) "
                        "(deliver $east $west $world $study $g $ticket))", 1)
    actual = relay(binary, late, cwd=source.parent)
    if (not actual[12].startswith("[(Withheld (current invalidated ") or
            actual[14] != "[((Samples (seed west)) (Slot 3))]"):
        raise AssertionError(actual)
    # Race an authorized edit against the very last instruction. Even
    # restoring the same Using fact cannot revive the old proposal.
    for restore in (False, True):
        start = "(edit-helper $world $winner &west twice step)"
        stop = ("($_undo (remove-atom &west (quote (= (stage twice) step)))) "
                "($_redo (add-atom &west (= (stage twice) twice))) "
                "($_close (switch-phase $world (Editing) (Using $winner)))") if restore else ""
        race = text.replace("(commit $g $ticket)",
                            f"(let* ((Editing {start}) {stop}) (commit $g $ticket))", 1)
        got = relay(binary, race, cwd=source.parent)
        remaining = "((Samples (seed west)) (Slot 3)" + (")" if restore else " (Editing))")
        if got[12] != "[stale]" or got[14] != f"[{remaining}]":
            raise AssertionError((restore, got))
    # A missing helper and two different occurrences giving the same
    # answer must both stop selection. The unedited station stays usable.
    prefix = text.split("!(bind! &base")[0]
    for edit in ("!(remove-atom &east (quote (= (stage twice) twice)))",
                 "!(add-atom &east (= (stage twice) twice))"):
        result = relay(binary, prefix + edit + """
!(status &left)
!(status &right)
!(let (Read $new) (refresh &left) (resolve-pair $new &right &ambiguous))
""", cwd=source.parent)
        if result != ["[invalidated]", "[current]", "[(Pending station)]"]:
            raise AssertionError((edit, result))
    edits = ROOT / "benchmarks/relay/station_edits.metta"
    for policy, calls in (("0", 12), ("1", 36), ("4", 18), ("pair", 5)):
        actual = invoke(binary, [*flags, edits, "8", policy])
        prefix = (f"[(Edits 8 (Window {policy}) (Correct True) (Calls {calls}) "
                  "(Closed True cancelled cancelled) (ElapsedNs ")
        if not actual.startswith(prefix):
            raise AssertionError((policy, actual))
    recovery = source.with_name("recover_station.metta").read_text()
    visits = "\n".join(f"!(recover {k})" for k in range(75))
    rows = relay(binary, recovery.replace("!(recover 0)\n!(recover 59)\n!(recover 8000)", visits),
                 cwd=source.parent)
    end = (" (Page () (interrupted stale)) (Denied (interrupted unauthorized)) "
           "stale ((Slot) (Using step)))]")
    expected = ["[(Recovery " + kind + end
                for kind in (["(twice) Replaced"] * 57 + ["() Filled"] * 4 + ["(step) Present"] * 14)]
    if rows != expected + ["[Conflict]", "[2]"]:
        raise AssertionError(("station recovery", rows[:2], rows[55:64], rows[-2:]))
    print("PASS: 75 editor cuts, transfer, lost generation, partial installation and conflict")
    print("PASS: live helper replacement, fresh study at four evidence cuts, missing, duplicate and late edit")


def controls(binary):
    def check(code, *expected):
        got = relay(binary, code)
        if got != [f"[{s}]" for s in expected]:
            raise AssertionError((got, expected))

    def vote(n, k, u, result):
        return f"(Test (Comparisons (Run {n}) (Reused {k}) (Unselected {u})) {result} cancelled)"

    pending = "(Pending evidence)"
    results = [vote(0, 0, 1, pending)] * 4 + [
        vote(1, 0, 0, pending), vote(0, 1, 0, "(Selected True)"), vote(1, 0, 0, "Inconsistent")]
    check(Path(__file__).with_name("study_changes.metta").read_text(),
          "(Outside (Comparison ReadOnlyCollection))", "(Outside (Comparison ReadOnlyCollection))",
          "(Pending (Study waiting))", "0", "(Outside position)", "(Outside position)",
          "(Outside open)", "(Outside position)", "(Selected True)", "(" + " ".join(results) + ")",
          "(Comparisons (Run 0) (Reused 1) (Unselected 0))", pending,
          "(Selected Two (Supports (())))", "(Outside invalidated)", "(Outside invalidated)",
          "cancelled", "cancelled", "cancelled")

    check("""!(import! &self learn)
(= (judge $m Empty) (amb))
(= (judge $m Two) (amb True True))
(= (judge $m Dispute) (amb True False))
(= (judge $m Open) $unbound)
(= (judge $m Residual) (undecided $m))
!(map-atom (quote (Open Empty Two Dispute Residual)) $sample
  (let (Ready $ask) (learn:study (red) (quote ((Trial (Given a) $sample))) judge)
    ($ask (At (a)))))
!(learn:study (red) (quote ((Trial (Both (Given a)) 5))) judge)
!(learn:study (red) (quote ((Trial (Given $x) 5))) judge)
!(let (Ready $ask) (learn:study (red) () judge)
   (map-atom (quote ((Why ()) (Why $x) (Why True) (Why (x)) (Other ()))) $q ($ask $q)))""",
          "(" + " ".join(["(Pending evidence)"] * 5) + ")", "(Outside trial)", "(Outside open)",
          "((Selected red (Supports (()))) (Outside open) (Outside request) (Outside sources) (Outside request))")
    check("""!(import! &self learn)
(= (excludes $x $y) (== $x $y))
(= (judge $x $y) (excludes $x $y))
(= (ask $q) (let (Ready $choose) &trial ($choose $q)))
!(bind! &trial (learn:study (1 2) (quote ((Trial (Either (Given A) (Given B)) 2) (Trial (Given C) 1))) judge))
!(ask (At (A B)))
!(add-atom &self (quote (irrelevant 5)))
!(ask (At (B)))
!(add-atom &self (quote (= (excludes $k $t) True)))
!(ask (At (A B)))
!(ask Close)
!(ask (At (A)))""",
          "(Selected 2)", "(Selected 2)", "(Outside invalidated)", "cancelled", "(Outside cancelled)")
    check("""!(import! &self learn)
!(bind! &readings (new-space))
!(add-atom &readings (Outcome a 1))
!(add-atom &readings (Outcome b 2))
(= (check $m $seen) (let $prediction (match &readings (Outcome $m $v) $v) (== $prediction $seen)))
(= (ask $q) (let (Ready $choose) &trial ($choose $q)))
!(bind! &trial (learn:study (a b) (quote ((Trial (Given east) 2))) check))
!(ask (Why (east)))
!(add-atom &readings (Noise unrelated))
!(ask (Why (east)))
!(add-atom &readings (Outcome b 6))
!(ask (Why (east)))
!(let (Ready $choose) (learn:study (a b) (quote ((Trial (Given east) 2))) check) ($choose (Why (east))))
!(ask Close)""",
          "(Selected b (Supports ((east))))", "(Selected b (Supports ((east))))",
          "(Outside invalidated)", "(Pending evidence)", "cancelled")
    # A million proof choices, one indispensable source.
    check("""!(import! &self learn)
!(import-as! &self evidence ev)
(= (judge $x $y) (== $x $y))
!(bind! &choice (quote (Either (Given source) (Given source))))
!(bind! &many (foldl-atom (range-atom 1 20) &choice $p $i (Both $p &choice)))
!(ev:count &many (source))
!(let* (($p &many)
        ((Ready $ask) (learn:study (red blue) (quote ((Trial $p red))) judge)))
    (Result ($ask (Why (source))) ($ask (At ())) ($ask Close)))""", "1048576",
          "(Result (Selected red (Supports ((source)))) (Ambiguous (red blue)) cancelled)")
    check("""!(import! &self learn)
(= (judge $m $t) (== $m $t))
!(bind! &trial (learn:study (1 2 3) (quote ((Trial (Given east) 2))) judge))
!(let* (((Ready $ask) &trial)
        ((Ready $next) ($ask (More (quote ((Trial (Given west) 3))))))
        ((Ready $later) ($next (More (quote ((Trial (Given north) 2)))))))
   (Series ($ask (At (east))) ($ask (At (west))) ($next (At (east west)))
      ($next (Why (west))) ($later (Why (east north))) ($next Close)
      ($later (At (east))) ($ask (At (east))) ($later Close) ($ask Close)))""",
          "(Series (Selected 2) (Outside sources) Inconsistent (Selected 3 (Supports ((west)))) "
          "(Selected 2 (Supports ((north) (east)))) cancelled (Outside cancelled) (Selected 2) cancelled cancelled)")
    check("""!(import! &self learn)
!(bind! &events (new-space))
(= (judge $m Bad) (chain (add-atom &events Shown) $a True))
(= (judge $m Wait) (let 3 (+ $x 1) True))
!(bind! &root (learn:study (red blue) () judge))
!(let (Ready $ask) &root ($ask (quote (More ((Trial (Given east) Bad))))))
!(let (Ready $ask) &root ($ask (quote (More ((Trial (Given east) Wait))))))
!(space-len &events)
!(let (Ready $ask) &root ($ask (At ())))
!(let (Ready $ask) &root ($ask Close))""",
          "(Outside (Comparison ReadOnlyCollection))", "(Pending (Study waiting))",
          "0", "(Ambiguous (red blue))", "cancelled")
    check(Path(__file__).with_name("study_batches.metta").read_text(),
          "(Selected b (Supports ((west) (east))))",
          "(Outside invalidated)", "(Outside invalidated)", "(Selected b)",
          "(Pending evidence)", "(Selected b)", "(Outside invalidated)", "(Outside invalidated)",
          "cancelled", "cancelled", "cancelled", "cancelled")
    print("PASS: unknown, empty, repeated and open comparisons, bad inputs, edited helper and reads")


def supported_predictions(binary):
    job = PROBE.with_name("supported_prediction.metta")
    source = job.read_text()
    indent = ["--syntax", "indent", job.with_suffix(".indent.metta")]
    flags = ["--quiet", "--lang", "relay", "--print-syntax", "atoms"]
    if invoke(binary, [*flags, job]) != invoke(binary, [*flags, *indent]):
        raise AssertionError("indented support example denotes a different program")

    def run(text):
        got = relay(binary, text, cwd=job.parent)
        old = "[(Old revoked (Page () (interrupted revoked)) revoked cancelled)]"
        if len(got) < 10 or got[2] != old or got[-3:] != ["[cancelled]"] * 3:
            raise AssertionError(got)
        return got

    for reply, out in ((5, 7), (4, 5)):
        text = source.replace("(Obs $x (5))", "(Obs $x (reply))")
        text = text.replace("(Obs $x (4))", f"(Obs $x ({9 - reply}))")
        got = run(text.replace("(Obs $x (reply))", f"(Obs $x ({reply}))"))
        [(first,), (second,)] = parse_sexps(got[0] + got[4])
        if (first[1] != ("Supports", (("west",), ("east",)))
                or second[1] != ("Supports", (("west",),))
                or first[2][:3] != ("ProbeFrontier", 0, 500) or first[2:] != second[2:]
                or got[5] != f"[(Result (Committed ((Prediction 3 {out}))) cancelled)]"
                or got[6] != f"[((Samples (seed west)) (Prediction 3 {out}))]"):
            raise AssertionError(got)
        if reply == 5 and got != invoke(binary, ["--quiet", "--lang", "relay", *indent]).splitlines():
            raise AssertionError("indented run disagrees")

    # Withdrawal after saving the check but before its second grant.
    for state, reason in (("seed", "(Ambiguous 2)"), ("seed west south", "Inconsistent"),
                          ("seed south", "(Changed (Map (Then step step)))")):
        got = run(source.replace("(seed west)", f"({state})"))
        if got[4:7] != [f"[(NoGrant {reason})]", f"[{reason}]", f"[((Slot 3) (Samples ({state})))]"]:
            raise AssertionError(got)
    copied = run(source.replace("(Given west)", "(Both (Given east) (Given west))"))
    if ("(Supports ((east)))" not in copied[0] or copied[4] != "[(NoGrant (Ambiguous 2))]"
            or copied[6] != "[((Slot 3) (Samples (seed west)))]"):
        raise AssertionError(copied)

    # Invalidate the second authorization at the last possible moment.
    invalid = "(Withheld (Outside invalidated))"
    for edit, result, state in (
        ("!(replace-samples &desk (seed))", "(Withheld (Ambiguous 2))", "seed"),
        ("!(replace-samples &desk (seed west south))", "(Withheld Inconsistent)", "seed west south"),
        ("!(replace-samples &desk (seed south))", "Changed", "seed south"),
        # Same selected program, different supporting sources and a stale grant.
        ("!(replace-samples &desk (seed east))", "(Page () (interrupted stale))", "seed east"),
        ("!(let (Ready $ask) &original ($ask Close))", "(Withheld (Outside cancelled))", "seed west"),
        ("!(add-atom &self (quote (= (agrees $m $obs) True)))", invalid, "seed west"),
        ("!(add-atom &self (quote (: x (Definition Nat zero))))", invalid, "seed west"),
        ("!(let (Authorized $why (Proposal $m $c $job $g $t)) &later (world:revoke &desk $g))",
         "(Page () (interrupted revoked))", "seed west"),
        ("!(add-atom &self (quote (irrelevant 5)))", "(Committed ((Prediction 3 7)))", None),
    ):
        got = run(source.replace("!(finish ", edit + "\n!(finish "))
        world = f"((Slot 3) (Samples ({state})))" if state else "((Samples (seed west)) (Prediction 3 7))"
        if got[-5:-3] != [f"[(Result {result} cancelled)]", f"[{world}]"]:
            raise AssertionError((edit, got))
    print("PASS: checked predictions in both syntaxes, overlapping sources, retractions and revocations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    binary = parser.parse_args().binary.resolve(strict=True)
    trials(binary)
    controls(binary)
    replacements(binary)
    changed_map(binary)
    live_map(binary)
    supported_predictions(binary)
