"""Positive and negative verification of Material.module judgment transport and the tick/tock clock."""
import argparse
import json
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]

PAIR_COMM = """(quote (proves
  (Generalize (fn a (Generalize (fn b
    (Ext (PairSet a b) (PairSet b a)
      (fn x (Assume (In x (PairSet a b))
        (fn h (PairIntro x b a
          (Cases (PairElim h)
            (fn l (Right (Same x b) l))
            (fn r (Left r (Same x a))))))))
      (fn y (Assume (In y (PairSet b a))
        (fn h (PairIntro y a b
          (Cases (PairElim h)
            (fn l (Right (Same y a) l))
            (fn r (Left r (Same y b)))))))))))))
  (All (fn a (All (fn b (Same (PairSet a b) (PairSet b a))))))))"""

SEP_EMPTY = """(quote (proves
  (Restrict (fn x (Same x EmptySet)) Initial (Reflexive EmptySet))
  (In EmptySet (Separate Infinity (fn x (Same x EmptySet))))))"""

NO_TWO_CYCLE = """(quote (proves
  (SetInduction (fn z (All (fn y (Implies (In z y) (Implies (In y z) Falsehood)))))
    (fn x (Assume (All (fn w (Implies (In w x)
                    (All (fn u (Implies (In w u) (Implies (In u w) Falsehood)))))))
      (fn ih (Generalize (fn y (Assume (In x y)
        (fn hxy (Assume (In y x)
          (fn hyx (Apply (Apply (Specialize (Apply (Specialize ih y) hyx) x) hyx) hxy)))))))))))
  (All (fn x (All (fn y (Implies (In x y) (Implies (In y x) Falsehood))))))))"""

BOUNDED_LAW = "(quote (bounded (All (fn x (Implies (In x EmptySet) (Same x x))))))"


def parse_material_order():
    """Independently extract the Material.module profile inheritance order."""
    text = (ROOT / "langdef/relay/Material.module").read_text()
    # Map each 0-arg Theory P() { Wrapper(Base()) } to its ancestor set.
    wrappers = {}
    for m in re.finditer(r"Theory\s+(\w+)\s*\(\s*base\s*:\s*(\w+)\s*\)", text):
        wrappers[m.group(1)] = m.group(2)
    profiles = {}
    for m in re.finditer(r"Theory\s+(\w+)\s*\(\s*\)\s*\{\s*(\w+)\s*\(\s*(\w+)\s*\(\s*\)\s*\)\s*\}", text):
        name, wrapper, arg = m.groups()
        profiles[name] = (wrapper, arg)
    assert set(profiles) == {"Shared", "Common", "Foundation", "Aczel", "Compact", "HOTG"}, profiles

    ancestors = {}
    for p in profiles:
        seen = {p}
        cur = p
        while cur in profiles:
            wrapper, base = profiles[cur]
            seen.add(wrapper)
            seen.add(base)
            cur = base
        ancestors[p] = seen

    order = ["Shared", "Common", "Foundation", "Aczel", "Compact", "HOTG"]
    extends = {a: {b for b in order if ancestors[b] <= ancestors[a]} for a in order}
    return order, extends


def check_lattice(r):
    profiles, extends = parse_material_order()
    lines = ["!(import-as! &self set-transport transport)"]
    want = ["()"]

    lines.append("!(transport:profiles)")
    want.append("(" + " ".join(profiles) + ")")

    maximals = [p for p in profiles if all(q == p or p not in extends[q] for q in profiles)]
    assert maximals == ["Aczel", "Compact", "HOTG"], maximals
    lines.append("!(transport:maximal-profiles)")
    want.append("(" + " ".join(maximals) + ")")

    tops = [p for p in profiles if all(q in extends[p] for q in profiles)]
    assert tops == [], tops
    lines.append("!(transport:ambient-maximum)")
    want.append("None")

    for a, b in product(profiles, profiles):
        cands = [p for p in profiles if p in extends[a] and p in extends[b]]
        greatest = [m for m in cands if all(c in extends[m] for c in cands)]
        assert len(greatest) == 1, (a, b, greatest)
        uppers = [u for u in profiles if a in extends[u] and b in extends[u]]
        lines.append(
            f"!(Pair (transport:extends? {a} {b}) "
            f"(transport:common-fragment {a} {b}) "
            f"(transport:common-extensions {a} {b}))"
        )
        want.append(
            f"(Pair {b in extends[a]} {greatest[0]} ({' '.join(uppers)}))"
        )

    r.check("\n".join(lines), *want)


def check_example(r):
    demo = (ROOT / "examples/relay/clock_transport.metta").read_text()
    pair_sup = "(OrLeft OrRight OrElim ImpIntro AllIntro PairIn PairOut Extensional)"
    sep_sup = "(Refl ContainsEmpty BIdentity SeparationIn)"
    cycle_sup = "(Refl AndIntro OrLeft OrRight PairIn UnionIn DecorationIn)"
    no2_sup = "(ImpIntro ImpElim AllIntro AllElim MembershipInduction)"
    univ_sup = "(Refl AllPoints ComprehensionIn)"
    hotg_sup = "(ImpElim AllIntro AllElim UnivOfIn UnivOfClosed ZFPowerClosed)"

    want = [
        *["()"] * 4,
        "(ProfileOrder (Shared Common Foundation Aczel Compact HOTG) (Aczel Compact HOTG) None () () Common Shared Foundation)",
        *["()"] * 8,
        "(ClockReadings True True False True (Outside foundation cyclic) (Material foundation 2 ((1 2) (0) ())))",
        (
            "(ClockPictureCarry "
            "(CarriedReading (Origin aczel) (Target compact) Member (Material compact 0 ((1 2) (0) ())) (Material compact 1 ((1 2) (0) ())) (Yes (Bisimulation (0 1 2 0 1 2) (0)))) "
            "(BlockedReading (Origin aczel) (Target foundation) Member (Outside foundation cyclic)) "
            "(CarriedReading (Origin aczel) (Target foundation) Equal (Material foundation 2 ((1 2) (0) ())) (Material foundation 0 (())) (Yes (Bisimulation (0 1 2 2) (0)))) "
            "(CarriedReading (Origin aczel) (Target common) Equal (Material common 2 ((1 2) (0) ())) (Material common 0 (())) (Yes (Bisimulation (0 1 2 2) (0)))))"
        ),
        "()",
        "()",
        (
            "(CommonSharedLaw ("
            f"(Crossing Aczel Shared Shared {pair_sup} (VerifiedTransport Aczel Shared Shared)) "
            f"(Crossing Aczel Common Common {pair_sup} (VerifiedTransport Aczel Common Common)) "
            f"(Crossing Aczel Common Foundation {pair_sup} (VerifiedTransport Aczel Common Foundation)) "
            f"(Crossing Aczel Aczel Aczel {pair_sup} (VerifiedTransport Aczel Aczel Aczel)) "
            f"(Crossing Aczel Shared Compact {pair_sup} (VerifiedTransport Aczel Shared Compact)) "
            f"(Crossing Aczel Common HOTG {pair_sup} (VerifiedTransport Aczel Common HOTG))))"
        ),
        "()",
        "()",
        (
            "(CommonConstructiveLaw ("
            f"(Crossing Aczel Common Common {sep_sup} (VerifiedTransport Aczel Common Common)) "
            f"(Crossing Aczel Common Foundation {sep_sup} (VerifiedTransport Aczel Common Foundation)) "
            f"(Crossing Aczel Common HOTG {sep_sup} (VerifiedTransport Aczel Common HOTG)) "
            f"(BlockedTransport (Origin Aczel) (Via Shared) (Target Compact) (UnsupportedRules (ContainsEmpty BIdentity SeparationIn)) (Support {sep_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Aczel) (Via Shared) (Target Shared) (UnsupportedRules (ContainsEmpty BIdentity SeparationIn)) (Support {sep_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))))"
        ),
        (
            "(ClockCycleCrossing "
            "(VerifiedTransport Aczel Aczel Aczel) "
            f"(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (UnsupportedRules (DecorationIn)) (Support {cycle_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Aczel) (Via Common) (Target HOTG) (UnsupportedRules (DecorationIn)) (Support {cycle_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Aczel) (Via Shared) (Target Compact) (UnsupportedRules (DecorationIn)) (Support {cycle_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))))"
        ),
        "(BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (OutsideSignature (Refl)) (Support (Refl)) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
        "()",
        "()",
        (
            "(FoundationNoTwoCycle "
            "(VerifiedTransport Foundation Foundation HOTG) "
            f"(BlockedTransport (Origin Foundation) (Via Common) (Target Aczel) (UnsupportedRules (MembershipInduction)) (Support {no2_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Foundation) (Via Common) (Target Common) (UnsupportedRules (MembershipInduction)) (Support {no2_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Foundation) (Via Shared) (Target Compact) (UnsupportedRules (MembershipInduction)) (Support {no2_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))))"
        ),
        (
            "(ProfileObstructions "
            "(VerifiedTransport Compact Compact Compact) "
            f"(BlockedTransport (Origin Compact) (Via Shared) (Target Foundation) (UnsupportedRules (AllPoints ComprehensionIn)) (Support {univ_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin Compact) (Via Shared) (Target Aczel) (UnsupportedRules (AllPoints ComprehensionIn)) (Support {univ_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            "(VerifiedTransport HOTG HOTG HOTG) "
            f"(BlockedTransport (Origin HOTG) (Via Foundation) (Target Foundation) (UnsupportedRules (UnivOfIn UnivOfClosed ZFPowerClosed)) (Support {hotg_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))) "
            f"(BlockedTransport (Origin HOTG) (Via Common) (Target Aczel) (UnsupportedRules (UnivOfIn UnivOfClosed ZFPowerClosed)) (Support {hotg_sup}) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))))"
        ),
    ]
    r.check(demo, *want)


def check_crossings(r):
    profiles, extends = parse_material_order()

    # Every origin -> target crossing of the Shared pair-commutativity law.
    lines = [
        "!(import! &self theory)",
        "!(import-as! &self set-transport transport)",
        f"!(bind! &pair-comm {PAIR_COMM})",
    ]
    want = ["()", "()", "()"]
    for origin in profiles:
        lines.append(f"!(bind! &art-{origin} (theory:article (theory:derive {origin} &pair-comm 5000)))")
        want.append("()")
        for target in profiles:
            cands = [p for p in profiles if p in extends[origin] and p in extends[target]]
            via = [m for m in cands if all(c in extends[m] for c in cands)][0]
            lines.append(
                f"!(transport:verify (transport:judgment {origin} {target} &pair-comm &art-{origin} 5000) 5000)"
            )
            want.append(f"(VerifiedTransport {origin} {via} {target})")
    r.check("\n".join(lines), *want)

    # Bidirectional Common-fragment crossings (proves and bounded modes) plus
    # bidirectional Foundation <-> HOTG induction crossings and clock bisimilarity.
    r.check(f"""!(import! &self set)
!(import! &self theory)
!(import-as! &self set-transport transport)
!(bind! &sep {SEP_EMPTY})
!(bind! &bnd {BOUNDED_LAW})
!(bind! &no2 {NO_TWO_CYCLE})
!(bind! &tick (set:interpret (Picture 0 ((1 2) (0) ())) aczel))
!(bind! &tock (set:interpret (Picture 1 ((1 2) (0) ())) aczel))
!(bind! &tick5 (set:interpret (Picture 0 ((1 4) (2) (3 4) (0) ())) aczel))

!(transport:verify (transport:derive Foundation Aczel &sep 5000) 5000)
!(transport:verify (transport:derive HOTG Aczel &sep 5000) 5000)
!(transport:verify (transport:derive Common Foundation &sep 5000) 5000)
!(transport:verify (transport:derive Aczel Foundation &bnd 5000) 5000)
!(transport:verify (transport:derive Aczel HOTG &bnd 5000) 5000)
!(transport:derive Aczel Compact &bnd 5000)
!(transport:derive Aczel Shared &bnd 5000)
!(transport:verify (transport:derive HOTG Foundation &no2 5000) 5000)
!(transport:verify (transport:derive HOTG Foundation (set:no-self-members) 5000) 5000)
!(transport:derive HOTG Aczel (set:no-self-members) 5000)
!(set:equal &tick &tick5)
!(let $neg (set:explain (Equal &tick &tock))
   (NegCarry
     (transport:reading Equal &tick &tock $neg compact)
     (transport:reading Equal &tick &tock $neg foundation)))
!(let $edge-empty (set:edge-claim &tick 1)
   (ClockEmptyEdge
     (transport:verify (transport:derive Aczel Aczel $edge-empty 60000) 60000)
     (transport:derive Aczel Foundation $edge-empty 60000)))
""",
        *["()"] * 9,
        "(VerifiedTransport Foundation Common Aczel)",
        "(VerifiedTransport HOTG Common Aczel)",
        "(VerifiedTransport Common Common Foundation)",
        "(VerifiedTransport Aczel Common Foundation)",
        "(VerifiedTransport Aczel Common HOTG)",
        "(BlockedTransport (Origin Aczel) (Via Shared) (Target Compact) (UnsupportedRules (BIdentity BAll)) (Support (BIdentity BAll)) (FragmentCheck (Outside judgment)) (TargetCheck (Outside judgment)))",
        "(BlockedTransport (Origin Aczel) (Via Shared) (Target Shared) (UnsupportedRules (BIdentity BAll)) (Support (BIdentity BAll)) (FragmentCheck (Outside judgment)) (TargetCheck (Outside judgment)))",
        "(VerifiedTransport HOTG Foundation Foundation)",
        "(VerifiedTransport HOTG Foundation Foundation)",
        "(BlockedTransport (Origin HOTG) (Via Common) (Target Aczel) (UnsupportedRules (MembershipInduction)) (Support (ImpIntro ImpElim AllElim MembershipInduction)) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article)))",
        "True",
        "(NegCarry (CarriedReading (Origin aczel) (Target compact) Equal (Material compact 0 ((1 2) (0) ())) (Material compact 1 ((1 2) (0) ())) (No (Separated 2 (0 1 2 0 1 2)))) (BlockedReading (Origin aczel) (Target foundation) Equal (Outside foundation cyclic)))",
        "(ClockEmptyEdge (VerifiedTransport Aczel Aczel Aczel) (BlockedTransport (Origin Aczel) (Via Common) (Target Foundation) (UnsupportedRules (DecorationIn)) (Support (Refl OrLeft OrRight PairIn UnionIn DecorationIn)) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))))",
    )


def check_negative_controls(r):
    # Tampered packets, swapped conclusions, wrong origins, budgets, open variables,
    # non-material profiles, and forged finite reading certificates.
    r.check(f"""!(import! &self set)
!(import! &self theory)
!(import-as! &self set-transport transport)
!(bind! &q (quote (proves Initial (In EmptySet Infinity))))
!(bind! &art (theory:article (theory:derive Aczel &q 5000)))
!(bind! &pkt (transport:judgment Aczel Foundation &q &art 5000))
!(bind! &no2 {NO_TWO_CYCLE})
!(bind! &no2-art (theory:article (theory:derive Foundation &no2 5000)))
!(bind! &tick (set:interpret (Picture 0 ((1 2) (0) ())) aczel))
!(bind! &tock-c (set:interpret (Picture 1 ((1 2) (0) ())) compact))

; Forged transport packets rejected independently by transport:verify
!(let* (($q &q) ($art &art)) (transport:verify (quote (Transported (Origin Aczel) (Via Shared) (Target Foundation) (Support (ContainsEmpty)) $q $art)) 5000))
!(let* (($q &q) ($art &art)) (transport:verify (quote (Transported (Origin Aczel) (Via Common) (Target Foundation) (Support ()) $q $art)) 5000))
!(let* (($q &q) ($art &art)) (transport:verify (quote (Transported (Origin Aczel) (Via Common) (Target Foundation) (Support (ContainsEmpty Refl)) $q $art)) 5000))
!(let* (($art &art)) (transport:verify (quote (Transported (Origin Aczel) (Via Common) (Target Foundation) (Support (ContainsEmpty)) (proves Initial (In Infinity EmptySet)) $art)) 5000))
!(let* (($q &q)) (transport:verify (quote (Transported (Origin Aczel) (Via Common) (Target Foundation) (Support (ContainsEmpty)) $q (derivation junk))) 5000))
!(let* (($no2 &no2) ($no2-art &no2-art)) (transport:verify (quote (Transported (Origin Foundation) (Via Common) (Target Aczel) (Support (ImpIntro ImpElim AllIntro AllElim MembershipInduction)) $no2 $no2-art)) 5000))
!(let* (($q &q) ($art &art)) (transport:verify (quote (Transported (Origin Dependent) (Via Shared) (Target Foundation) (Support (ContainsEmpty)) $q $art)) 5000))
!(transport:verify (quote (NotAPacket)) 5000)

; Wrong origin, invalid article, non-material profiles, and budget honesty
!(transport:judgment Common Foundation &no2 &no2-art 5000)
!(transport:judgment Aczel Foundation &q (quote (derivation junk)) 5000)
!(transport:judgment Dependent Foundation &q &art 5000)
!(transport:judgment Aczel Dependent &q &art 5000)
!(transport:derive Aczel Foundation &q 0)
!(transport:judgment Aczel Foundation &q &art 1)
!(transport:verify &pkt 1)
!(transport:judgment Aczel Foundation &q &art -1)
!(transport:verify &pkt "bad")

; Open-variable safety across every entry point
!(transport:profile? (quote $p))
!(transport:extends? (quote $p) Shared)
!(transport:common-fragment (quote $p) Aczel)
!(transport:common-extensions Aczel (quote $p))
!(transport:step-labels (quote $p) &art)
!(transport:judgment Aczel Foundation (quote $c) &art 5000)
!(transport:derive Aczel Foundation (quote $c) 5000)
!(transport:verify (quote $x) 5000)
!(transport:reading Member (quote $x) &tick (quote $e) compact)

; Finite reading negative controls
!(transport:reading Member &tick &tock-c (set:explain (Member &tick &tick)) compact)
!(transport:reading Member &tick &tick (Yes (Bisimulation (0 1 2 0 1 2) (0))) compact)
!(transport:reading Member &tick (set:interpret (Picture 1 ((1 2) (0) ())) aczel)
   (set:explain (Member &tick (set:interpret (Picture 1 ((1 2) (0) ())) aczel))) unknown)
""",
        *["()"] * 10,
        "(RejectedTransport wrong-fragment)",
        "(RejectedTransport support-mismatch)",
        "(RejectedTransport support-mismatch)",
        "(RejectedTransport (RefusedOrigin Aczel (Rejected article)))",
        "(RejectedTransport (RefusedOrigin Aczel (Outside response)))",
        "(RejectedTransport (BlockedTransport (Origin Foundation) (Via Common) (Target Aczel) (UnsupportedRules (MembershipInduction)) (Support (ImpIntro ImpElim AllIntro AllElim MembershipInduction)) (FragmentCheck (Rejected article)) (TargetCheck (Rejected article))))",
        "(RejectedTransport invalid-profile)",
        "(RejectedTransport invalid-packet)",
        "(RefusedOrigin Common (Rejected article))",
        "(RefusedOrigin Aczel (Outside response))",
        "(Outside profile Dependent)",
        "(Outside profile Dependent)",
        "(PendingTransport Derive Aczel budget)",
        "(PendingTransport Origin Aczel replay)",
        "(PendingTransport Origin Aczel replay)",
        "(Outside budget)",
        "(Outside budget)",
        "False",
        "False",
        "(Unresolved open profile)",
        "(Unresolved open profile)",
        "(Unresolved open article)",
        "(Unresolved open transport)",
        "(Unresolved open transport)",
        "(Unresolved open transport)",
        "(Unresolved open route)",
        "(RefusedReading (Unresolved comparison (aczel compact)))",
        "(RefusedReading (Origin aczel) invalid-source-certificate)",
        "(BlockedReading (Origin aczel) (Target unknown) Member (Unresolved interpretation unknown))",
    )

    # Ordinary set clients stay isolated from set-transport / theory imports.
    r.check("""!(import! &self set)
!(set:empty)
!(set:interpret (Picture 0 ((1 2) (0) ())) foundation)
""", "()", "(Picture 0 (()))", "(Outside foundation cyclic)")


def check_clock_language(r):
    """Compare the checked finite observation to the host's temporal reading."""
    root = ROOT / "examples/relay/clock_region"

    def project(suffix, call, *args):
        source = root.with_suffix(suffix).read_text() + "\n" + call
        p = r.execute(source, "--quiet", "--no-results", *args)
        assert p.returncode == 0 and not p.stderr, (p.returncode, p.stderr)
        return p.stdout

    text = project(".metta", "!(println! (clock-module &turn))")
    assert text == project(".indent.metta", "println!(clock-module(&turn))", "--syntax", "indent")
    wrong = "!(println! (clock-module (method:prepare (transition (reading &time)))))"
    assert project(".metta", wrong).strip() == "(Invalid transition)"
    assert project(".metta", "!(println! (clock-module unprepared))").strip() == "(clock-module unprepared)"
    assert project(".indent.metta", "println!(clock-module(unprepared))",
                   "--syntax", "indent").strip() == "(clock-module unprepared)"

    def invoke(*args):
        return subprocess.check_output([r.binary, *args], text=True, timeout=20)

    some = "(nu X (mu Y (or (and (is tock) (dia X)) (dia Y))))"
    # Require progress at every reachable state to exclude deadlock.
    every = "(nu X (and (and (dia top) (box X)) (mu Y (or (is tock) (and (dia top) (box Y))))))"
    edge = 'FromTock : "tock" ~> "tick";'
    assert text.count(edge) == 1
    with tempfile.TemporaryDirectory() as work:
        page = Path(work) / "Pulse.module"
        script = Path(work) / "Steps.tcalc"
        page.write_text(text)
        image = json.loads(invoke("--oslf", "--ntt", page))
        assert image["sorts"] == ["Clock"]
        assert {rule["name"] for rule in image["rules"]} == {"FromTick", "FromTock"}
        logic = Path(work) / "Predicates.module"
        logic.write_text(invoke("--oslf", "--ntt-module", page))
        constructors = json.loads(invoke("--oslf", "--ntt", logic))["constructors"]
        sorts = {entry["head"]: entry for entry in constructors}
        assert sorts["nu:Clock"]["arguments"][0]["binds"] == "PredClock"
        assert sorts["dia:FromTick"]["result"] == "PredClock"
        for variant, expected in (
            (text, ("established", "established")),
            (text.replace(edge, edge + ' Idle : "tick" ~> "tick";'), ("established", "refuted")),
            (text.replace(edge, ""), ("refuted", "refuted")),
        ):
            page.write_text(variant)
            for formula, want in zip((some, every), expected, strict=True):
                result = invoke("--oslf", page, formula, "tick", "0", "1", "4")
                short, partial, last = map(json.loads, result.splitlines())
                assert short["answer"] == "suspended" and last["answer"] == want, result
                if variant != text:
                    continue
                assert partial["answer"] == "suspended"
                observations = last["observations"]
                assert len(observations) == 2 and all(row["complete"] for row in observations)
                assert {row["term"]: row["targets"] for row in observations} == {
                    '("tick")': ['("tock")'], '("tock")': ['("tick")']}
                for row in observations:
                    [step] = row["edges"]
                    assert step.startswith("(edge (prove ") and step.endswith(")")
                    proof = step[6:-1]
                    changed = proof.replace("FromTick", "FromTock") if "FromTick" in proof else (
                        proof.replace("FromTock", "FromTick"))
                    for claim, verdict in ((proof, "checked"), (changed, "invalid-witness")):
                        script.write_text(image["transform"] + f"(check-proof {claim})\n")
                        assert invoke("--lang", "tcalc", script).startswith(f"(proof {verdict} ")
    print("PASS: clock projection in both syntaxes, native predicates, recurrence and altered evidence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Relay(parser.parse_args().binary)
    check_lattice(r)
    check_clock_language(r)
    check_example(r)
    check_crossings(r)
    check_negative_controls(r)
    print(f"PASS: {r.count} Material profile transport and tick/tock clock checks")


if __name__ == "__main__":
    main()
