"""Check register derivations independently of the preparer's allocation."""
from argparse import ArgumentParser
import os
from pathlib import Path
import subprocess

from conformance import Relay


def check_trace(r, source, answers, events):
    result = subprocess.run([r.binary, "--quiet", "--lang", "relay", "-e", source],
                            capture_output=True, text=True, timeout=30, check=True,
                            env=dict(os.environ, CETTA_PREPARED_PURE_DEBUG="events"))
    actual = [s.split("\t")[1] for s in result.stderr.splitlines()
              if s.startswith("relay.plan.v1\t")]
    if actual != events or result.stdout.splitlines() != [f"[{s}]" for s in answers]:
        raise AssertionError((source, answers, events, result.stdout, result.stderr))
    r.count += len(answers)


def review(r):
    # Reversed dependency order and sparse, non-monotone, per-block
    # temporary numbering. Do not use method:prepare to get this witness.
    setup = """(= (times $x $y) (* $x $y))
!(bind! &f (fn x (if (< x 2) (times x 2) (- (times x 3) 2))))"""
    good = """(IntegerMethod (* - times <)
      (Entry 1 0 (Unless 2 < (Slot 0) 2) (Tail times ((Slot 0) 2))
         (Call 41 times ((Slot 0) 3)) (Set 2 - (Slot 41) 2) (Return (Slot 2)))
      (times 2 5 (Set 53 * (Slot 0) (Slot 1)) (Return (Slot 53))))"""
    mutations = [
        ("Unless 2", f"Unless {cut}") for cut in (-1, 0, 1, 3, 5, 6, 9, 2**32)
    ] + [
        ("Unless 2 <", "Unless 2 <="), ("Call 41", "Call 1"),
        ("Call 41", "Call 0"), ("(Slot 41) 2", "2 (Slot 41)"),
        ("(Slot 41) 2", "(Slot 1) 2"), ("Set 2", "Set 41"),
        ("(Slot 0) 3", "(Slot 0) 4"), ("(Slot 0) 3", "(Slot 0)"),
        ("Tail times", "Tail other"), ("times 2 5", "times 1 5"),
        ("times 2 5", "times 2 6"), ("(Slot 1)) (Return", "(Slot 0)) (Return"),
        ("Entry 1", "Entry 2"), ("Entry 1 0", "Entry 1 1"),
        ("(* - times <", "(- times <"), ("(* - times <", "(* * - times <"),
        ("(* - times <", "(unused * - times <"),
        ("(Call 41", "(Set 19 + 1 1) (Call 41"),
        ("(Return (Slot 53))", "(Return (Slot 53)) (Return 0)"),
        ("(Set 53", "(Set 1"), ("(Slot 53)", "(Slot -1)"),
        ("(Slot 53)", "(Slot 53 0)"), ("(Slot 53)", "(Slot 53.0)"),
        ("(Slot 0) 2)", "(Slot 0) 2.0)"),
    ]
    proposals = [good]
    for old, new in mutations:
        if old not in good:
            raise AssertionError(old)
        proposals.append(good.replace(old, new, 1))
    # No disconnected cycle can add its own premises to the witness.
    proposals.append(good.replace("(* -", "(loop * -")[:-1]
                     + " (loop 1 7 (Tail loop ((Slot 0)))))")
    script = setup + "\n(= (loop $x) (loop $x))\n" + "\n".join(
        f"!(method:check &f (quote {p}))" for p in proposals)
    check_trace(r, script, ["matches"] + ["different"] * (len(proposals)-1),
                ["review"] * len(proposals))


def changes(r):
    # Both registry and Space matter. A repeated test of the same theory
    # should need neither a second replay nor an allocation of register code.
    check_trace(r, """
        (= (diff $a $b) (- $a $b))
        !(bind! &m (method:prepare (fn y (diff y 1))))
        !(add-atom &self (= (irrelevant $x) $x))
        !(method:valid &m)
        !(App &m 3)
        !(remove-atom &self (= (diff $a $b) (- $a $b)))
        !(add-atom &self (= (diff $a $b) (- $b $a)))
        !(method:valid &m)
        !(App &m 3)
        !(remove-atom &self (= (diff $a $b) (- $b $a)))
        !(add-atom &self (= (diff $u $v) (- $u $v)))
        !(method:valid &m)
        !(App &m 3)
        !(bind! - +)
        !(method:valid &m)
        !(method:check (method:source &m) (method:plan &m))
        !(App &m 3)
    """, ["True", "2", "False", "-2", "True", "2", "False", "outside-fragment", "4"],
        ["lower", "retained", "replay", "replay", "review"])


def equations(r):
    # A handwritten register derivation of the update (g, b) -> (g*1, g*0+b+1).
    # Read it directly from the two clauses, including the predecessor's scope.
    setup = """!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(import! &self link)
    !(bind! &m (eqs:install (quote (Source
       (Record (: rec.plus (Pi n Nat (Pi m Nat Nat))))
       (Record (= (rec.plus zero $x) $x))
       (Record (= (rec.plus (succ $k) $b) (succ (rec.plus $k $b))))))))"""
    loop = """(IntegerMethod (scan-nat <= + * -)
      (Entry 1 0 (Tail scan-nat ((Slot 0) 0 1 0)))
      (scan-nat 4 1 (Unless 5 <= (Slot 0) 0)
        (Set 17 * (Slot 2) 7) (Set 31 + (Slot 17) (Slot 3)) (Return (Slot 31))
        (Set 4 - (Slot 0) 1) (Set 5 + (Slot 1) 1)
        (Set 21 * (Slot 2) 1) (Set 22 * (Slot 2) 0)
        (Set 23 + (Slot 22) (Slot 3)) (Set 24 + (Slot 23) 1)
        (Tail scan-nat ((Slot 4) (Slot 5) (Slot 21) (Slot 24)))))"""
    line = """(IntegerMethod (+ *) (Entry 1 0 (Set 11 * (Slot 0) 1)
        (Set 77 + 7 (Slot 11)) (Return (Slot 77))))"""
    requests, want = [], []
    for plan, question, edits in [
        (loop, "aff:review &m 7", [("Unless 5", "Unless 4"), ("Set 31", "Set 17"),
          ("(Slot 2) 7", "(Slot 2) 8"), ("Set 21 *", "Set 21 +"),
          ("(Slot 23) 1", "(Slot 23) 0"), ("(Slot 22)", "(Slot 26)"),
          ("(Slot 3)) (Set 24", "(Slot 2)) (Set 24"),
          ("(Slot 4) (Slot 5)", "(Slot 5) (Slot 4)"),
          ("(Slot 0)", "$open"), ("(Slot 2) 1", "$argument 1")]),
        (line, "link:review &m rec.plus 7", [("11 *", "11 +"), ("77 + 7", "77 + 8"),
          ("Slot 77", "Slot 11"), ("Slot 11", "Slot 0"), ("(Slot 0)", "$input")])
    ]:
        for i, (x, y) in enumerate([("", "")] + edits):
            if x not in plan:
                raise AssertionError(x)
            requests.append(f"!({question} (quote {plan.replace(x, y, 1)}))")
            want.append("different" if i else "matches")
    check_trace(r, setup + "\n" + "\n".join(requests), want, [])
    for bound, verdict in [(2**63-1, "matches"), (2**63, "outside-fragment")]:
        wide_line = line.replace("77 + 7 ", f"77 + {bound} ")
        wide_loop = loop.replace("(Slot 2) 7", f"(Slot 2) {bound}")
        check_trace(r, setup + f"""
            !(link:review &m rec.plus {bound} (quote {wide_line}))
            !(aff:review &m {bound} (quote {wide_loop}))
        """, [verdict, verdict], [])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    r = Relay(parser.parse_args().binary)
    review(r)
    changes(r)
    equations(r)
    print(f"PASS: {r.count} plan evidence judgments, edits and route controls")


if __name__ == "__main__":
    main()
