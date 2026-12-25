#!/usr/bin/env python3
"""Exhaust every two-binary-reply table over draft, revise and send.

Calculate the expected answer bag in Python. Check the actual client
under each responder, a proof covering every reply, and (where there
is a send) a refutation using just one addressed pair of replies.
"""
import argparse
from itertools import product
from pathlib import Path

from conformance import Relay


PROOF = """!(case (type:check
  (fn x (IndG Vote (Params) (fn a (Pi y Vote (Ref AllowedAction (Ref combine a y))))
    (Cases
      (Case pass (fn y (IndG Vote (Params) (fn b (Ref AllowedAction (Ref combine pass b)))
        (Cases (Case pass (Refl pass)) (Case veto (Refl pass))) (Indices) y)))
      (Case veto (fn y (IndG Vote (Params) (fn b (Ref AllowedAction (Ref combine veto b)))
        (Cases (Case pass (Refl pass)) (Case veto (Refl pass))) (Indices) y))))
    (Indices) x))
  (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref ask-twice)))
  (((Checked $T) AllLocal)
   ((Rejected $why $q) (Refused $why))
   ($else $else)))"""

AUDIT = """!(import! &self empty (Void))
!(import! &self hedberg (Excluded Found))
!(import! &self policy)
(= (review $client)
  (case (policy:audit Nat Action (quote (Ref rules)) $client)
    (((Found $T $yes)
      (case (type:check $yes (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) $client))
        (((Checked $U) AllLocal) ($other $other))))
     ((Excluded $T $no)
      (case (type:check $no
              (Pi all (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) $client) Void))
        (((Checked $U) Refuted) ($other $other))))
     ($other $other))))
!(review (quote (Ref ask-twice)))
"""

HANDLERS = """
(= (positive zero) pass)
(= (negative zero) veto)
(= (mixed zero) (amb pass veto))
(= (repeated zero) (amb pass pass veto))
!(handle positive (quote (Ref ask-twice)))
!(handle negative (quote (Ref ask-twice)))
!(handle mixed (quote (Ref ask-twice)))
!(handle repeated (quote (Ref ask-twice)))
"""


def client(example, table):
    declarations, rest = example.split("(: combine (Definition")
    _, tail = rest.split("(: ask-twice (Definition")
    client_type, _ = tail.split("(: mixed-refutation (Definition")
    pp, pn, np, nn = table
    return declarations + f"""(: combine (Definition (Pi x Vote (Pi y Vote Action))
  (fn x (fn y (IndG Vote (Params) (fn v Action)
    (Cases
      (Case pass (IndG Vote (Params) (fn w Action)
        (Cases (Case pass {pp}) (Case veto {pn})) (Indices) y))
      (Case veto (IndG Vote (Params) (fn w Action)
        (Cases (Case pass {np}) (Case veto {nn})) (Indices) y)))
    (Indices) x)))))
(: ask-twice (Definition{client_type}"""


def refute(index):
    first, second = list(product(("pass", "veto"), repeat=2))[index]
    return f"""
!(case (type:check
  (fn all (App (Snd (Ref approve Action send (Ref rules) (App (App all {first}) {second})))
           (here Action send (Ref local-only) (nil (Pi s Action Vote)) (Refl veto))))
  (Pi all (Ref AllResults Nat (fn i Vote) Action (Ref AllowedAction) (Ref ask-twice))
      (Pi A (Sort 0) A)))
  (((Checked $T) Refuted) ($other $other)))"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("./cetta"))
    r = Relay(parser.parse_args().binary)
    example = (Path(__file__).resolve().parents[2] / "examples/relay/agent_results.metta").read_text()
    safe = refuted = missed = 0
    for table in product(("draft", "revise", "send"), repeat=4):
        program = client(example, table) + HANDLERS + PROOF + "\n" + AUDIT
        bags = [[f"(Result {table[2*x+y]})" for x, y in product(inputs, repeat=2)]
                for inputs in ((0,), (1,), (0, 1), (0, 0, 1))]
        if "send" in table:
            program += refute(table.index("send"))
            r.check(program, *["()"]*8, *bags, "(Refused endpoints)", "()", "()", "()", "Refuted", "Refuted")
            refuted += 1
            if table[0] != "send" and table[3] != "send":
                missed += 1
        else:
            r.check(program, *["()"]*8, *bags, "AllLocal", "()", "()", "()", "AllLocal")
            safe += 1
    print(f"PASS: {safe} safe tables, {refuted} refuted, "
          f"{missed} violations invisible to all fixed replies; "
          f"{safe + refuted} synthesized proofs or refutations replayed")


if __name__ == "__main__":
    main()
