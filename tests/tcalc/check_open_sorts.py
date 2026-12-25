#!/usr/bin/env python3
"""Premises of a rule whose sort has a variable that the place does not decide.

At a place of the sort T several functions $f fit the sort (@apply $f ("T")),
the identity among them, and the calculus takes none of them for granted. A
claim that holds with the identity is therefore never refused, whatever kind of
premise the rule has. A claim that holds with no function is never proved, and
where the sort has nothing to do with its failure it is refused.

usage: check_open_sorts.py CETTA WORK"""

from pathlib import Path
import re
import subprocess
import sys

PAGE = """(budget 20000) (step one) (native-binder lam)
(object-signature (String "T") (String "U"))
(result-sort "T" "Sort") (result-sort "U" "Sort")
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort HashBag "Sort") (congruence HashBag 0 "Sort")
(telescope "id" (Pi "Sort" (A. (Pi A (x. (result A))))))
(telescope "mk" (Pi "U" (x. (result "T"))))
(rewrite "Return" (at $A ("id" $A $x) ~> $x))
(relation-table "allowed" (sorts "Sort") (tuple ("T")))
(relation-table "none" (sorts "Sort"))
(relation-table "listed" (sorts (HashBag "T")) (tuple ((HashBag "T") "b")))
"""
OPEN = '(@apply $f ("T"))'
HOLDS, FAILS, REFUSED = {"proved", "unfinished"}, {"refused", "unfinished"}, {"refused"}


def at(sort, left, right, *premises):
    when = f" (when {' '.join(premises)})" if premises else ""
    return f'(rewrite "R" (at {sort} {left} ~> {right}{when}))'


def rows():
    """A name, the rule, the claim and the verdicts that are right."""
    go = '(prove ("T") "go" ~> "a")'
    yield "no premise", at(OPEN, '"go"', '"a"'), go, HOLDS
    yield "a made term", at(OPEN, '"go"', f'("id" {OPEN} "a")'), '(prove ("T") "go" ~> ("id" ("T") "a"))', HOLDS
    yield "an equation", f'(equation "R" (at {OPEN} "go" = "a"))', '(prove ("T") "go" = "a")', HOLDS
    for name, premise, right in (
        ("a step", f'(step {OPEN} ("id" {OPEN} "b") "b")', HOLDS),
        ("another step", f'(step {OPEN} ("id" {OPEN} "b") "c")', FAILS),
        ("a path", f'(path {OPEN} ("id" {OPEN} ("id" {OPEN} "b")) "b")', HOLDS),
        ("below a binder", f'(scope (sorts {OPEN}) (x. (step {OPEN} ("id" {OPEN} x) x)))', HOLDS),
        ("some term", f'(inhabited {OPEN})', HOLDS),
        ("this term", f'(inhabited {OPEN} "b")', HOLDS),
        ("an absent name", f'(fresh {OPEN} ((Free "T") "n") "b")', HOLDS),
        ("a table of sorts", f'(relation "allowed" (sorts "Sort") {OPEN})', HOLDS),
        ("an empty table", f'(relation "none" (sorts "Sort") {OPEN})', REFUSED),
    ):
        yield name, at(OPEN, '"go"', '"a"', premise), go, right
    bag, members = f"(HashBag {OPEN})", '((HashBag ("T")) "b")'
    over = f'(prove (HashBag ("T")) {members} ~> ((HashBag ("T")) "a"))'
    yield "each member", at(bag, "$xs", f'({bag} "a")', f'(each {bag} $xs (x. (step {OPEN} ("id" {OPEN} x) x)))'), over, HOLDS
    yield "a table of bags", at(bag, "$xs", f'({bag} "a")', f'(relation "listed" (sorts {bag}) $xs)'), over, HOLDS
    below = at(f'(Arrow "U" {OPEN})', "(u. (@apply $g u))", '(u. "a")',
               f'(scope (sorts "U") (x. (fresh {OPEN} x (@apply $g x))))')
    for name, body, right in (("absent below a binder", '"b"', HOLDS), ("found below a binder", '("mk" u)', REFUSED)):
        yield name, below, f'(prove (Arrow ("U") ("T")) (u. {body}) ~> (u. "a"))', right


def main():
    binary, work = sys.argv[1], Path(sys.argv[2])
    work.mkdir(parents=True, exist_ok=True)
    wrong = asked = 0
    for name, rule, claim, right in rows():
        path = work / f"{name.replace(' ', '-')}.tcalc"
        path.write_text(f"{PAGE}{rule}\n{claim}\n")
        done = subprocess.run([binary, "--lang", "tcalc", path], capture_output=True, text=True, timeout=600)
        verdict = re.search(r"^\(proof (\S+) ", done.stdout, re.M)
        asked += 1
        if not verdict or verdict[1] not in right:
            wrong += 1
            print(f"WRONG {name}: {verdict[1] if verdict else done.stdout + done.stderr}, right is {' or '.join(sorted(right))}")
    assert not wrong, f"{wrong} of {asked} claims"
    print(f"{asked} claims at a sort that the place does not decide have a right verdict.")


if __name__ == "__main__":
    main()
