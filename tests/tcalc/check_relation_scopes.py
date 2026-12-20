#!/usr/bin/env python3
"""Dependent provider keys, scope, proof search and replay in a fresh process."""

import argparse
from pathlib import Path
import subprocess
import tempfile


SIGNATURE = """(step one)
(native-binder lam)
(telescope "Nat" (result "Type"))
(telescope "Zero" (result "Nat"))
(telescope "Succ" (Pi "Nat" (n. (result "Nat"))))
(telescope "TagValue" (Pi "Nat" (n. (result "Type"))))
(telescope "Tag" (Pi "Nat" (n. (result ("TagValue" n)))))
"""
GOAL = '(prove "Nat" ("Zero") ~> ("Succ" ("Zero")))'
PI = '(Pi "Nat" (i. ("TagValue" i)))'
LIFT = '(z. ("Tag" z))'
DEPENDENT = '(Pi "Nat" (i. (Pi "Nat" (j. ("TagValue" i)))))'
UNDER_TWO = '(x. (y. ("Tag" x)))'
OTHER = '(x. (y. ("Tag" y)))'


def use(sorts, arguments):
    return (f'(rewrite "Use" (at "Nat" ("Zero") ~> ("Succ" ("Zero")) '
            f'(when (relation "q" (sorts {sorts}) {arguments}))))')


def table(sort, *rows):
    tuples = "".join(f" (tuple {value})" for value in rows)
    return f'(relation-table "q" (sorts {sort}){tuples})'


class Checks:
    def __init__(self, binary, root):
        self.binary = binary
        self.root = root
        self.count = 0

    def run(self, tag, body, verdict, witness=None, error=None):
        path = self.root / (tag + ".tcalc")
        goal = GOAL if witness is None else f"(check-proof {GOAL[:-1]} {witness}))"
        path.write_text(SIGNATURE + body + "\n" + goal + "\n")
        result = subprocess.run([self.binary, "--lang", "tcalc", path],
                                text=True, capture_output=True)
        detail = (tag, result.returncode, result.stdout, result.stderr)
        self.count += 1
        if error is not None:
            assert result.returncode > 0 and error in result.stderr, detail
            return
        assert result.returncode == 0, detail
        lines = result.stdout.splitlines()
        assert lines and lines[-1].startswith(f"(proof {verdict} "), detail
        if verdict == "proved":
            assert len(lines) == 2 and lines[0].startswith("(witness "), detail
            return lines[0]

    def prove(self, tag, body):
        witness = self.run(tag, body, "proved")
        self.run(tag + "-replay", body, "checked", witness)
        return witness

    def bad(self, tag, decl):
        self.run(tag, decl, None, error="tuple must be formed at its declared sorts")


def tables(c):
    cases = (
        ("simple", '("TagValue" ("Zero"))', '("Tag" ("Zero"))'),
        ("arrow", '(Arrow "Nat" ("TagValue" ("Zero")))', '(n. ("Tag" ("Zero")))'),
        ("vacuous", '(Pi "Nat" (i. ("TagValue" ("Zero"))))', '(n. ("Tag" ("Zero")))'),
        ("index", PI, LIFT),
        ("outer", DEPENDENT, UNDER_TWO),
        ("debruijn", '(Pi "Nat" (lam (Pi "Nat" (lam ("TagValue" ^1)))))',
         '(lam (lam ("Tag" ^1)))'),
        ("external", '("TagValue" ((Free "Nat") "a"))', '("Tag" ((Free "Nat") "a"))'),
    )
    for tag, sort, value in cases:
        query = use(sort, value)
        written = table(sort, value) + "\n" + query
        saved = c.prove(tag, written)
        assert '(fact "q" ' in saved, saved
        empty = table(sort) + "\n" + query
        c.run(tag + "-empty", empty, "refused")
        c.run(tag + "-removed", empty, "invalid-witness", saved)
        c.run(tag + "-missing", query, "unfinished")

    nested = use(DEPENDENT, UNDER_TWO)
    named = table(DEPENDENT, UNDER_TWO)
    renamed = table('(Pi "Nat" (a. (Pi "Nat" (b. ("TagValue" a)))))',
                    '(u. (v. ("Tag" u)))')
    saved = c.prove("same-key", "\n".join((named, renamed, nested)))
    assert '("Tag" ^1)' in saved
    c.run("inner-for-outer", named + "\n" + nested, "invalid-witness",
          saved.replace('("Tag" ^1)', '("Tag" ^0)'))
    c.bad("captured-row", table(DEPENDENT, OTHER))
    c.bad("constant-for-family", table(PI, '(n. ("Tag" ("Zero")))'))
    c.run("loose", table('("TagValue" ^0)'), None, error="outside its binder")
    c.run("one-short", table('(Pi "Nat" (lam ("TagValue" ^1)))'), None,
          error="outside its binder")

    # A declaration with the right name and another scope is irrelevant.
    inner = '(Pi "Nat" (i. (Pi "Nat" (j. ("TagValue" j)))))'
    sibling = table(inner, OTHER)
    c.run("another-scope", sibling + "\n" + nested, "unfinished")
    c.run("unrelated", "\n".join((sibling, named, nested)), "checked", saved)


def projections(c):
    renamed = '(Pi "Nat" (k. ("TagValue" k)))'
    sig = f'{PI} "Nat"'
    declaration = f'(relation-step "q" (sorts {sig}) (from {renamed} 0) (to "Nat" 1))'
    conversion = f'(rewrite "Pass" (at (sorts {sig}) {LIFT} ~> ("Zero")))'
    program = "\n".join((declaration, conversion, use(sig, f'{LIFT} ("Zero")')))
    witness = c.prove("project", program)
    assert "(step (sorts (Pi " in witness, witness
    c.run("changed-rule", program.replace('"Pass"', '"Other"'), "invalid-witness", witness)
    c.bad("wrong-direction", declaration.replace(f"(from {renamed} 0)", '(from "Nat" 0)'))
    c.bad("reused-position", declaration.replace('(to "Nat" 1)', '(to "Nat" 0)'))

    sig = f'{PI} {PI}'
    edge = f'(relation-step "q" (sorts {sig}) (from {renamed} 0) (to {PI} 1))'
    step = f'(rewrite "Pass" (at {renamed} {LIFT} ~> {LIFT}))'
    c.prove("function-result", "\n".join((edge, step, use(sig, f"{LIFT} {LIFT}"))))

    bag = f"(HashBag {PI})"
    sig = f"{bag} {renamed}"
    source = f"({bag} {LIFT} {LIFT})"
    members = f'(collection-members "q" (sorts {sig}))'
    program = members + "\n" + use(sig, f"{source} {LIFT}")
    saved = c.prove("two-functions", program)
    selected = 0 if "(member-proof 0)" in saved else 1
    member = f"(member-proof {selected})"
    assert member in saved, saved
    c.run("sibling", program, "checked", saved.replace(member, f"(member-proof {1 - selected})"))
    c.run("outside", program, "invalid-witness", saved.replace(member, "(member-proof 2)"))
    c.bad("member-sort", f'(collection-members "q" (sorts {bag} "Nat"))')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        checks = Checks(args.binary.resolve(strict=True), Path(work))
        tables(checks)
        projections(checks)
        print(f"PASS: {checks.count} dependent provider scope and proof checks")


if __name__ == "__main__":
    main()
