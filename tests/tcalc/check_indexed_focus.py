#!/usr/bin/env python3
"""Check positions, index transport and replies in typed Transform programs."""
import argparse
from itertools import product
from pathlib import Path
import subprocess

from check_transform_steps import alpha
from transform_program import compile_module, trees

HERE = Path(__file__).parent.resolve()
NAT, ZERO = '("Nat")', '("Zero")'
ONE = f'("Succ" {ZERO})'


def canonical(term):
    # IndexedFormation declares exactly ZeroAlias = Zero.
    if isinstance(term, str):
        return term
    if term == ['"ZeroAlias"']:
        return ['"Zero"']
    return [canonical(child) for child in term]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "runner", "work"):
        parser.add_argument(arg, type=Path)
    options = parser.parse_args()
    binary, runner, work = options.cetta.resolve(), options.runner.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    def build(filename, theory):
        return compile_module(binary, work, HERE / f"{filename}.module", theory)

    def check(code, sort, value, *want, alias=False, observe="(@apply r unit)"):
        request = f"(focus {sort} (e. {value}) (r. (@ (answer {observe}))))"
        p = subprocess.run([runner, "/dev/stdin"], text=True, input=code + "\n" + request,
                           capture_output=True, timeout=10)
        assert p.returncode == 0 and not p.stderr, (request, p.stderr, p.stdout[-500:])
        *rows, end = trees(p.stdout)
        assert end[0] == "explored" and ["finished", "true"] in end, (request, end)
        replies = [a[1] for kind, *items in rows if kind == "outcome" for a in items if a[0] == "answer"]
        if alias:
            assert {alpha(canonical(r)) for r in replies} == {alpha(trees(w)[0]) for w in want}, (request, replies)
        else:
            assert ["cycle", "false"] in end, (request, end)
            assert sorted(map(alpha, replies)) == sorted(alpha(trees(w)[0]) for w in want), (request, replies)

    selection = build("reply_matching", "Selection")
    for sort, op in (('"Sequence"', '"Tape"'), ('(Vec "Term")', '(Vec "Term")')):
        check(selection, sort, f'({op} ("Test" ("B")) ("A"))', f'({op} ("Ok") ("A"))')
        check(selection, sort, f'({op} ("A") ("Test" ("B")))')
        check(selection, sort, f'({op})')
    check(selection, '(sorts "Sequence" (Vec "Term"))', '("Tape" ("Test" ("B")))')
    check(selection, '"Term"', '("Choose")', '("A")', '("B")')
    check(selection, '"Term"', '("Eligible")', '("B")')
    granted = selection + '\n(row "allowed" (sorts "Term") (e. (tuple ("B"))))'
    a, b = '((Free "Term") "a")', '((Free "Term") "b")'
    check(granted, '"Term"', f'("Permit" {a} {b})', '("Result" ("B"))')
    check(granted, '"Term"', f'("Permit" {a} {a})')
    check(selection, '"Term"', f'("Permit" {a} {b})')

    replies = build("nested_replies", "NestedReplies")
    check(replies, '"T"', '("Read")', '("A")', '("B")')
    pairs = [f'("Pair" ("{x}") ("{y}"))' for x, y in product("AB", repeat=2)]
    check(replies, '"T"', '("ReadPair")', *pairs)
    check(replies, '"T"', '("Shared")', pairs[0], pairs[3])
    check(replies, '"T"', '("Copy")', '("Saved" (x. x))', '("Saved" (y. ("B")))')

    lists = build("indexed_traversal", "Lists")
    ls = f'("List" {NAT})'
    nil = f'("lnil" {NAT})'
    mapped = f'("MapList" {NAT} {NAT} (x. x) {nil})'
    check(lists, ls, mapped, nil)
    check(lists, f'("List" {ls})', mapped)
    check(lists, ls, f'("lcons" {NAT} {ZERO} {mapped})', f'("lcons" {NAT} {ZERO} {nil})')

    vectors = build("indexed_traversal", "Vectors")
    vs0, vs1 = (f'("Vector" {n} {NAT})' for n in (ZERO, ONE))
    empty = f'("vnil" {NAT})'
    full = f'("vcons" {ZERO} {NAT} {ZERO} {empty})'
    mapped = f'("MapVector" {ZERO} {NAT} {NAT} (y. ("Succ" y)) {empty})'
    check(vectors, vs0, mapped, empty)
    check(vectors, vs1, mapped)
    check(vectors, vs1, f'("MapVector" {ONE} {NAT} {NAT} (x. ("Succ" x)) {full})',
          f'("vcons" {ZERO} {NAT} {ONE} {mapped})')
    check(vectors, vs1, f'("vcons" {ZERO} {NAT} {ZERO} {mapped})', full)
    check(vectors, vs0, f'("vcons" {ZERO} {NAT} {ZERO} {mapped})')

    families = build("indexed_formation", "Families")
    vs0, vs1 = (f'("Vector" {NAT} {n})' for n in (ZERO, ONE))
    empty = f'("Nil" {NAT})'
    full = f'("Cons" {NAT} {ZERO} {ZERO} {empty})'
    check(families, f"(sorts {vs0} {vs1})", empty, full, alias=True)
    check(families, vs1, full, f'("Cons" {NAT} {ZERO} {ONE} {empty})', alias=True)
    check(families, vs0, full, alias=True)

    # Changing a dependent index gives a representative at the original
    # tag. The reverse exchange must work *at that very tag*. Inspect
    # concrete spellings so canonicalization cannot conceal a lost edge.
    def exchanges(tag, subject, *expected, code=families, op="exchange"):
        query = f"({op} (e. {tag}) (e. {subject}) (r. (@ (answer (@apply r unit)))))"
        p = subprocess.run([runner, "/dev/stdin"], text=True, input=code + "\n" + query,
                           capture_output=True, timeout=10)
        assert not p.returncode and not p.stderr, (query, p.stderr)
        *rows, end = trees(p.stdout)
        assert end[0] == "explored" and ["finished", "true"] in end, (query, end)
        got = [alpha(a[1]) for kind, *items in rows if kind == "outcome" for a in items if a[0] == "answer"]
        assert sorted(got) == sorted(alpha(trees(v)[0]) for v in expected), (query, got)

    alt = '("ZeroAlias")'
    cons = lambda n, x: f'("Cons" {NAT} {n} {x} {empty})'
    exchanges(vs1, full, cons(alt, ZERO), cons(ZERO, alt))
    exchanges(vs1, cons(alt, ZERO), full, cons(alt, alt))
    exchanges(vs0, cons(alt, ZERO))
    exchanges(f'(Arrow "Nat" {vs1})', f'(x. {cons(alt, "x")})', f'(y. {cons(ZERO, "y")})')

    comparison = build("index_transport", "Comparison")
    exchanges(vs1, cons(alt, ZERO), full, code=comparison, op="contract")
    exchanges(vs0, cons(alt, ZERO), code=comparison, op="contract")
    exchanges(vs1, full, code=comparison, op="contract")

    ops = build("indexed_formation", "Operations")
    tag = f'("TaggedValue" {ZERO})'
    check(ops, tag, f'("Pick" {ZERO} (i. ("Tag" i)))', f'("Tag" {ZERO})', alias=True)
    check(ops, tag, f'("PickNested" {ZERO} (i. (v. v)) ("Tag" {ZERO}))', f'("Tag" {ZERO})', alias=True)

    dependent = build("dependent_steps", "Dependent")
    check(dependent, '"Nat"', '("Close" (i. ("Make" i)))', '("Close" (v. ("Made" v)))')
    check(dependent, '"Nat"', '("Close" (i. ("Made" i)))')
    check(dependent, '"Nat"', f'("Close" (i. ("Make" {ZERO})))')

    branches = build("indexed_formation", "Branches")
    for name in ("Seed", "Probe"):
        check(branches, '(sorts "Request" ("TaggedValue" $n))', f'("{name}")',
              f'(at {ZERO} ("Tag" {ZERO}))', f'(at {ONE} ("Tag" {ONE}))',
              observe="(at $n (@apply r unit))", alias=True)
    lookup = f'("Lookup" {ZERO})'
    check(branches, f'(sorts "Request" {tag})', lookup, f'("Tag" {ZERO})', alias=True)
    check(branches, f'(sorts "Request" ("TaggedValue" {ONE}))', lookup, alias=True)
    check(branches, '(sorts "Request" ("TaggedValue" $n))', lookup,
          f'(at {ZERO} ("Tag" {ZERO}))', observe="(at $n (@apply r unit))", alias=True)
    print("Both vector representations, indexed fields, dependent methods and dynamic endpoint sorts agreed")


if __name__ == "__main__":
    main()
