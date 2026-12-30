#!/usr/bin/env python3
"""The ordinary syntax and the proof reader agree on lexical variable owners."""

from itertools import permutations
import subprocess
import sys


DECLARATIONS = b"""(space set)
(native-binder lam)
(mode owners (in $f))
(infer body --- (owners (u. (v. (Tuple u v)))))
"""


def check(binary, phrase, matches, *, malformed=False):
    for form, answer in [
        (b"(query owners %s)", b"(queried owners " + (b"answered)" if matches else b"refused)")),
        (
            b"(read-judgment (derivation (inference (sequent 0 (arguments %s) "
            b"(arguments) (context)) 0 (fresh 0 0) (parents) (reads) (members))))",
            b"(judgment-proof " + (b"checked " if matches else b"invalid)"),
        ),
    ]:
        program = DECLARATIONS + form % phrase + b"\n"
        p = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=program, capture_output=True)
        if malformed:
            if p.returncode != 2 or b"error:" not in p.stderr:
                raise AssertionError((phrase, p.returncode, p.stdout, p.stderr))
        elif p.returncode or answer not in p.stdout:
            raise AssertionError((phrase, answer, p.returncode, p.stdout, p.stderr))


def outcomes(binary, text, binder="lam"):
    program = f"(step one) (native-binder {binder}) " + text
    result = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=program,
                            text=True, capture_output=True, check=True)
    return [s for s in result.stdout.splitlines() if s.startswith("(outcome ")]


def collections(binary):
    base = """(result-sort "A" "T")
(result-sort "B" "T")
(result-sort "Abs" "T")
(congruence "Abs" 0 (Arrow "T" "T") (body "T"))
(context "Abs" 0 (body "T"))
"""
    changed = base + """(result-sort "C" "T")
(equation "AB" (at "T" ("A") = ("B")))
(rewrite "BC" (at "T" ("B") ~> ("C")))
("Abs" (x. ("A")))"""
    assert outcomes(binary, changed) == ['(outcome ("Abs" (x. ("C"))))']

    carrier = base + """(result-sort "Zero" "T")
(collection "Par" bag flatten (unit "Zero") (sort "T"))
(context "Par" each)
"""
    both = carrier + """(rewrite "Step" (at "T" ("A") ~> ("B")))
("Par" ("Abs" (x. ("A"))) ("Abs" (y. ("A"))))"""
    [result] = outcomes(binary, both)
    assert result in {f'(outcome ("Par" ("Abs" ({x}. ("B"))) ("Abs" ({y}. ("B")))))'
                      for x, y in (("x", "y"), ("y", "x"))}, result

    # All four identity abstractions share a single semantic value.
    # One is outside the bag, one survives the cut, one is substituted
    # and one comes from the body of the receiving function.
    cut = carrier + """(result-sort "Done" "T")
(congruence "Done" 0 "T")
(congruence "Done" 1 "T")
(result-sort "In" "T")
(congruence "In" 0 (Arrow "T" "T") (body "T"))
(result-sort "Out" "T")
(congruence "Out" 0 "T")
(rewrite "Comm" (at "T" ("Par" ("In" (a. (@apply $f a))) ("Out" $v)) ~> (@apply $f $v)))
("Abs" (z. z))
("Par" ("In" (u. ("Done" u ("Abs" (w. w))))) ("Out" ("Abs" (q. q))) ("Abs" (k. k)))
"""
    assert outcomes(binary, cut) == [
        '(outcome ("Abs" (z. z)) ("Par" ("Abs" (k. k)) ("Done" ("Abs" (q. q)) ("Abs" (w. w)))))'
    ]

    # Equal occurrences retain their own binder names, including
    # singleton views, selected subgroups and an explicit remainder.
    parallel = base + """(result-sort "Zero" "T")
(collection "Par" bag (rest (HashBag "T")) flatten (unit "Zero") (sort "T"))
(result-sort "Out" "T")
(congruence "Out" 0 "T")
(result-sort "Keep" "T")
(congruence "Keep" 0 "T")
"""
    split = parallel + """(congruence "Keep" 1 (HashBag "T"))
(rewrite "Cut" (at "T" ("Par" ("Out" $v) (@rest $r)) ~> ("Keep" $v $r)))
"""
    group = parallel + """(congruence "Keep" 1 "T")
(rewrite "Gather" (at "T" ("Par" $a ("Out" $b)) ~> ("Keep" $a $b)))
"""
    q, r, s = (f'("Abs" ({x}. {x}))' for x in "qrs")
    send = f'("Out" {r})'
    assert outcomes(binary, split + send) == [f'(outcome ("Keep" {r} ((HashBag "T"))))']
    for parts in permutations((q, send, s)):
        payload = '("Par" ' + " ".join(parts) + ')'
        rest = " ".join(x for x in parts if x != send)
        assert outcomes(binary, split + payload) == [f'(outcome ("Keep" {r} ((HashBag "T") {rest})))']
        assert outcomes(binary, group + payload) == [f'(outcome ("Keep" ("Par" {rest}) {r}))']

    # Conversion must pass the selected occurrence through every hop.
    laws = base + """(result-sort "C" "T")
(result-sort "D" "T")
(equation "AB" (at "T" ("A") = ("B")))
"""
    for suffix, start, end in (
        ("", '("Abs" (x. ("A"))) ("Abs" (y. ("B")))', "A"),
        ('(equation "BC" (at "T" ("B") = ("C"))) (rewrite "CD" (at "T" ("C") ~> ("D")))',
         '("Abs" (x. ("A"))) ("Abs" (y. ("A")))', "D"),
        ('(rewrite "CB" (at "T" ("C") ~> ("B")))', '("Abs" (x. ("C"))) ("Abs" (y. ("A")))', "A"),
    ):
        expected = f'("Abs" (x. ("{end}"))) ("Abs" (y. ("{end}")))'
        assert outcomes(binary, laws + suffix + start) == [f"(outcome {expected})"]

    # Reclose the cut under a binder. Opening and reclosing changes the
    # term handles of the carrier, but every identity still has its owner.
    prefix = cut.split('("Abs" (z. z))')[0]
    opened = """("Abs" (top. ("Par"
      ("In" (u. ("Done" top ("Done" u ("Abs" (w. w))))))
      ("Out" ("Abs" (q. q))) ("Abs" (k. k)))))"""
    closed = '("Abs" (top. ("Par" ("Abs" (k. k)) ("Done" top ("Done" ("Abs" (q. q)) ("Abs" (w. w)))))))'
    for binder, extra in (("lam", ' ("Abs" (z. z))'), ("fn", "")):
        expected = [f"(outcome {closed}{extra})"]
        assert outcomes(binary, prefix + extra + opened, binder) == expected
        assert outcomes(binary, prefix + closed + extra, binder) == expected


def displays(binary):
    custom = "(Wrap (fn ^0))"
    assert outcomes(binary, custom, "fn") == [f"(outcome {custom})"]
    # A term can be shared by two places with different binder labels.
    # Perform the edit before asking for the spelling of either place.
    for source, expected in (
        # A parameterless application reduces to its head, both at entry
        # and after a firing. Preserve both lexical owners in the result.
        ('(Wrap (a. (@apply (x. (Pair a x)))))', '(Wrap (a. (x. (Pair a x))))'),
        ('(Start) (transform fire (take (Start)) (make (Wrap (a. (@apply (x. (Pair a x)))))))',
         '(Wrap (a. (x. (Pair a x))))'),
        ('(Wrap (x. x))', '(Wrap (x. x))'),
        ('(Wrap (x. x) (y. y))', '(Wrap (x. x) (y. y))'),
        ('(Wrap (x. x)) (Wrap (y. y))', '(Wrap (x. x)) (Wrap (y. y))'),
        ('(Wrap (x. (x. (Pair ^1 ^0))))', '(Wrap (x. (x_1. (Pair x x_1))))'),
        ('(Wrap (x. (x. x)))', '(Wrap (x. (x. x)))'),
        ('(Wrap (x. x) (y. y)) (transform swap (take (Wrap $a $b)) (make (Done $b $a)))',
         '(Done (y. y) (x. x))'),
        ('(Wrap (x. x) (lam ^0)) (transform copy (take (Wrap $a $b)) (make (Copied $a $b)))',
         '(Copied (x. x) (lam ^0))'),
        ('(Wrap (α. α)) (transform pass (take (Wrap $p)) (make (Done $p)))', '(Done (α. α))'),
        ('(Wrap (x. x)) (Wrap (y. y)) (transform pass (take (Wrap $p)) (make (Done $p)))',
         '(Done (x. x)) (Done (y. y))'),
        ('(Wrap (Pair (x. x) (y. y))) (transform r (take (Wrap $p)) (make (Temp $p))) '
         '(transform s (take (Temp (Pair $a $b))) (make (Out $a $b)))', '(Out (x. x) (y. y))'),
        ('(Wrap (x. x)) (transform r (take (Wrap $p)) (make (Done (y. y)) (Done (z. z))))',
         '(Done (y. y)) (Done (z. z))'),
        ('(Wrap (x. x)) (transform r (take (Wrap (v. (@text $b)))) (make (Done (y. (@text $b)))))',
         '(Done (y. y))'),
        ('(Wrap x) (transform r (take (Wrap $a)) (make (Done (x. (Pair x $a)))))',
         '(Done (x_1. (Pair x_1 x)))'),
        ('(Wrap x) (transform r (take (Wrap $a)) (make (Done (@apply (s. (x. (Pair x s))) $a))))',
         '(Done (x_1. (Pair x_1 x)))'),
        ('(Wrap (@apply (a. (x. (Pair x a))) x)) (transform r (take (Wrap $p)) (make (Done $p)))',
         '(Done (x_1. (Pair x_1 x)))'),
    ):
        assert outcomes(binary, source) == [f"(outcome {expected})"], (source, outcomes(binary, source))
        assert outcomes(binary, expected) == [f"(outcome {expected})"], expected
    # A binder is printed with the first spelling that its body does not use.
    for count, free in ((3, "x_2"), (70, "x_1"), (70, "x_64"), (130, "y_1"), (3, "x_01"), (3, "x_1a"), (3, "x_"),
                        (3, f"x_{2**32 + 1}"), (3, f"x_{2**64 + 1}")):
        spellings = [x for x in ("x", *(f"x_{i}" for i in range(1, count + 1))) if x != free][:count]
        places = " ".join(f"^{i}" for i in reversed(range(count)))
        source, expected = f"(Tuple {free} {places})", f"(Tuple {free} {' '.join(spellings)})"
        for x in reversed(spellings):
            source, expected = f"(x. {source})", f"({x}. {expected})"
        for text in (source, expected):
            assert outcomes(binary, f"(Wrap {text})") == [f"(outcome (Wrap {expected}))"], (count, free)
    # Spelling cannot multiply the number of elements of a set.
    assert outcomes(binary, "(space set) (Wrap (x. x)) (Wrap (y. y))") in (
        ["(outcome (Wrap (x. x)))"], ["(outcome (Wrap (y. y)))"])


def main(binary):
    displays(binary)
    collections(binary)
    for x, y in [("α", "x₁"), ("x'", "v′"), ("_", "_ω"), ("x?", "x!"), ("aᵢ", "ℚ"), ("É", "𝔸")]:
        check(binary, f"({x}. ({y}. (Tuple {x} {y})))".encode(), True)
        check(binary, f"({x}. ({x}. (Tuple {x} {x})))".encode(), False)
    for name in (
        "α.",
        "1x",
        "'",
        "x+y",
        "λ",
        "Π",
        "Σ",
        "x→",
        "x×",
        "x÷",
        "₁",
        "x\u00a0",
        "x\u2003",
        "x\u200b",
        "x\u2060",
        "x\ufeff",
        "x\u0001",
    ):
        check(binary, f"({name}. (v. (Tuple ^1 ^0)))".encode(), False, malformed=True)
    for encoded in (b"\x80", b"\xc1\x81", b"\xe0\x80\xaf", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xce"):
        check(binary, b"(" + encoded + b". (v. (Tuple ^1 ^0)))", False, malformed=True)
    print("Lexical binders agree across queries and proof receipts.")


if __name__ == "__main__":
    main(sys.argv[1])
