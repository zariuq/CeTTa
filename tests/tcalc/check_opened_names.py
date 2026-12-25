#!/usr/bin/env python3
"""A step of a derivation can speak of the names in sight and of no other ones.

In sight are the names of its statement and of its context and those that its
inference opens. A name is a number, and a derivation can leave numbers out. A
name between two names in sight is not in sight for that, however deep it lies
in a term.
"""

import argparse
import re

from check_derivation_contexts import run


# Nothing in the conclusion of Inner says what $x is. Under opens a name that $x can mention.
PAGE = """(native-binder lam)
(mode Raw (in 0))
(mode Inner (in 0 1))
(mode Outer (in 0))
(mode Done (in))
(infer Raw --- (Raw $x))
(infer Inner (Raw $x) --- (Inner $y $z))
(infer Under (fresh $w (Raw $x)) --- (Inner $y $z))
(infer Outer (fresh $z (Inner $y $z)) --- (Outer $y))
(infer Done (fresh $y (Outer $y)) --- (Done))
"""
OWN = 6
SHAPES = ["{}", '("f" {})', '("f" ("g" ("c") {}) ("c"))', "(x. {})", '(x. ("g" x (y. ("g" {} x))))',
          '("g" @OUTER ("g" {} @INNER))']


def step(mode, arguments, inference=None, first=0, opens=0, parents=""):
    return (f"(inference (sequent {mode} (arguments{arguments}) (arguments) (context)) "
            f"{mode if inference is None else inference} (fresh {first} {opens}) "
            f"(parents{parents}) (reads) (members))")


def verdict(binary, term, outer, inner, opens):
    """Whether the premise can speak of the term, with two names in sight and those that the inference opens."""
    asked = step(1, f" @{outer} @{inner}", 2 if opens else 1, OWN if opens else 0, opens, " 1")
    steps = [step(0, f" {term}"), asked, step(2, f" @{outer}", 3, inner, 1, " 2"), step(3, "", 4, outer, 1, " 3")]
    said = run(binary, f"{PAGE}(read-judgment (derivation {' '.join(steps)}))\n")
    found = re.match(r"\(judgment-proof (\w+)", said)
    assert found, said
    return found.group(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta")
    binary = parser.parse_args().cetta
    for outer, inner in ((1, 3), (0, 1), (0, 4)):
        for opens in (0, 1):
            seen = {outer, inner, OWN} if opens else {outer, inner}
            for shape in SHAPES:
                text = shape.replace("OUTER", str(outer)).replace("INNER", str(inner))
                assert verdict(binary, text.format('("c")'), outer, inner, opens) == "checked", text
                for name in range(OWN + 2):
                    expected = "checked" if name in seen else "invalid"
                    found = verdict(binary, text.format(f"@{name}"), outer, inner, opens)
                    assert found == expected, (text, name, sorted(seen))
    print(f"PASS: a premise speaks of the names in sight and of no other ones, in {len(SHAPES)} terms")


if __name__ == "__main__":
    main()
