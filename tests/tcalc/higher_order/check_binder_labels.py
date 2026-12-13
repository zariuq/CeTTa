#!/usr/bin/env python3
"""The ordinary syntax and the proof reader agree on lexical variable owners."""

import subprocess
import sys


DECLARATIONS = b"""(store set)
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


def main(binary):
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
