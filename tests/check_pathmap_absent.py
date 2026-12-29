#!/usr/bin/env python3
"""Exercise the ordinary space vocabulary in a build without PathMap."""
import argparse
from pathlib import Path
import subprocess


def check(binary, language, source, expected):
    run = subprocess.run([binary, "--lang", language, "--profile", "extended", "-e", source],
                         text=True, capture_output=True, timeout=30)
    lines = [f"[{value}]" if language == "he" else value for value in expected]
    if run.returncode or run.stderr or run.stdout.splitlines() != lines:
        raise AssertionError((language, source, lines, run.returncode, run.stdout, run.stderr))


def run_controls(binary, language):
    bound = ["()"] if language == "he" else []
    added = "()" if language == "he" else "true"
    space = "!(bind! &h (new-space hash))"
    symbolic = ["(new-space pathmap)", "(space-set-backend! &h pathmap)",
                "(space-set-match-backend! &h pathmap)"]
    check(binary, language,
          " ".join([space, "!(add-atom &h (kept yes))", *["!" + form for form in symbolic],
                    "!(match &h (kept $x) $x)", "!(space-set-backend! &h native)",
                    "!(space-set-match-backend! &h native)", "!(+ 4 5)"]),
          [*bound, added, *symbolic, "yes", "()", "()", "9"])
    check(binary, language,
          "!(case (new-space pathmap) (((new-space pathmap) symbolic) ($other changed)))",
          ["symbolic"])
    if language == "petta":
        # The host must not add an extra occurrence beside a user clause.
        check(binary, language, "(= (new-space pathmap) mine) !(collapse (new-space pathmap)) "
              "!(collapse (let $name pathmap (new-space $name)))", ["(mine)", "(mine)"])
    # Malformed requests and incompatible space kinds still have a verdict.
    for setup, request, reason in [
        ("", "(new-space pathmap strict)", "UnknownSpaceProfile"),
        ("", "(new-space not-a-kind)", "UnknownSpaceKind"),
        ("", "(space-set-backend! wrong)", "IncorrectNumberOfArguments"),
        (space, "(space-set-backend! &h not-a-backend)", "UnknownSpaceEngine"),
        ("!(bind! &h (new-space queue))", "(space-set-match-backend! &h pathmap)", "UnsupportedSpaceKind"),
    ]:
        check(binary, language, f"{setup} !{request}",
              (bound if setup else []) + [f"(Error {request} {reason})"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    for language in ("he", "petta"):
        run_controls(binary, language)
    print("PASS symbolic PathMap calls, document continuation and invalid operands in HE and PeTTa")
