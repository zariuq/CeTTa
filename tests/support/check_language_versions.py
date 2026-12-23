#!/usr/bin/env python3
"""Check version selection without changing dialect or profile behavior."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def main():
    binary = Path(sys.argv[1]).resolve()
    checks = 0

    def run(arguments, expression=None):
        command = [str(binary), *arguments]
        if expression is not None:
            command += ["-e", expression]
        result = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=60)
        return result.returncode, result.stdout, result.stderr

    # Without --lang, cetta runs corrected stable PeTTa. An unversioned spelling
    # selects its language's default contract; compatibility is distinct, not
    # a change to ordinary HE's profile or import policy.
    pairs = [
        ([], ["--lang", "petta@stable-fixed"]),
        (["--lang", "he"], ["--lang", "he@0.2.10"]),
        (["--lang", "he"], ["--lang", "mettahe@0.2.10"]),
        (["--lang", "he", "--profile", "he"],
         ["--lang", "he@0.2.10", "--profile", "he"]),
        (["--lang", "he", "--profile", "he-compat"],
         ["--lang", "he@0.2.10", "--profile", "he-compat"]),
        (["--lang", "he", "--profile", "extended"],
         ["--lang", "he@0.2.10", "--profile", "extended"]),
        (["--lang", "he", "--profile", "he-dtt"],
         ["--lang", "he@0.2.10", "--profile", "he-dtt"]),
        (["--lang", "prime"], ["--lang", "prime@0.0.1"]),
        (["--lang", "prime"], ["--lang", "metta-prime@0.0.1"]),
        (["--lang", "petta"], ["--lang", "petta@stable-fixed"]),
        (["--lang", "petta@stable-fixed"], ["--lang", "petta@1.0.6"]),
        (["--lang", "petta", "--profile", "extended"],
         ["--lang", "petta@stable-fixed", "--profile", "extended"]),
        (["--lang", "petta", "--profile", "petta@1.1.c"], ["--lang", "petta@1.1.c"]),
    ]
    # Prime is opt-in (ENABLE_LANG_PRIME=1): a build without it refuses every spelling of it alike.
    prime_absent = b"Prime is not built into this binary" in run(["--lang", "prime"], "!(+ 1 2)")[2]
    for ordinary, versioned in pairs:
        for expression in ("!(+ 1 2)", "!(let $value (+ 1 2) (+ $value 4))"):
            expected = run(ordinary, expression)
            actual = run(versioned, expression)
            refused = prime_absent and ordinary[:2] == ["--lang", "prime"]
            assert (expected[0] == 2 if refused else expected[0] == 0) and actual == expected, \
                (ordinary, versioned, expected, actual)
            checks += 1

    # Comparing two unnamed profiles misses a shared failure to enable HE
    # conversion. Check both the implicit and explicit defaults against the
    # fixture's answers, including a type index fixed by a later argument.
    conversion = ROOT / "tests/he/type_conversion_v1.metta"
    expected = conversion.with_suffix(".expected").read_bytes()
    for language in ("he", "he@0.2.10", "mettahe@0.2.10"):
        for profile in ([], ["--profile", "he"]):
            args = ["--lang", language, *profile, str(conversion)]
            actual = run(args)
            assert actual[0] == 0 and actual[1] == expected, (args, actual)
            checks += 1

    for endpoint, profile, reason in (
        ("he@9", None, b"unknown source version"),
        ("prime@9", None, b"unknown source version"),
        ("petta@9", None, b"unknown source version"),
        ("petta@1.1.c", "extended", b"is not a profile"),
        ("petta@stable-fixed", "petta@1.1.c", b"is not a profile"),
        ("he@0.0.1", None, b"unknown source version"),
        ("petta", "contract", b"unknown source profile"),
        ("prime@0.0.1", "extended", b"unknown source profile 'extended' for language 'prime'"),
        ("he@", None, b"is not language@version"),
        ("@0.0.1", None, b"is not language@version"),
    ):
        arguments = ["--lang", endpoint]
        if profile:
            arguments += ["--profile", profile]
        actual = run(arguments, "!(+ 1 2)")
        assert actual[0] == 2 and reason in actual[2] and not actual[1], (arguments, actual)
        checks += 1

    expression = "!(+ 1 2)"
    ordinary = run(["--translate", "--lang", "he", "--lang", "petta"], expression)
    versioned = run(["--translate", "--lang", "he@0.2.10", "--lang", "petta@stable-fixed"], expression)
    # Translation is between two rhocalc or two tcalc endpoints. HE/PeTTa
    # endpoint selection must still reach that same boundary; versioning does
    # not add a translator.
    assert ordinary[0] == 2 and b"requires two rhocalc endpoints or two tcalc endpoints" in ordinary[2]
    assert versioned == ordinary, (ordinary, versioned)
    checks += 1
    refused = run(["--translate", "--lang", "he@0.2.10", "--lang", "petta@9"], expression)
    assert refused[0] == 2 and b"unknown target version" in refused[2], refused
    checks += 1

    version = run(["--version"])
    expected = ("cetta " + (ROOT / "VERSION").read_text().strip() + " (").encode()
    assert version[0] == 0 and version[1].startswith(expected), version
    assert run(["-v"]) == version
    checks += 2
    print(f"(LanguageVersionSummary {checks} 0)")


if __name__ == "__main__":
    main()
