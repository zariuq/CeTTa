#!/usr/bin/env python3
"""str:python-casefold, str:python-upper and str:python-repr against CPython 3.12's
str.casefold, str.upper and repr, run with Python 3.12: every code point, lone surrogates
included, and generated texts in each dialect, compared byte for byte; then
malformed UTF-8 and a non-text are refused.

usage: check_python_case_v1.py <cetta-binary>
"""
import random
import subprocess
import sys
import tempfile
import unicodedata
from pathlib import Path

from engine_features import languages

VERSION = "15.0.0"
METHODS = {"str:python-casefold": str.casefold, "str:python-upper": str.upper, "str:python-repr": repr}
IMPORTS = "!(import! &self (library str))\n!(import! &self (library fs))\n"
TEXTS = ["", "ß", "ẞ", "ſlack", "ﬁle", "ﬃ", "ΣΑΣ", "ςΣσ", "İstanbul", "ıi", "ǅ", "Kelvin", "ΐ", "ẗ", "ŉ", "ᾳ",
         "OpenAI", "ascii-123_XYZ!", "\ud800ß\udfff", "it's", 'say "it\'s"\\ \x7f\x85\xa0\u2028\U000e0001']
POOL = [0x00DF, 0x017F, 0xFB01, 0xFB03, 0x03A3, 0x03C2, 0x03C3, 0x0130, 0x0131, 0x0049, 0x01C5, 0x212A, 0x1E9E, 0x0390,
        0x03B0, 0x1E97, 0x1F88, 0x1FB3, 0x00B5, 0x0345, 0x0307, 0x0149, 0x0041, 0x0061, 0x0020, 0x0031, 0x10400,
        0x10428, 0xD800, 0xDFFF, 0xE0001]


def quoted(path):
    return '"' + str(path).replace("\\", "\\\\").replace('"', '\\"') + '"'


def run(binary, dialect, program):
    if dialect == "prime":
        program = "(scope:profile lexical-fresh per-call reference)\n" + program
    return subprocess.run([str(binary), "--lang", dialect, "--quiet", "/dev/stdin"], input=program,
                          capture_output=True, encoding="utf-8", errors="replace", timeout=600)


def mapped_file(binary, dialect, native, source, target):
    """The native on a file's raw text, written back raw."""
    result = run(binary, dialect, IMPORTS + (
        "(= (mapped $text) (let $owner (fs:open-write %s (\"create\" \"truncate\") 384)"
        " (let $written (fs:write-all $owner (%s $text)) (let $closed (fs:close $owner) $written))))\n"
        "!(println! (RESULT (case (fs:read-text-result %s 0 \"raw\")"
        " (((ok $text) (mapped $text)) ((\"ok\" $text) (mapped $text)) ($other (read-failed $other))))))\n"
        % (quoted(target), native, quoted(source))))
    if result.returncode or "(RESULT (fs:written" not in result.stdout:
        raise SystemExit("%s %s: %s %s" % (dialect, native, result.stdout[-1500:], result.stderr[-1500:]))
    return Path(target).read_bytes().decode("utf-8", "surrogatepass")


def main():
    if len(sys.argv) != 2:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    if unicodedata.unidata_version != VERSION:
        print("python-case: SKIP, the oracle must be a Python 3.12 (Unicode %s); this one has Unicode %s"
              % (VERSION, unicodedata.unidata_version))
        return 0
    binary = Path(sys.argv[1]).resolve()
    generator = random.Random(20261204)
    texts = ["".join(chr(generator.choice(POOL)) for _ in range(generator.randrange(1, 13))) for _ in range(5000)]
    texts += ["".join(chr(generator.choice(POOL)) for _ in range(4000)) for _ in range(20)]
    texts += TEXTS + ["ΐ" * 200000]  # each code point becomes three
    every = "".join(chr(code) for code in range(0x110000))
    checks, failures = 0, []
    with tempfile.TemporaryDirectory() as directory:
        source, target = Path(directory, "source"), Path(directory, "target")
        for native, method in METHODS.items():
            for dialect, text in [("petta", every)] + [(d, "\n".join(texts)) for d in languages(binary)]:
                source.write_bytes(text.encode("utf-8", "surrogatepass"))
                got, want = mapped_file(binary, dialect, native, source, target), method(text)
                checks += 1
                if got != want:
                    at = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
                    failures.append("%s %s at %d: got %r, want %r" % (dialect, native, at, got[at:at + 4], want[at:at + 4]))
            result = run(binary, "petta", IMPORTS + '!(println! (A (%s (str:byte-slice "é" 0 1))))\n'
                         '!(println! (B (%s 42)))\n' % (native, native))
            checks += 2
            for word in ("(StrMalformedUtf8V1 0)", "expected text argument"):
                if word not in result.stdout + result.stderr:
                    failures.append("%s: no %s in %s" % (native, word, result.stdout[-300:]))
    for failure in failures:
        print("FAIL " + failure)
    print("python-case: %d checks, %d failures" % (checks, len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
