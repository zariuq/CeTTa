#!/usr/bin/env python3
"""transform without an import under --profile extended, in both lanes.

Usage: check_transform_profiles.py CETTA_BINARY

Under `--profile extended`, HE and PeTTa provide transform without an import:
a program that never imports lib_transform transforms a named space.  Under the
plain profiles, as in stable PeTTa and HE, transform is a symbol like any
other until the program imports its library.  A program that imports the
library under extended answers as it does under the plain profile: the second
import changes nothing.
"""
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

BODY = ("!(bind! &s (new-space))\n"
        "!(add-atom &s (job a))\n!(add-atom &s (job b))\n"
        "!(sort-atom (collapse (transform &s (take (job $j)) (done $j))))\n"
        "!(collapse (match &s (job $j) $j))\n")
# what each language prints: for the space and the two atoms, and the answers
EXTENDED = {"he": "[()]\n[()]\n[()]\n[((done a) (done b))]\n[()]\n",
            "petta": "true\ntrue\n((done a) (done b))\n()\n"}
IMPORT = "!(import! &self (library lib_transform))\n"
IMPORTED = {"he": "[()]\n", "petta": "true\n"}


def run(binary, lang, profile, path):
    command = [binary, "--lang", lang] + (["--profile", profile] if profile else []) + [path]
    p = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=120)
    return p.returncode, p.stdout, p.stderr


def main():
    binary = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix="cetta-transform-profiles-", dir=os.path.join(ROOT, "runtime")) as work:
        for lang in ("he", "petta"):
            plain = os.path.join(work, f"plain_{lang}.metta")
            with open(plain, "w") as f:
                f.write(BODY)
            code, out, _ = run(binary, lang, "extended", plain)
            if code != 0 or out != EXTENDED[lang]:
                print(f"FAIL: {lang} --profile extended: transform without an import "
                      f"answered {out!r}, exit {code}")
                return 1
            code, out, _ = run(binary, lang, None, plain)
            if code != 0 or "(transform " not in out:
                print(f"FAIL: {lang}: without --profile extended and without an import, "
                      f"transform was not a plain symbol: {out!r}, exit {code}")
                return 1
            imported = os.path.join(work, f"imported_{lang}.metta")
            with open(imported, "w") as f:
                f.write(IMPORT + BODY)
            for profile in ("extended", None):
                code, out, _ = run(binary, lang, profile, imported)
                if code != 0 or out != IMPORTED[lang] + EXTENDED[lang]:
                    print(f"FAIL: {lang}, profile {profile}: with lib_transform imported, "
                          f"answered {out!r}, exit {code}")
                    return 1
    print("PASS: --profile extended provides transform without an import in HE and PeTTa; "
          "the plain profiles keep it a symbol until the library is imported; "
          "an import under extended changes nothing")
    return 0


if __name__ == "__main__":
    sys.exit(main())
