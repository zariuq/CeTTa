#!/usr/bin/env python3
"""A language console prints the results of each submission, reports one it
rejects, and goes on to the next.  The submissions belong to the program that
opened it: they use its definitions and what they import, and it uses theirs."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from engine_features import languages

SUBMISSIONS = '!(+ 1 "a")\n)\n!(superpose (a b))\n(= (f $x) (g $x))\n!(f 1)\n!(+ 1 2)\n' \
    '!(import! &self io)\n!(io:status 7)\n!(ours 1)\n(= (theirs $x) (seen $x))\n'
EXPECTED = {
    "he": ['(SourceSubmissionRejectedV1 (Error (+ 1 "a") (BadArgType 2 Number String)))',
           '(SourceInputInvalidV1 ")\\n" 0)', "a", "b", "(g 1)", "3", "(io:unknown 7)", "(program 1)", "(seen 2)"],
}
EXPECTED["prime"] = EXPECTED["he"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path)
    binary = str(parser.parse_args().cetta.resolve())
    tested = languages(binary)
    with tempfile.TemporaryDirectory() as directory:
        script = Path(directory) / "console.metta"
        for language in tested:
            module = "(library lang)" if language == "petta" else "lang"
            script.write_text(f"!(import! &self {module})\n(= (ours $x) (program $x))\n"
                              "!(lang:repl)\n!(println! (theirs 2))\n")
            result = subprocess.run([binary, "--lang", language, str(script)], input=SUBMISSIONS,
                                    capture_output=True, text=True, timeout=60)
            lines = [line for line in result.stdout.splitlines() if line not in ("[()]", "()", "true")]
            if language == "petta":
                # PeTTa prints the line break of the second submission as one.
                assert lines[0].startswith("(SourceSubmissionRejectedV1 (Error "), lines
                assert lines[3:] == EXPECTED["he"][2:], (lines, result.stderr)
            else:
                assert lines == EXPECTED[language], (language, lines, result.stderr)
    print("lang-repl: " + ", ".join(tested))


if __name__ == "__main__":
    main()
