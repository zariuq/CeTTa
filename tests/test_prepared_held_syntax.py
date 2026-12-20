"""Check captured Atom arguments under the existing prepared worker routes."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run(binary, source, profile, flags):
    env = os.environ.copy()
    for key in ("CETTA_PREPARED_PURE_REFERENCE", "CETTA_OPEN_EQUATIONS_REFERENCE",
                "CETTA_PREPARED_PURE_CODE_REFERENCE", "CETTA_GC_BUDGET_MB"):
        env.pop(key, None)
    env.update(flags)
    command = [str(binary), "--lang", "petta"]
    if profile:
        command += ["--profile", profile]
    result = subprocess.run(command + [str(source)], env=env,
                            capture_output=True, text=True, timeout=30)
    assert result.returncode == 0 and not result.stderr, (source, profile, flags, result.stderr)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    checks = 0
    routes = [
        ("registers", {}),
        ("nodes", {"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}),
        ("canonical", {"CETTA_PREPARED_PURE_REFERENCE": "1",
                       "CETTA_OPEN_EQUATIONS_REFERENCE": "1"}),
        ("collecting", {"CETTA_GC": "1", "CETTA_GC_BUDGET_MB": "1"}),
    ]
    for name in ("prepared_held_syntax", "prepared_held_recursion"):
        source = Path("tests/petta") / (name + ".metta")
        expected = source.with_suffix(".expected").read_text().rstrip()
        for profile in (None, "extended"):
            for route, flags in routes:
                actual = run(binary, source, profile, flags)
                assert actual.rstrip() == expected, (name, profile, route, expected, actual)
                checks += 1
    # A reader of the space called in a loop answers each time.
    with tempfile.TemporaryDirectory(prefix="held-reader-", dir="runtime") as tmp:
        source = Path(tmp) / "reader.metta"
        source.write_text("""(held-reader-atom)
(= (held-reader $value) (match &self (held-reader-atom) $value))
(= (held-repeat $n $total)
   (if (== $n 0) $total
       (held-repeat (- $n 1) (+ $total (held-reader 1)))))
!(held-repeat 400 0)
""")
        assert run(binary, source, None, {}).strip() == "400"
        checks += 1
    print(f"PASS: held source preserves data, scope, effects and alternatives ({checks} cases)")


if __name__ == "__main__":
    main()
