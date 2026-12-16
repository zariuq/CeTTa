"""Compare a trusted ciao-lang/iso_tests checkout with native CeTTa.

Run every bounded ISO assertion in a fresh process. Return nonzero for
any difference, including the choices described in docs/prolog.txt.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def adapt(source, tty):
    # The unbounded tests at the end contain out-of-range literals.
    source = source[source.index("%! # Auxiliary predicates"):]
    end = source.index(":- test unbounded_test1(")
    labels = re.findall(r"^:-\s*test\s+(\w+)", source[end:], re.M)
    if labels != [f"unbounded_test{i}" for i in range(1, 18)]:
        raise ValueError("Check upstream unbounded integer section")
    source = re.sub(r"^:- meta_predicate.*$", "", source[:end], flags=re.M)
    source = source.replace("/tmp/", "").replace("/dev/tty", tty)
    # Ciao's quoting of backslashes and the apostrophe character code.
    for token in (r"'\=='", r"'=\='", r"'\/'"):
        source = source.replace(token, token.replace("\\", "\\\\"))
    return source.replace("0'',", "0''',")


def compare(exe, checkout, profile, work, tty):
    original = (checkout / "src/iso_tests.pl").read_text()
    (work / "data.pl").write_text(adapt(original, tty))
    helper = Path(__file__).with_suffix(".pl").resolve()
    cmd = [exe, "--lang", "prolog"]
    subprocess.run([*cmd, "--query", "prepare,halt.", helper], cwd=work,
                   stdin=subprocess.DEVNULL, check=True, timeout=30)
    with (work / "program.pl").open("a") as out:
        out.write(helper.read_text())
    cases = [line.split("\t") for line in (work / "cases").read_text().splitlines()]
    names = re.findall(r"^:-\s*test\s+(\w+)", original, re.M)
    if [row[0] for row in cases] != names[:-17] or len(names) != 1093:
        raise ValueError("Check upstream assertion inventory")

    checked = different = 0
    for name, description, output, goal in cases:
        if description.startswith("[Ciao]"):
            continue
        checked += 1
        # The upstream terminal test can succeed vacuously without a tty.
        prefix = "tty_available," if name == "open_test17" else ""
        # A returning halt/0 or halt/1 must also count as a mismatch.
        finish = "halt(4)" if name in {"halt_test1", "halt_test2"} else "halt"
        query = prefix + goal.removesuffix(".") + f",{finish}."
        result = subprocess.run([*cmd, "--profile", profile, "--query", query, "program.pl"],
                                cwd=work, input=b"", capture_output=True, timeout=10)
        status = 1 if name == "halt_test2" else 0
        if (result.returncode != status or result.stderr or
                (output and result.stdout != bytes(json.loads(output)))):
            different += 1
            print(name, description, result.returncode, result.stdout, result.stderr)
    print(f"{profile} matched {checked-different}/{checked}, {different} differences, "
          f"{len(cases)-checked} Ciao-specific and 17 unbounded cases excluded")
    return int(bool(different))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("--profile", choices=["iso", "iso-strict"], default="iso")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        master, slave = os.openpty()
        try:
            raise SystemExit(compare(args.cetta.resolve(), args.checkout, args.profile,
                                     Path(root), os.ttyname(slave)))
        finally:
            os.close(slave)
            os.close(master)
