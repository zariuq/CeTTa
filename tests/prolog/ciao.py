"""Compare a trusted ciao-lang/iso_tests checkout with native CeTTa.

Run each bounded ISO assertion in a fresh process. The separate supplement
uses the native SWI profile for the two extension counterparts and the
unbounded arithmetic assertions. A difference always returns nonzero.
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


def prepare(exe, work, source, unbounded=False):
    (work / "data.pl").write_text(source)
    helper = Path(__file__).with_suffix(".pl").resolve()
    cmd = [exe, "--lang", "prolog"]
    setup = ""
    if unbounded:
        cmd += ["--profile", "swi"]
        setup = "set_prolog_flag(double_quotes,codes),"
    subprocess.run([*cmd, "--query", setup + "prepare,halt.", helper], cwd=work,
                   stdin=subprocess.DEVNULL, check=True, timeout=30)
    with (work / "program.pl").open("a") as out:
        out.write(helper.read_text())
    return [line.split("\t") for line in (work / "cases").read_text().splitlines()]


def supplement(exe, checkout, work):
    original = (checkout / "src/iso_tests.pl").read_text()
    extra = ["catch_test4b", "abolish_test12b"]
    integer = [f"unbounded_test{i}" for i in range(1, 18)]
    # Keep both the original assertions and their actual clauses. Only
    # these sections need the extension flag or an unbounded reader.
    blocks = re.finditer(r"^:-\s*test\s+(\w+).*?(?=^:-\s*test\s+\w+|\Z)", original, re.M | re.S)
    chosen = [block[0] for block in blocks if block[1] in extra + integer]
    cases = prepare(exe, work, "\n".join(chosen), True)
    if [row[0] for row in cases] != extra + integer:
        raise ValueError("Check upstream extension and unbounded assertions")
    failures = 0
    for name, description, output, goal in cases:
        # SWI's default division can give an integer for an exact
        # quotient. The ISO arithmetic assertions specify float division.
        setup = ("current_prolog_flag(bounded,false),set_prolog_flag(iso,true),"
                 if name in integer else "")
        query = setup + goal.removesuffix(".") + ",halt."
        result = subprocess.run([exe, "--lang", "prolog", "--profile", "swi",
                                 "--query", query, "program.pl"], cwd=work,
                                input=b"", capture_output=True, timeout=10)
        if result.returncode or result.stderr or result.stdout != bytes(json.loads(output or "[]")):
            failures += 1
            print(name, description, result.returncode, result.stdout, result.stderr)
    print(f"swi matched {len(cases)-failures}/{len(cases)} supplementary assertions "
          f"({len(extra)} extension counterparts, {len(integer)} with unbounded ISO arithmetic)")
    return int(bool(failures))


def compare(exe, checkout, profile, work, tty):
    original = (checkout / "src/iso_tests.pl").read_text()
    cases = prepare(exe, work, adapt(original, tty))
    cmd = [exe, "--lang", "prolog"]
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
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--profile", choices=["iso", "iso-strict"], default="iso")
    group.add_argument("--supplement", action="store_true",
                       help="run only the 19 other cases in the native swi profile")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        if args.supplement:
            raise SystemExit(supplement(args.cetta.resolve(), args.checkout, Path(root)))
        master, slave = os.openpty()
        try:
            raise SystemExit(compare(args.cetta.resolve(), args.checkout, args.profile,
                                     Path(root), os.ttyname(slave)))
        finally:
            os.close(slave)
            os.close(master)
