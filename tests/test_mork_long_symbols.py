"""Verify ACT spellings in a fresh reader. Pass the CeTTa command and any wrapper arguments."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run(*expressions, limit=None):
    command = [*sys.argv[1:], "--lang", "he", "--profile", "extended"]
    if limit is not None:
        command.extend(["--value-bytes", str(limit)])
    for expression in expressions:
        command.extend(["-e", "!" + expression])
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=60, check=True)
    return result.stdout.splitlines()


def check(work):
    path = work / "names.act"
    plain = work / "short.act"
    copy = work / "saved.cact"
    quoted = json.dumps(str(path))
    name = "k" * 70
    symbol = "abcdefghijklmnopq"
    rows = (f"(prefix {name} {name}) {name} (r eightbye) (q {symbol}) "
            f"standalone (short {name}) (short {name})")
    # One spelling occurs twice in one row, in several rows and at the root.
    # The second copy of the short-headed row is the same key.
    assert run("(import! &self mork)", "(bind! &s (mork:new-space))",
               f"(mork:add-atoms &s ({rows}))", f"(mork:dump! &s {quoted})",
               "(import! &self act)", "(bind! &other (new-space))",
               f"(add-atom &other (q {symbol}))",
               f"(act:dump-mork! &other {json.dumps(str(plain))})") == ["[()]"] * 7 + ["[True]"]

    raw = path.read_bytes()
    assert raw.count(name.encode()) == 1
    at = raw.index(name.encode())
    number = raw[at - 17:at]
    assert len(number) == 17 and number[0] == 0xff
    expected = (f"[(q {symbol}), (r eightbye), (short {name}), "
                f"(prefix {name} {name}), standalone, {name}]")
    count = "(let (ActSnapshotInfo ACTree03 $n $bytes $digest $limit) (act:info &o) $n)"
    observed = run("(import! &self act)", f"(bind! &o (act:open {quoted}))",
                   count, "(get-atoms &o)", "(match &o (prefix $x $x) $x)",
                   f"(act:dump! &o {json.dumps(str(copy))})",
                   f"(import! &module {quoted})", "(get-atoms &module)")
    assert observed == ["[()]", "[()]", "[6]", expected, f"[{name}]",
                        "[True]", "[()]", expected], observed

    # Each mention of a symbol in a row consumes its full spelling.
    expanded = 1 + (1 + len("prefix")) + 2 * (1 + len(name))
    assert run("(import! &self act)", f"(bind! &o (act:open {quoted}))",
               count, limit=expanded) == ["[()]", "[()]", "[6]"]
    assert run("(import! &self act)", f"(act:open {quoted})",
               limit=expanded - 1) == ["[()]", "[(Error __cetta_lib_act_open limit)]"]

    # A typed copy preserves the occurrence identities of the raw compact
    # keys, including the scalar range after the dictionary.
    saved = copy.read_bytes()
    for key in (b"\xcastandalone", b"\xd1" + number,
                b"\x03\xc6prefix\xd1" + number + b"\xd1" + number):
        assert hashlib.sha256(key).hexdigest().encode() in saved

    short = plain.read_bytes()
    assert short.count(symbol.encode()) == 1
    assert run("(import! &self act)", f"(bind! &o (act:open {json.dumps(str(plain))}))",
               count, "(get-atoms &o)") == ["[()]", "[()]", "[1]", f"[(q {symbol})]"]
    # Eight binary bytes starting with FF are still a regular symbol.
    binary = work / "binary.act"
    assert raw.count(b"eightbye") == 1
    binary.write_bytes(raw.replace(b"eightbye", b"\xff" + bytes(7)))
    assert run("(import! &self act)", f"(bind! &o (act:open {json.dumps(str(binary))}))",
               count, "(match &o (r $n) found)") == ["[()]", "[()]", "[6]", "[found]"]

    # Seed the bridge with the correct spelling first. A missing dictionary
    # must still fail, and no prefix of a bad image may enter the target.
    for reason, data in (
        ("wrong-text", raw[:at] + b"x" + raw[at + 1:]),
        ("wrong-number", raw[:at - 1] + bytes([raw[at - 1] ^ 1]) + raw[at:]),
        ("missing", short.replace(symbol.encode(), number)),
        ("truncated", raw[:-1]),
    ):
        damaged = work / f"{reason}.act"
        damaged.write_bytes(data)
        bad = json.dumps(str(damaged))
        observed = run("(import! &self mork)", f"(bind! &warm (mork:open-act {quoted}))",
                       "(import! &self act)", "(bind! &target (new-space))",
                       "(add-atom &target seed)", f"(collapse (act:load! &target {bad}))",
                       "(get-atoms &target)", f"(collapse (act:open {bad}))",
                       f"(import! &module {bad})")
        assert observed[:-1] == ["[()]"] * 5 + [
            "[((Error __cetta_lib_act_load corrupt))]", "[seed]",
            "[((Error __cetta_lib_act_open corrupt))]"], (reason, observed)
        assert ("(ModuleCompiledLoadFailed " in observed[-1] and
                observed[-1].endswith(" corrupt))]")), (reason, observed)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Pass the CeTTa command and any wrapper arguments")
    with tempfile.TemporaryDirectory(prefix="mork-long-", dir="runtime") as directory:
        check(Path(directory).resolve())
    print("PASS: verified ACT spellings, original occurrence identities and atomic refusal")
