#!/usr/bin/env python3
"""Exercise fresh names in nested admission on fresh 4.36 and 4.38 exports.

Pass CeTTa and one or both Lean bin directories. With --reader, also
exercise the 4.36 packet producer and leanEvidence. The bad copy count
separates the stock versions, independently of name availability.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
SOURCE = """prelude

inductive Empty (A : Type) : Type
inductive Tree : Type where
  | node (xs : Empty Tree)

def Extra : Type := Prop
"""


def run(command, *, cwd=ROOT, status=0, **kwargs):
    result = subprocess.run(command, cwd=cwd, capture_output=True, **kwargs)
    if result.returncode != status:
        raise AssertionError((command, status, result.returncode,
                              result.stdout[-300:], result.stderr[-300:]))
    return result.stderr if status else result.stdout


def exports(tools, work, env):
    (work / "Crowded.lean").write_text(SOURCE)
    run([tools / "lean", "-o", "Crowded.olean", "Crowded.lean"], cwd=work, env=env)
    raw = run([tools / "leanexport", "Crowded", "--", "Tree", "Tree.rec", "Extra"],
              cwd=work, env=env)
    rows = [json.loads(line) for line in raw.splitlines()]
    # Move the exported constant before Tree, varying only its fresh name.
    # No numeric id in Tree is changed by the move.
    tree, name, prop, definition = rows[-4:]
    base = name["in"]
    if not (tree["inductive"]["types"][0]["numNested"] == 1
            and name["str"] == {"pre": 0, "str": "Extra"}
            and definition["def"]["name"] == base and definition["def"]["all"] == [base]
            and prop == {"ie": definition["def"]["value"], "sort": 0}):
        raise AssertionError("unexpected nested export layout")
    start = rows[:-4] + [prop, {"in": base, "str": {"pre": 0, "str": "_nested"}}]
    for count in range(258):
        if count:
            row = deepcopy(definition)
            row["def"].update(name=base + count, all=[base + count])
            start.extend([{"in": base + count, "str": {"pre": base, "str": f"Empty_{count}"}}, row])
        if count in (0, 1, 255, 256, 257):
            yield count, False, start + [tree]
        if count == 256:
            bad = deepcopy(tree)
            bad["inductive"]["types"][0]["numNested"] += 1
            yield count, True, start + [bad]


def packets(binary, reader, path, count, bad):
    query = '!(import! &self "lib/lean_packets.metta") !(lean:propose 155000)'
    data = path.read_bytes()
    lines = run([binary, "--lang", "petta", "--no-results", "-e", query],
                input=data).splitlines()
    payloads = [line for line in lines if line.startswith(b"[[")]
    if len(payloads) != count or json.loads(lines[-1]) != ["end", count, len(data.splitlines())]:
        raise AssertionError((path, len(payloads), lines[-1:]))
    response = subprocess.run([reader, "--open", "--check", path], capture_output=True,
                              input=b"\n".join(payloads) + b"\n")
    text = (response.stdout + response.stderr).decode().strip()
    if bad:
        if response.returncode != 1 or not text.startswith("REJECT:") or "expected numNested=1" not in text:
            raise AssertionError((path, response.returncode, text))
    elif response.returncode or text != f"VERIFIED {count} declarations":
        raise AssertionError((path, response.returncode, text))


def check(binary, tools, reader, work):
    env = dict(os.environ, LEAN_SYSROOT=str(tools.parent),
               LEAN_PATH=os.pathsep.join([str(work), str(tools.parent / "lib/lean")]))
    for occupied, bad, rows in exports(tools, work, env):
        version = rows[0]["meta"]["lean"]["version"]
        if version not in ("4.36.0", "4.38.0-rc1"):
            raise ValueError(f"unqualified version {version}")
        count = occupied + 2
        path = work / (f"{occupied}-wrong.ndjson" if bad else f"{occupied}.ndjson")
        path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows))
        stock_reject = bad and version == "4.38.0-rc1"
        result = subprocess.run([tools / "leanchecker", "--from-export", path], cwd=work,
                                capture_output=True, env=env)
        stock = b"Invalid inductive type Tree" if stock_reject else b"accepts the solution"
        if result.returncode != int(stock_reject) or stock not in result.stdout + result.stderr:
            raise AssertionError((path, result.returncode, result.stdout, result.stderr))
        for engine in ("native", "metta", "derived"):
            reply = run([binary, "--lang", "lean", "--profile", "open", "--engine", engine, path],
                        status=int(bad)).decode().strip()
            expected = (r'\(lean:refused "line [0-9]+: inductive flags"\)' if bad
                        else rf'\(lean:accepted {count} [0-9]+ "{engine}"\)')
            if not re.fullmatch(expected, reply):
                raise AssertionError((path, engine, reply))
        if reader and version == "4.36.0":
            packets(binary, reader, path, count, bad)
        print(version, path.name, "ok")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("tools", nargs="+", type=Path)
    parser.add_argument("--reader", type=Path)
    args = parser.parse_args()
    for tools in args.tools:
        with tempfile.TemporaryDirectory() as work:
            check(args.cetta.resolve(), tools.resolve(), args.reader.resolve() if args.reader else None, Path(work))


if __name__ == "__main__":
    main()

