#!/usr/bin/env python3
"""Schema extension in one live Relay Space. No input database outside the process."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests/tmetta"))
from check import bag


def workload(n):
    rows = [(i, i % 17, (i * 13 + 19) % 161) for i in range(n)]
    # The base relation remains untouched. A slot and two interpretation
    # layers arrive after the initial observer has started querying it.
    base = "".join(f"(Reading r{i} s{k} {x})\n" for i, k, x in rows)
    unit = "".join(f"(Units r{i} u{i % 3})\n" for i in range(n))
    sources = "".join(f"(Origin r{i} lab{i % 9})\n" for i in range(n))
    evidence = "".join(f"(Evidence r{i} {i % 7} {i % 11})\n" for i in range(n))
    legacy = """!(match &self (Reading $id s0 $x) (Value $id $x))
!(count (reify (match &self (Reading $id $station $x) $id)))
"""
    counts = [
        "!(count (reify (match &self (, (Reading $id s0 $v) (Units $id u0)) $id)))\n",
        "!(count (reify (match &self (, (Reading $id s0 $v) (Origin $id lab0)) $id)))\n",
        "!(count (reify (match &self (, (Reading $id s0 $v) (Evidence $id 0 $neg)) $id)))\n",
    ]
    text, want = base, []
    values = Counter(f"(Value r{i} {x})" for i, k, x in rows if k == 0)
    for stage, extra in enumerate(["", unit, sources, evidence]):
        text += extra + legacy + "".join(counts)
        want += [values, Counter([str(n)])]
        for j, period in enumerate([3, 9, 7]):
            live = sum(k == 0 and i % period == 0 for i, k, _ in rows) if stage > j else 0
            want.append(Counter([str(live)]))
    # Remove just one ground, then add a revised one and two citations.
    text += "!(remove-atom &self (Origin r0 lab0))\n" + legacy + counts[1]
    want += [Counter(["()"]), values, Counter([str(n)]),
             Counter([str(sum(i > 0 and k == 0 and i % 9 == 0 for i, k, _ in rows))])]
    text += """(Origin r0 lab2)
(Cites r0 report)
(Cites r0 report)
!(count (reify (match &self (, (Reading $id s0 $x) (Cites $id report)) $id)))
""" + legacy
    want += [Counter(["2"]), values, Counter([str(n)])]
    return text.encode(), want


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--records", type=int, default=100000)
    o = parser.parse_args()
    if o.records <= 0:
        parser.error("supply a positive number of records")
    code, want = workload(o.records)
    with tempfile.NamedTemporaryFile(suffix=".metta") as file:
        file.write(code)
        file.flush()
        tick = time.monotonic()
        result = subprocess.run([str(o.binary.resolve()), "--lang", "relay", file.name],
                                capture_output=True, timeout=180, text=True)
        seconds = time.monotonic() - tick
    if result.returncode:
        raise AssertionError((result.returncode, result.stderr[-250:]))
    lines = result.stdout.splitlines()
    if len(lines) != len(want):
        raise AssertionError(("observation count", len(lines), len(want)))
    for i, (line, reference) in enumerate(zip(lines, want)):
        found = bag(line)
        if found != reference:
            raise AssertionError((i, list((reference-found).items())[:3], list((found-reference).items())[:3]))
    print(f"PASS: {o.records} base rows; three schema extensions and withdrawal; "
          f"{len(lines)} observations; source={len(code)} bytes sha256={hashlib.sha256(code).hexdigest()} "
          f"engine_seconds={seconds:.3f}")


if __name__ == "__main__":
    main()
