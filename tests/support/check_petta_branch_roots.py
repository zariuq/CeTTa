"""Check which branch runs, its effects, and stopping points of metered searches."""

import os
from pathlib import Path
import re
import subprocess
import sys


def run(binary, program, reference, settings, fuel=None):
    env = dict(os.environ, CETTA_PETTA_MACHINE_STATS="1", **settings)
    env.pop("CETTA_PETTA_ROOT_EQUALITY_REFERENCE", None)
    if reference:
        env["CETTA_PETTA_ROOT_EQUALITY_REFERENCE"] = "1"
    cmd = [binary, "--lang", "petta"]
    if fuel is not None:
        cmd.extend(["--fuel", str(fuel)])
    result = subprocess.run([*cmd, program], text=True, capture_output=True,
                            env=env, timeout=30)
    steps = re.findall(r"^PETTA_MACHINE_STATS transitions=(\d+) ", result.stderr, re.M)
    errors = [line for line in result.stderr.splitlines()
              if not line.startswith("PETTA_MACHINE_STATS ")]
    return result.returncode, result.stdout, errors, list(map(int, steps))


def check(binary):
    program = Path(__file__).resolve().parents[1] / "petta/branch_value_roots.metta"
    expected = program.with_suffix(".expected").read_text()
    machine = {"CETTA_OPEN_EQUATIONS_REFERENCE": "1"}
    for mode in ({}, machine, dict(machine, CETTA_GC_BUDGET_MB="1")):
        for reference in (False, True):
            observed = run(binary, program, reference, mode)
            assert observed[:3] == (0, expected, []), (mode, reference, observed)

    # Count the actual goals on the same program, independent of instruction layout.
    direct = run(binary, program, False, machine)
    ordinary = run(binary, program, True, machine)
    assert direct[3] and sum(direct[3]) < sum(ordinary[3]), (direct, ordinary)

    # Each finite budget must expose the same prefix on either route.
    for fuel in (1, 7, 32, 127, 256, 1024):
        actual = run(binary, program, False, machine, fuel)
        baseline = run(binary, program, True, machine, fuel)
        assert actual == baseline, (fuel, actual, baseline)
        if fuel == 1:
            assert actual[0] and any("fuel-exhausted" in line for line in actual[2])
        if fuel == 1024:
            assert actual[:3] == (0, expected, [])
    print("PASS: PeTTa branch tests preserve scoped values, alternatives, effects and work limits")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
