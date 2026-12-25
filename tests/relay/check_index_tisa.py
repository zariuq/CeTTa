"""Run the bounds program emitted by Relay in both t-ISA engines."""
import random
from pathlib import Path
import subprocess
import sys


def check(binary, runner):
    example = Path(__file__).resolve().parents[2] / "examples/relay/checked_index.metta"
    demo = subprocess.check_output([binary, "--quiet", "--lang", "relay", example],
                                   text=True).splitlines()
    if demo[2:] != ["[(0 1 1 0)]", "[Outside]", "[Unavailable]", "[Unavailable]"]:
        raise AssertionError(demo)
    probes = """!(import-as! &self "examples/relay/index_lower.metta" index)
    !(index:lower (fn i (if (< i 2) 1 0)))
    !(index:lower (fn i (if (< i 0) 0 (if (< i -1) 1 0))))
    !(index:lower (fn i (if (< i 0) 0 (if (< i 9223372036854775808) 1 0))))
    !(index:lower (fn i (if (< i 0) 0 (if (< i i) 1 0))))
    """
    declined = subprocess.check_output([binary, "--quiet", "--lang", "relay", "-e", probes],
                                       text=True).splitlines()
    if declined != ["[Outside]"] * 4:
        raise AssertionError(declined)
    rng = random.Random(920)
    ntests = 0
    for n in (0, 1, 2, 7, 3**9, 2**31-1, 2**31, 2**32-1, 2**32, 2**48, 2**63-1):
        inputs = sorted({-(2**63), -1, 0, 1, n-1, n, min(n+1, 2**63-1), 2**63-1} |
                        {rng.randrange(-(2**63), 2**63) for _ in range(32)})
        expr = f"(fn i (if (< i 0) 0 (if (< i {n}) 1 0)))"
        program = f"""!(import-as! &self "examples/relay/index_lower.metta" index)
        !(bind! &guard {expr})
        !(index:lower &guard)
        !(bind! &p (method:prepare &guard))
        """ + "\n".join(f"!(App &p {x})" for x in inputs)
        lines = subprocess.check_output([binary, "--quiet", "--lang", "relay", "-e", program],
                                        text=True).splitlines()
        assembly = lines[0][1:-1]
        wanted = [str(int(0 <= x < n)) for x in inputs]
        actual = subprocess.check_output([runner, assembly, *map(str, inputs)], text=True).splitlines()
        if actual != wanted or lines[1:] != ["[" + x + "]" for x in wanted]:
            raise AssertionError((assembly, inputs, wanted, actual, lines))
        ntests += len(inputs)
    print(f"PASS: {ntests} signed index decisions in Relay, t-ISA and x86")


if __name__ == "__main__":
    check(*sys.argv[1:])
