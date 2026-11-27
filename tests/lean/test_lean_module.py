"""Check the generated Lean work module through rulec and CeTTa's tcalc lane."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, text=True, timeout=60).stdout


def numeral(value):
    if value == 0:
        return "bn_z"
    return f"(bn_{value % 2} {numeral(value // 2)})"


def main():
    cetta, rulec, source = (Path(arg).resolve() for arg in sys.argv[1:])
    dump_wire = Path(__file__).resolve().parents[2] / "tools/rulec/dump_wire.metta"
    with tempfile.TemporaryDirectory(prefix="cetta-lean-module-") as temporary:
        work = Path(temporary)
        dump = work / "dump.metta"
        dump.write_text(
            f"!(import! &self {json.dumps(str(dump_wire))})\n"
            f"!(wire:dump {json.dumps(str(source / 'LeanKernel.module'))} \"ArithmeticStep\")\n"
        )
        wire = work / "LeanKernel.wire"
        wire.write_text(run(cetta, "--lang", "petta", dump))
        compiled = work / "LeanKernel.tcalc"
        run(rulec, wire, "--functional", "--emit-tcalc-step", "advance", compiled)
        lowered = compiled.read_text()

        original = (source / "lean_kernel.tcalc").read_text()
        source_rules = dict(re.findall(
            r"\(rule (\w+) \(locals \d+\) \(fresh 0\)\n  (\(take 0 .*\)\n  \(make 0 .*\))\)",
            original,
        ))
        emitted_rules = dict(re.findall(r"^\(rule (\w+) (.*)\)$", lowered, re.MULTILINE))
        assert len(emitted_rules) == 53
        for name, body in emitted_rules.items():
            expected = source_rules[name].replace("\n  ", " ").replace("(take 0 ", "(take ").replace("(make 0 ", "(make ")
            assert re.sub(r"\$v(\d+)", r"$\1", body) == expected, name

        request = work / "request.tcalc"
        for operation, value in (("bn_add", 18), ("bn_mul", 77)):
            row = f"({operation} {numeral(11)} {numeral(7)} done)"
            request.write_text(lowered + f"(observe run)\n(budget 10000)\n{row}\n{row}\n")
            result = run(cetta, "--lang", "tcalc", request)
            final = [line for line in result.splitlines() if line.startswith("(state ")][-1]
            output = f"(ret done {numeral(value)})"
            assert final == f"(state {output} {output})", final
            assert "(finished true)" in result, result
    print("PASS: 53 Lean work rules round-trip through the GSLT compiler and preserve duplicate occurrences")


if __name__ == "__main__":
    main()
