"""Semantic controls: constraint violations both GCC and Clang reject, their valid
neighbours, one program under three data models, and conversion mutations.

Each case's verdict is first confirmed with both compilers, so a control
cannot drift from what C requires.
"""

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [("x86_64-sysv-lp64", "x86_64-linux-gnu"), ("i386-sysv-ilp32", "i386-linux-gnu"),
           ("x86_64-windows-llp64", "x86_64-pc-windows-msvc"),
           ("aarch64-aapcs64-lp64", "aarch64-none-elf")]

# Constraint violations, declaration and control constraints, and their valid neighbours.
CASES = json.loads((ROOT / "tests/semantics/cases.json").read_text())


def compiles(compiler, path, *flags):
    return subprocess.run([compiler, "-std=gnu11", "-fsyntax-only", *flags, str(path)], capture_output=True).returncode == 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=ROOT / "build/cesta")
    args = parser.parse_args()
    binary = str(args.binary)
    failures = []
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as work:
        work = Path(work)
        case = work / "case.c"
        for name, source, valid in CASES:
            case.write_text(source + "\n")
            if compiles("gcc", case) != valid or compiles("clang", case) != valid:
                failures.append(f"{name}: the compilers do not agree with the control")
                continue
            result = subprocess.run([binary, "types", "--std=gnu11", str(case)], capture_output=True)
            if (result.returncode == 0) != valid:
                failures.append(f"{name}: Cesta {'refused' if valid else 'accepted'} it: {result.stderr.decode()[:200]}")
            elif not valid and not result.stderr.decode().startswith(str(case) + ":"):
                failures.append(f"{name}: the refusal has no source location")
        # one program under each data model: probes pass on its own target only
        targets = ROOT / "tests/semantics/targets.c"
        for abi, _ in TARGETS:
            probe = work / (abi + ".c")
            probe.write_bytes(subprocess.run([binary, "probe", "--std=gnu11", "--dialect=clang", "--abi=" + abi, str(targets)],
                                             capture_output=True, check=True).stdout)
            for other, triple in TARGETS:
                if compiles("clang", probe, "--target=" + triple, "-w") != (other == abi):
                    failures.append(f"{abi} probes {'refused' if other == abi else 'accepted'} on {triple}")
        from semantic_oracles import layouts, probes
        # Enumerations must agree on signedness, storage and alignment at the
        # byte/short/int/long boundaries, including both attribute positions.
        enums = ROOT / "tests/semantics/packed_enums.c"
        for abi, triple in TARGETS:
            generated = subprocess.run([binary,"probe","--std=gnu11","--dialect=clang",
                                        "--abi="+abi,str(enums)],capture_output=True)
            enum_probe = work / (abi+"-enums.c")
            enum_probe.write_bytes(generated.stdout)
            if generated.returncode or not compiles("clang",enum_probe,"--target="+triple):
                failures.append(f"{abi}: attributed enumeration probes disagree with Clang: " +
                                generated.stderr.decode()[:200])
            if abi == "x86_64-sysv-lp64":
                generated = subprocess.run([binary,"probe","--std=gnu11","--dialect=gcc",
                                            str(enums)],capture_output=True)
                enum_probe.write_bytes(generated.stdout)
                if generated.returncode or not compiles("gcc",enum_probe):
                    failures.append("LP64: attributed enumeration probes disagree with GCC")
        for abi, triple in TARGETS:
            data = subprocess.run([binary, "types", "--dialect=clang", "--abi="+abi, str(targets)],
                                  capture_output=True, check=True).stdout
            compared = layouts(targets, {"corpus": "swi"}, data, "--target="+triple)
            if compared.get("disagree") or compared.get("unmatched") or not compared.get("agree"):
                failures.append(f"{abi}: record and bit-field layouts disagree with Clang: {dict(compared)}")
        # A cached/default ABI must not hide a type-affecting compiler option.
        case.write_text("struct S { char c; int n; };\n")
        for cc in ("gcc","clang"):
            accepted, _, _ = probes(binary,{"corpus":"swi","flags":["-fpack-struct=1"]},case,work,cc,cc)
            if accepted:
                failures.append(f"{cc}: packed compiler flags were ignored by the layout oracle")
        # Correct type annotations alone cannot detect an incorrect folded value.
        case.write_text("unsigned f(void){return (unsigned)-1 + 3u;}\n")
        value_probe = subprocess.run([binary,"probe",str(case)],capture_output=True,check=True).stdout
        probe = work / "constant-values.c"
        probe.write_bytes(value_probe)
        if not all(compiles(cc,probe) for cc in ("gcc","clang")):
            failures.append("correct integer constant value probes refused")
        changed = value_probe.replace(b"== 0x2ULL",b"== 0x3ULL")
        if changed == value_probe:
            failures.append("constant value mutation found no value check")
        probe.write_bytes(changed)
        if any(compiles(cc,probe) for cc in ("gcc","clang")):
            failures.append("incorrect integer constant value probe accepted")
        # value-losing mutations of emitted conversions change clang's IR
        sys.path.insert(0, str(ROOT / "tests"))
        from semantic_oracles import canonical_ir
        program = ROOT / "tests/semantics/conversions.c"

        def ir(source):
            path = work / "unit.i"
            path.write_bytes(source)
            return canonical_ir(subprocess.run(["clang", "-std=gnu11", "-w", "-O0", "-g0", "-S", "-emit-llvm", str(path), "-o", "-"],
                                               capture_output=True, check=True).stdout.decode())

        baseline = ir(program.read_bytes())
        if ir(subprocess.run([binary, "explicit", "--std=gnu11", "--dialect=clang", str(program)], capture_output=True,
                             check=True).stdout) != baseline:
            failures.append("explicit conversions changed the IR")
        mutations = 0
        while True:
            result = subprocess.run([binary, "explicit", "--std=gnu11", "--dialect=clang", f"--mutate={mutations+1}", str(program)],
                                    capture_output=True, check=True)
            if b"mutated" not in result.stderr:
                break
            mutations += 1
            if ir(result.stdout) == baseline:
                failures.append(f"mutation {mutations} left the IR unchanged")
        if mutations < 8:
            failures.append(f"only {mutations} mutations were exercised")
    for failure in failures:
        print("FAILED", failure)
    valid = sum(1 for _, _, v in CASES if v)
    print(f"semantic controls: {len(CASES) - valid} refusals and {valid} acceptances as both compilers decide; "
          f"{len(TARGETS)} data models each accepted only on its own target; {mutations} value-losing mutations detected")
    raise SystemExit(1 if failures else 0)


if __name__ == "__main__":
    main()
