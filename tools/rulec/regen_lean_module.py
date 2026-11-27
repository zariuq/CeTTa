"""Compile the generated LeanKernel.module and check its reference projection."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    cetta, rulec, module, schema, target = (Path(arg).resolve() for arg in sys.argv[1:])
    reader = Path(__file__).with_name("dump_wire.metta").resolve()
    reference = module.with_name("lean_kernel.tcalc").read_bytes()
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".lean-module-", dir=target.parent) as directory:
        work = Path(directory)
        front = work / "compile.metta"
        location = "../../../Mettapedia/metta/gslt/module/TcalcCatalogue.module"
        front.write_text(
            f"!(import! &self {json.dumps(str(reader))})\n"
            f"!(wire:dump {json.dumps(str(module))} \"Kernel\" "
            f"{json.dumps(location)} {json.dumps(str(schema))})\n"
        )
        wire = work / "kernel.wire"
        with wire.open("wb") as out:
            subprocess.run([cetta, "--lang", "petta", front], check=True, stdout=out)
        projected = work / "kernel.tcalc"
        subprocess.run([rulec, wire, "--emit-tcalc-catalogue", projected], check=True)
        if projected.read_bytes() != reference.split(b"\n", 1)[1]:
            raise SystemExit("LeanKernel.module and lean_kernel.tcalc have different rule catalogues")

        compiled = work / "kernel.c"
        subprocess.run([rulec, wire, "--emit-tcalc-native", "cetta_lean_rules", compiled], check=True)
        with compiled.open("a", encoding="ascii") as out:
            digest = hashlib.sha256(reference).hexdigest()
            out.write(f'\nconst char cetta_lean_rules_sha256[] = "{digest}";\n')
        compiled.replace(target)


if __name__ == "__main__":
    main()
