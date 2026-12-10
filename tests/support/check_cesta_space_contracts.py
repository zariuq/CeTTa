#!/usr/bin/env python3
"""Check the real Space readers and verify their checked definitions in the audit."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile


EXPECTED = {
    "src/he_typing_authority.c": {
        "he_direct_authority_token",
        "cetta_he_outcome_is_budget_sensitive",
        "cetta_he_normalize_status_is_exhaustion",
        "cetta_he_typing_core_direct_authority_token_v1_is_current",
        "cetta_he_profiled_type_inference_direct_authority_token_v1_is_current",
    },
    "src/equation_presentation.c": {"presentation_init_cursor"},
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cesta", type=Path, required=True)
    parser.add_argument("--cc", required=True)
    parser.add_argument("flags", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    flags = args.flags[1:] if args.flags[:1] == ["--"] else args.flags
    cesta = args.cesta.resolve(strict=True)

    runtime = Path("runtime")
    runtime.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cesta-space.", dir=runtime) as temp:
        work = Path(temp)
        for unit, required in EXPECTED.items():
            stem = Path(unit).stem
            record = work / f"{stem}.contracts"
            obj = work / f"{stem}.o"
            dep = work / f"{stem}.d"
            subprocess.run(
                [cesta, "cc", "--cc", args.cc, "--contracts", record, *flags,
                 "-MMD", "-MF", dep, "-c", unit, "-o", obj],
                check=True,
            )
            if f"{unit}.ownership" not in dep.read_text():
                raise SystemExit(f"{unit}: compiler did not record its sidecar dependency")
            output = subprocess.check_output(
                [cesta, "audit", "--json", "--program", stem, record], text=True
            )
            ledger = json.loads(output)
            checked = {item["name"] for item in ledger.get("checked", [])}
            if not ledger["ok"] or not required <= checked:
                raise SystemExit(f"{unit}: missing checked definitions {sorted(required - checked)}")
            print(f"{unit}: checked={len(checked)}, unchecked={len(ledger.get('unchecked', []))}")


if __name__ == "__main__":
    main()
