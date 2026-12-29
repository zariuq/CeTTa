#!/usr/bin/env python3
"""Audit the checked Space readers and publication of retained term blocks."""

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
    "src/term_blocks.c": {"save_blocks", "publish_blocks"},
}


def refuse_invalid_publish(cesta, cc, flags, work):
    """The real builder is consumed both on failure and at publication."""
    unit = Path("src/term_blocks.c")
    source = unit.read_text()
    examples = [
        ("early", "    const CettaTermBlocks *held = retain_blocks(pool, blocks);\n"
                  "    drop_blocks(blocks);",
                  "    drop_blocks(blocks);\n"
                  "    const CettaTermBlocks *held = retain_blocks(pool, blocks);",
                  "moved value"),
        ("modify", "    return publish_blocks(pool, blocks);",
                   "    const CettaTermBlocks *held = publish_blocks(pool, blocks);\n"
                   "    build_blocks(blocks, c, input);\n"
                   "    return held;",
                   "moved value"),
        ("leak", "        drop_blocks(blocks);\n        return NULL;",
                 "        return NULL;", "without release or transfer"),
        ("escape", "    return publish_blocks(pool, blocks);",
                   "    return blocks;", "returned borrow escapes"),
    ]
    for name, old, new, diagnostic in examples:
        if source.count(old) != 1:
            raise SystemExit(f"cannot place the {name} mutation")
        mutant = work / f"{name}.c"
        mutant.write_text(source.replace(old, new))
        Path(f"{mutant}.ownership").write_text(Path(f"{unit}.ownership").read_text())
        result = subprocess.run(
            [cesta, "cc", "--cc", cc, *flags, "-Isrc", "-c", mutant, "-o", work / f"{name}.o"],
            capture_output=True, text=True,
        )
        if not result.returncode or diagnostic not in result.stderr:
            raise SystemExit(f"{mutant}: wanted {diagnostic}\n{result.stderr}")
    print("term blocks: refused early release, mutation after publication, lost builder and escape")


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
        refuse_invalid_publish(cesta, args.cc, flags, work)


if __name__ == "__main__":
    main()
