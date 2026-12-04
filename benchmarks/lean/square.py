"""Measure dense and sparse natural-number multiplication on the real Lean rules.

    python3 benchmarks/lean/square.py --cetta ./cetta --exporter lean4export

Use --baseline to compare another CeTTa build and --official for the Arena checker.
With an existing export of the template theorem, --template needs only Python and
the checkers. A false twin changes the product by one unit above the operand width.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
ANCHOR = 4294967311


def executable(command):
    path = shutil.which(command)
    if path is None:
        raise FileNotFoundError(command)
    return Path(path).absolute()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def export_template(directory, lean, exporter):
    source = directory / "Square.lean"
    source.write_text(f"theorem squareReceipt : Nat.mul {ANCHOR} {ANCHOR} = {ANCHOR ** 2} := rfl\n")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    subprocess.run([prefix / "bin/lean", "-o", "Square.olean", source.name], cwd=directory, check=True)
    paths = [str(directory)] + ([os.environ["LEAN_PATH"]] if os.environ.get("LEAN_PATH") else [])
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths), "LEAN_SYSROOT": str(prefix)}
    target = directory / "square.ndjson"
    with target.open("wb") as output:
        subprocess.run([exporter, "Square", "--", "squareReceipt"], cwd=directory,
                       env=env, stdout=output, check=True)
    return target


def literals(rows):
    matches = []
    for n in (ANCHOR, ANCHOR ** 2):
        hits = [i for i, row in enumerate(rows) if "natVal" in row and int(row["natVal"]) == n]
        if len(hits) != 1:
            raise ValueError(f"expected exactly one template literal {n}")
        matches.append(hits[0])
    return matches


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    template = parser.add_mutually_exclusive_group(required=True)
    template.add_argument("--template", type=Path)
    template.add_argument("--exporter", type=executable)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--cetta", type=executable, required=True)
    parser.add_argument("--baseline", type=executable)
    parser.add_argument("--official", type=executable)
    parser.add_argument("--bits", type=int, nargs="+", default=[32, 64, 128, 256])
    parser.add_argument("--density", choices=("both", "sparse", "dense"), default="both",
                        help="Select the operand family, e.g. --density sparse --bits 131072")
    parser.add_argument("--steps", type=int, default=5000000000)
    args = parser.parse_args()
    if min(args.bits) < 2 or args.steps < 1:
        parser.error("choose widths of at least two bits and a positive firing budget")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    engines = {"compiled": args.cetta}
    if args.baseline:
        engines["baseline"] = args.baseline
    catalogue = ROOT / "native/tcalc/reference/lean_rules/lean_kernel.tcalc"
    env = {**os.environ, "CETTA_LEAN_RULES": str(catalogue)}
    for key in ("CETTA_TCALC_POOL_STATS", "CETTA_TCALC_TRACE_FILE", "CETTA_TCALC_MATCHER",
                "CETTA_TCALC_MATCHER_STATS", "CETTA_TCALC_PLAN_FILE"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix="transform-square-") as td:
        tmp = Path(td)
        source = args.template or export_template(tmp, executable(args.lean), args.exporter)
        rows = [json.loads(line) for line in source.read_bytes().splitlines()]
        operand_row, product_row = literals(rows)
        checksums = {name: digest(program) for name, program in engines.items()}
        if args.official:
            checksums["official"] = digest(args.official)
        print(json.dumps({"catalogue": digest(catalogue), "template": digest(source), "checkers": checksums}))
        for bits in args.bits:
            sparse = (1 << (bits - 1)) + int(bits > 2)
            for kind, n in (("sparse", sparse), ("dense", (1 << bits) - 1)):
                if args.density not in ("both", kind):
                    continue
                rows[operand_row]["natVal"] = str(n)
                for correct in (True, False):
                    rows[product_row]["natVal"] = str(n * n + (0 if correct else 1 << bits))
                    data = "".join(json.dumps(r, separators=(",", ":")) + "\n" for r in rows).encode()
                    path = tmp / "input.ndjson"
                    path.write_bytes(data)
                    expected_rc = 0 if correct else 1
                    if args.official:
                        official = subprocess.run([args.official, path], capture_output=True)
                        verdict = official.stdout + official.stderr
                        explained = b"Accepted " in verdict if correct else b"squareReceipt" in verdict
                        if official.returncode != expected_rc or not explained:
                            raise ValueError(f"official checker disagrees on {kind} {bits}: {official.stderr[-300:]}")
                    results = {}
                    for name, program in engines.items():
                        cmd = [program, "--lang", "lean", "--explain", "--steps", str(args.steps), path]
                        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, env=env)
                        row = json.loads(proc.stdout)
                        engine = "tcalc-rules-compiled-c11" if name == "compiled" else "tcalc-rules-fast-c11"
                        if (proc.returncode != expected_rc or row["verdict"] != ("accepted" if correct else "rejected")
                                or row["checker_backend"] != engine
                                or row["input_sha256"] != hashlib.sha256(data).hexdigest()
                                or (correct and (row["root"] != "squareReceipt" or row["axioms"]))):
                            raise ValueError(f"{name} disagrees on {kind} {bits}: {row}")
                        elapsed = row.pop("elapsed_ms")
                        row.pop("checker_backend")
                        if results and row != results["compiled"]["receipt"]:
                            raise ValueError(f"checker receipts disagree on {kind} {bits}")
                        results[name] = {"elapsed_ms": elapsed, "receipt": row}
                    print(json.dumps({"bits": bits, "ones": n.bit_count(), "kind": kind,
                                      "correct": correct, "results": results}), flush=True)


if __name__ == "__main__":
    main()
