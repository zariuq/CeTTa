"""Measure the compiled Transform checker on binder DAGs, spines and warm declaration loads.

Run make bench-lean-repros for the short controls. Supply --baseline and --pairs 5
for alternating comparisons. --arena and --slice add pinned release inputs.
Build the comparison executable with
    make BUILD=core LEAN_COMPILED=0 BIN=runtime/lean/baseline-checker runtime/lean/baseline-checker
and pass --baseline runtime/lean/baseline-checker in LEAN_BENCH_ARGS.
The warm-session diagnostic interrupts the last extension one firing before
publication and retries at the exact budget. Timed pairs exercise the common
successful load sequence. Instruction counts use a separate execution.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

from binder_dag import generate
from repeated import check_recovery, repeated

ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = ROOT / "vendor/tcalc-reference/lean_rules/lean_kernel.tcalc"
PINS = json.loads(Path(__file__).with_name("workloads.json").read_text())


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(binary, path, profile, repetitions, tmp, official=False, count_instructions=False):
    env = {**os.environ, "LC_ALL": "C"}
    for key in ("CETTA_TCALC_POOL_STATS", "CETTA_TCALC_TRACE_FILE", "CETTA_TCALC_MATCHER",
                "CETTA_TCALC_MATCHER_STATS", "CETTA_TCALC_PLAN_FILE"):
        env.pop(key, None)
    env["CETTA_LEAN_RULES"] = str(CATALOGUE)
    if profile:
        env["CETTA_TCALC_POOL_STATS"] = "1"
        env["CETTA_TCALC_MATCHER_STATS"] = "1"
    if official:
        command = [binary, path]
    elif path.suffix == ".metta":
        command = [binary, "--lang", "petta", path]
    else:
        command = [binary, "--lang", "lean", "--profile", "open", "--steps", "5000000000", "--explain", path]
    # The low-memory launcher isolates the checker's peak RSS from Python's
    # pre-exec high-water mark. Instruction sampling runs separately.
    command = ["/usr/bin/time", "-f", "%M %U %S %F", "-o", tmp / "usage", "--", *command]
    if count_instructions:
        command = ["perf", "stat", "-x,", "--no-big-num", "-e", "instructions:u",
                   "-o", tmp/"counter", "--", *command]
    started = time.perf_counter()
    child = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True)
    wall = time.perf_counter() - started
    stdout, stderr = child.stdout, child.stderr
    if child.returncode:
        raise RuntimeError(f"{binary} exited {child.returncode}: {stdout[-500:]} {stderr[-500:]}")
    rss, user, system, faults = (tmp / "usage").read_text().split()
    metrics = {"wall_seconds": wall, "peak_kib": int(rss), "user_seconds": float(user),
               "system_seconds": float(system), "major_faults": int(faults)}
    if count_instructions:
        metrics["instructions"] = int(next(line.split(",")[0] for line in (tmp/"counter").read_text().splitlines()
                                           if "instructions:u" in line))
    if official:
        if "Accepted " not in stdout:
            raise ValueError(stdout)
        return None, metrics
    if path.suffix == ".metta":
        names = re.findall(r'\(Accepted "(proof\d+)"\)', stdout)
        if names != [f"proof{i}" for i in range(repetitions)] or f'"proof{repetitions-1}" (LeanStats' not in stdout:
            raise ValueError(f"unexpected repeated session result: {stdout[-500:]}")
        backend = re.search(r'\(Backend "(tcalc-rules-[^"]+)"\)', stdout).group(1)
        verdict = {"verdict": "accepted", "extensions": repetitions, "tcalc_steps":
                   int(re.search(r'\(Steps (\d+)\)', stdout).group(1))}
    else:
        verdict = json.loads(stdout)
        if verdict["verdict"] != "accepted": raise ValueError(verdict)
        backend = verdict.pop("checker_backend")
        verdict.pop("elapsed_ms")
    metrics["backend"] = backend
    if profile:
        declarations = []
        for line in stderr.splitlines():
            if line.startswith("(TransformMatcherStats "):
                metrics.update({key: float(value) for key,value in re.findall(r'(load-ms|prepare-ms)=([0-9.]+)',line)})
            if line.startswith(("(TransformPool ", "(LeanTermCopies ")):
                counters = {k: int(v) for k, v in re.findall(r'([a-z-]+)=(\d+)', line)}
                metrics.update(counters)
                if path.suffix == ".metta" and line.startswith("(TransformPool "):
                    declarations.append(counters)
        if declarations:
            metrics["declaration_pools"] = declarations
        if path.suffix == ".metta" and backend == "tcalc-rules-compiled-c11":
            metrics["recovery"] = check_recovery(binary, tmp, repetitions, ROOT, env)
    return verdict, metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--official", type=Path)
    parser.add_argument("--arena", type=Path, help="Arena _build/tests directory")
    parser.add_argument("--slice", type=Path, help="Pinned 2000-declaration Mathlib export")
    parser.add_argument("--case", action="append", help="Run only these named cases")
    parser.add_argument("--depths", nargs="+", type=int, default=[32, 128, 512])
    parser.add_argument("--extensions", type=int, default=48)
    parser.add_argument("--pairs", type=int, default=0, help="Timed runs, diagnostics off")
    parser.add_argument("--gate", action="store_true",
                        help="Require each workload to meet the fast VM time and memory limits")
    parser.add_argument("--wall-only", action="store_true", help="Run without a hardware instruction counter")
    args = parser.parse_args()
    if min(args.depths) < 1 or args.extensions < 1 or args.pairs < 0: parser.error("invalid workload size")
    if args.gate and (not args.baseline or args.pairs < 5):
        parser.error("--gate requires --baseline and at least five timed pairs")
    failed = []
    engines = {"compiled": args.cetta.resolve()}
    if args.baseline: engines["baseline"] = args.baseline.resolve()
    if args.official: engines["official"] = args.official.resolve()
    catalogue = sha(CATALOGUE)
    if catalogue != PINS["catalogue"]: raise ValueError("qualification catalogue differs")
    binaries = {name: sha(path) for name, path in engines.items()}
    print(json.dumps({"catalogue": catalogue, "binaries": binaries}), flush=True)
    with tempfile.TemporaryDirectory(prefix="lean-transform-") as td:
        tmp = Path(td)
        cases = {}
        for depth in args.depths:
            for shared, stem in [(True, "dag"), (False, "spine")]:
                key = f"{stem}-{depth}"
                cases[key] = path = tmp/f"{key}.ndjson"
                with path.open("w") as out: generate(depth, shared, out)
        cases["repeated"] = repeated(tmp, args.extensions)
        cases["sequence"] = tmp / "sequence.ndjson"
        if args.slice: cases["mathlib-slice"] = args.slice.resolve()
        if args.arena:
            for key in PINS["arena"]: cases[key] = args.arena.resolve()/"perf"/f"{key}.ndjson"
        if args.case and set(args.case)-cases.keys(): parser.error("unknown or unavailable case")
        for key, path in cases.items():
            if args.case and key not in args.case: continue
            if key == "repeated":
                group = hashlib.sha256(path.read_bytes().replace(os.fsencode(tmp), b"{work}"))
                for fragment in sorted(tmp.glob("*.ndjson")):
                    if fragment.stem == "prefix" or fragment.stem.startswith("proof"):
                        group.update(bytes.fromhex(sha(fragment)))
                digest = group.hexdigest()
            else:
                digest = sha(path)
            fixture = f"{key}-{args.extensions}" if key in ("repeated", "sequence") else key
            pin = PINS["arena"].get(key) or PINS["generated"].get(fixture)
            if key == "mathlib-slice":
                pin = PINS["slice"]
            if pin and digest != pin: raise ValueError(f"unexpected input for {key}")
            order = list(engines)
            if key=="repeated" and "official" in order: order.remove("official")
            expected = None
            samples = {k: [] for k in order}
            modes = ["diagnostics"] + ["timing"] * args.pairs
            if args.pairs and not args.wall_only:
                modes.append("instructions")
            instructions = {}
            for trial, mode in enumerate(modes):
                for engine in (order if trial % 2 else order[::-1]):
                    diagnostic = mode == "diagnostics"
                    verdict, metrics = run(engines[engine], path, diagnostic, args.extensions, tmp,
                                           engine == "official", mode == "instructions")
                    backend = {"compiled": "tcalc-rules-compiled-c11", "baseline": "tcalc-rules-fast-c11"}.get(engine)
                    if backend and metrics["backend"] != backend:
                        raise ValueError(f"{engine} ran {metrics['backend']}, expected {backend}")
                    if engine != "official":
                        if expected is not None and expected != verdict: raise ValueError((key,expected,verdict))
                        for field, required in PINS["expected"].get(fixture, {}).items():
                            if verdict.get(field) != required:
                                raise ValueError(f"{key}: unexpected {field}")
                        if path.suffix == ".ndjson" and verdict.get("input_sha256") != digest:
                            raise ValueError(f"{key}: checker read different input")
                        if key.startswith(("dag-", "spine-")):
                            root = "binderDag" if key.startswith("dag-") else "binderSpine"
                            if verdict["root"] != root or verdict["decl_count"] != 4: raise ValueError(verdict)
                        expected = verdict
                    if mode == "timing":
                        samples[engine].append(metrics)
                    elif mode == "instructions":
                        instructions[engine] = metrics["instructions"]
                    print(json.dumps({"case":key, "input":digest, "trial":trial, "engine":engine,
                                      "mode":mode, "diagnostic":diagnostic, "result":verdict, **metrics}), flush=True)
            if args.pairs:
                summary = {k:{"median_seconds":statistics.median(v["wall_seconds"] for v in rows),
                              "peak_kib":max(v["peak_kib"] for v in rows)}
                           for k,rows in samples.items()}
                for engine, count in instructions.items():
                    summary[engine]["instructions"] = count
                passed = None
                if "baseline" in summary:
                    baseline, compiled = summary["baseline"], summary["compiled"]
                    passed = (compiled["median_seconds"] <= 1.05 * baseline["median_seconds"]
                              and compiled["peak_kib"] <= 1.10 * baseline["peak_kib"])
                    if not passed:
                        failed.append(key)
                print(json.dumps({"case":key, "summary":summary, "within_limits":passed}), flush=True)
    if catalogue != sha(CATALOGUE) or any(sha(path) != binaries[name] for name, path in engines.items()):
        raise SystemExit("A checker or the catalogue changed during measurement")
    if args.gate and failed:
        raise SystemExit(f"Workloads outside the cutover limits: {', '.join(failed)}")


if __name__ == "__main__":
    main()
