"""Compare CeTTa's current and compiled Lean checkers on pinned input."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile


BACKENDS = ("tcalc-rules-fast-c11", "tcalc-rules-compiled-c11")


def observations(result, declaration_only):
    if not declaration_only:
        return result
    fields = ("input_sha256", "verdict", "decl_count", "root", "root_type_hash",
              "root_proof_hash", "has_sorryAx", "has_trustCompiler")
    missing = [key for key in (*fields, "axioms") if key not in result]
    if missing:
        raise ValueError(f"incomplete declaration result: {', '.join(missing)}")
    axioms = result["axioms"]
    if not isinstance(axioms, list) or not all(isinstance(name, str) for name in axioms):
        raise ValueError("expected a list of axiom names")
    # Each dependency is a name. Its enumeration order is internal to the checker.
    return {**{key: result[key] for key in fields}, "axioms": sorted(set(axioms))}


def check_arena_result(source, result):
    stats_file = source.with_suffix(".stats.json")
    stats = json.loads(stats_file.read_text())
    verdicts = {"accept": ("accepted",), "reject": ("rejected",), "either": ("accepted", "rejected")}
    outcome = stats.get("outcome") if isinstance(stats, dict) else None
    if not isinstance(outcome, str) or outcome not in verdicts:
        raise ValueError(f"{stats_file.name} has no recognized Arena outcome")
    with source.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != stats.get("sha256") or digest != result.get("input_sha256"):
        raise ValueError("Arena metadata, input file and checker receipt have different digests")
    if result["verdict"] not in verdicts[outcome]:
        raise ValueError(f"Arena expects {outcome}, checker returned {result['verdict']}")


def check(binary, backend, source, rules, timeout, timing, steps, reference_driver=None):
    env = {**os.environ, "CETTA_LEAN_RULES": str(rules), "LC_ALL": "C"}
    command = ([binary, "--lang", "lean"] if reference_driver is None
               else [binary, "--rules", rules, "--backend", reference_driver])
    command.extend(("--profile", "open", "--explain"))
    if steps is not None:
        command.extend(("--steps" if reference_driver is None else "--max-steps", str(steps)))
    command.append(source)
    if timing is not None:
        command = ["/usr/bin/time", "-f", "%e %M", "-o", timing, *command]
    process = subprocess.run(command, env=env, timeout=timeout, capture_output=True, text=True)
    if process.returncode not in (0, 1, 2):
        raise ValueError(f"checker exited {process.returncode}: {process.stderr[-500:]}")
    outcome = json.loads(process.stdout)
    if outcome.pop("checker_backend") != backend:
        raise ValueError(f"expected backend {backend}")
    if process.returncode not in (0, 1):
        raise ValueError(f"checker did not decide the stream: {outcome.get('reason')}")
    if outcome["verdict"] != ("accepted" if process.returncode == 0 else "rejected"):
        raise ValueError("verdict and exit code disagree")
    if type(outcome.get("tcalc_steps")) is not int or outcome["tcalc_steps"] < 0:
        raise ValueError("missing or invalid firing count")
    outcome.pop("elapsed_ms", None)
    sample = None
    if timing is not None:
        seconds, peak_kib = timing.read_text().split()
        sample = (float(seconds), int(peak_kib))
    return outcome, sample


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--compiled", required=True, type=Path)
    parser.add_argument("--reference", type=Path,
                        help="Also compare the independent standalone C11 and x86 vericore decisions")
    parser.add_argument("--arena-expectations", action="store_true",
                        help="Require the input digest and verdict specified by each adjacent Arena .stats.json")
    parser.add_argument("--declaration-only", action="store_true",
                        help="Compare verdict, declaration identity, hashes and axiom dependencies, and report each checker's firing count separately")
    parser.add_argument("--rules", required=True, type=Path)
    parser.add_argument("--catalogue-sha256", required=True)
    parser.add_argument("--timeout", type=float, default=120)
    parser.add_argument("--steps", type=int, help="Per-declaration firing limit")
    parser.add_argument("--cutover", action="store_true", help="Measure the slice gate over five alternating pairs")
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    rules = args.rules.resolve()
    digest = hashlib.sha256(rules.read_bytes()).hexdigest()
    if digest != args.catalogue_sha256:
        parser.error("unexpected rule catalogue digest")
    if args.cutover and len(args.inputs) != 1:
        parser.error("the cutover gate measures one pinned corpus slice")
    if args.steps is not None and args.steps <= 0:
        parser.error("the firing limit must be positive")
    binaries = (args.baseline.resolve(), args.compiled.resolve())

    measurements = [[], []]
    with tempfile.TemporaryDirectory(prefix="lean-checker-timing-") as directory:
        timing = Path(directory) / "run" if args.cutover else None
        for source in args.inputs:
            expected = None
            firing_counts = {}
            for pair in range(5 if args.cutover else 1):
                for i in ((0, 1) if pair % 2 == 0 else (1, 0)):
                    try:
                        outcome, sample = check(
                            binaries[i], BACKENDS[i], source, rules, args.timeout, timing, args.steps,
                        )
                        if args.declaration_only:
                            firing_counts[BACKENDS[i]] = outcome["tcalc_steps"]
                        outcome = observations(outcome, args.declaration_only)
                    except (ValueError, subprocess.TimeoutExpired) as error:
                        parser.exit(1, f"{source.name} {BACKENDS[i]}  {error}\n")
                    if expected is None:
                        expected = outcome
                    elif expected != outcome:
                        print(json.dumps({"expected": expected, "actual": outcome,
                                          "backend": BACKENDS[i]}))
                        parser.exit(1, f"{source.name} has differing results\n")
                    if sample is not None:
                        measurements[i].append(sample)
                        trial = {"pair": pair + 1, "backend": BACKENDS[i],
                                 "seconds": sample[0], "peak_kib": sample[1]}
                        if args.declaration_only:
                            trial["firings"] = firing_counts[BACKENDS[i]]
                        print(json.dumps(trial), flush=True)
            checked = list(BACKENDS)
            if args.reference:
                for driver, backend in (("c", "tcalc-rules-c11"), ("vericore", "tcalc-rules-vericore-x86")):
                    try:
                        actual, _ = check(args.reference.resolve(), backend, source, rules,
                                          args.timeout, None, args.steps, driver)
                        if args.declaration_only:
                            firing_counts[backend] = actual["tcalc_steps"]
                        actual = observations(actual, args.declaration_only)
                    except (ValueError, subprocess.TimeoutExpired) as error:
                        parser.exit(1, f"{source.name} {backend}  {error}\n")
                    if actual != expected:
                        parser.exit(1, f"{source.name} {backend} disagrees: {actual} versus {expected}\n")
                    checked.append(backend)
            if args.arena_expectations:
                try:
                    check_arena_result(source, expected)
                except (OSError, ValueError) as error:
                    parser.exit(1, f"{source.name}  {error}\n")
            report = {"input": source.name, "catalogue_sha256": digest, "backends": checked, "result": expected}
            if args.declaration_only:
                report["firings_by_backend"] = firing_counts
            print(json.dumps(report), flush=True)

    if hashlib.sha256(rules.read_bytes()).hexdigest() != digest:
        parser.exit(1, "the rule catalogue changed during the run\n")
    if args.cutover:
        if expected["verdict"] != "accepted":
            parser.exit(1, "the performance input was rejected\n")
        times = [statistics.median(m[0] for m in samples) for samples in measurements]
        memory = [max(m[1] for m in samples) for samples in measurements]
        qualified = times[1] <= 1.05 * times[0] and memory[1] <= 1.10 * memory[0]
        print(json.dumps({"median_seconds": times, "peak_kib": memory, "slice_gate": qualified}))
        return 0 if qualified else 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
