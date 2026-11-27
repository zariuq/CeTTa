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


def check(binary, backend, source, rules, timeout, timing, steps):
    env = {**os.environ, "CETTA_LEAN_RULES": str(rules), "LC_ALL": "C"}
    command = [binary, "--lang", "lean", "--profile", "open", "--explain"]
    if steps is not None:
        command.extend(("--steps", str(steps)))
    command.append(source)
    if timing is not None:
        command = ["/usr/bin/time", "-f", "%e %M", "-o", timing, *command]
    process = subprocess.run(command, env=env, timeout=timeout, capture_output=True, text=True)
    outcome = json.loads(process.stdout)
    if outcome.pop("checker_backend") != backend:
        raise ValueError(f"expected backend {backend}")
    if process.returncode not in (0, 1):
        raise ValueError(f"checker did not decide the stream: {outcome.get('reason')}")
    if outcome["verdict"] != ("accepted" if process.returncode == 0 else "rejected"):
        raise ValueError("verdict and exit code disagree")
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
            for pair in range(5 if args.cutover else 1):
                for i in ((0, 1) if pair % 2 == 0 else (1, 0)):
                    try:
                        outcome, sample = check(
                            binaries[i], BACKENDS[i], source, rules, args.timeout, timing, args.steps,
                        )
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
                        print(json.dumps({"pair": pair + 1, "backend": BACKENDS[i],
                                          "seconds": sample[0], "peak_kib": sample[1]}), flush=True)
            print(json.dumps({"input": source.name, "catalogue_sha256": digest, "result": expected}),
                  flush=True)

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
