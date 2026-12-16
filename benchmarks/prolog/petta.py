"""Time the PeTTa clients that invoked SWI during the provider comparison."""
import argparse
from itertools import permutations
import json
import os
from pathlib import Path
import statistics
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "prolog"))
from petta_examples import check_providers, corpus, observe


def measure(args, check, work, entry, engine):
    name = entry["name"]
    oracle = engine == "translator"
    metrics = {}
    start = time.time()
    run = corpus.run_example(
        "swi" if oracle else "cetta", None if oracle else getattr(args, engine),
        work / engine, name, entry["timeout"], fixture=corpus.CONTROLLED_CASES.get(name),
        overlay=check.overlays.get(name), scratch=work, clone_root=args.petta_dir,
        arguments=("--profile", "extended"), process_metrics=metrics)
    end = time.time()
    if run.exit != 0 or run.stderr and not (
            oracle and name == "git_import2.metta" and run.stderr == corpus.LOCAL_CLONE_PROGRESS):
        raise ValueError(f"{engine} {name} exit {run.exit}, diagnostics {run.stderr!r}")
    output = observe(name, run, start, end)
    contract = entry.get("observation", corpus.STDOUT_EXACT_STREAM)
    return corpus.stdout_observation(output, contract), metrics["process_elapsed_ns"] / 1e6


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("native", "foreign", "petta-dir", "calls"):
        parser.add_argument("--" + arg, required=True, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    check = corpus.check_corpus(args.petta_dir, corpus.DEFAULT_MANIFEST,
                                corpus.DEFAULT_OVERLAY_DIR, corpus.DEFAULT_GOLDEN_DIR, True)
    base = check.manifest["base"]
    trace = json.loads(args.calls.read_text())
    if (check.problems or check.entry_problems or trace["base"] != base or
            corpus.git_head(args.petta_dir)[1] != corpus.parse_base(base)[1]):
        raise SystemExit("use the pinned PeTTa checkout and its corresponding provider comparison")
    entries = {entry["name"]: entry for entry in check.manifest["entries"]}
    selected = [k for k, v in trace["calls"].items() if v]
    if (set(trace["calls"]) != set(entries) or trace["results"].get("FAIL")
            or not selected):
        raise SystemExit("the provider comparison is incomplete")
    os.environ["CETTA_PETTA_SEARCH_MACHINE"] = "1"
    engines = ("native", "foreign", "translator")
    print("example native_ms foreign_ms translator_ms")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        check_providers(args, work)
        for engine in engines:
            corpus.copy_base(args.petta_dir, work / engine)
        for name in sorted(selected):
            samples = {e: [] for e in engines}
            expected = None
            # One warm-up, then each order exactly once. Every observation
            # includes startup and must agree with the first output.
            for i, order in enumerate([engines, *permutations(engines)]):
                for engine in order:
                    output, elapsed = measure(args, check, work, entries[name], engine)
                    if expected is None:
                        expected = output
                    elif output != expected:
                        raise ValueError(f"output changed on {name} in {engine}")
                    if i:
                        samples[engine].append(elapsed)
            print(name, *(f"{statistics.median(samples[e]):.3f}" for e in engines), flush=True)


if __name__ == "__main__":
    main()
