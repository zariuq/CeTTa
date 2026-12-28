"""Measure checks at every dispatch, including small pages and setup.

The reference option compares a build resolving retained objects again
at each instruction. The unguarded run is a cost control, not a way to
implement revocation. No proof-service call or external effect is timed.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_guarded_work import GUARD
from transport_support import ROOT, check, measure_cmd, run


def experiment(watch, visits, size):
    install = "(work:watch &worker &g &p)" if watch else "idle"
    source = GUARD + f"""
(= (loop) (loop))
!(bind! &worker (work:live (loop)))
!(bind! &status {install})
!(map-atom (range-atom 0 {visits}) $i (take &worker 1 (Dispatches {size})))
!(work:view &worker)
!(world:revoke &hall &g)
!(take &worker 1 (Dispatches 20))
"""
    expected = ["[(" + " ".join(["(Page () paused)"] * visits) + ")]",
                f"[(Frontier 0 1 0 fifo {visits * size})]", "[revoked]",
                "[(Page () (interrupted revoked))]" if watch else "[(Page () paused)]"]
    return source, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs > 0, "positive repetition count required")
    builds = [("core", args.binary.resolve(strict=True))]
    if args.reference:
        builds.append(("before", args.reference.resolve(strict=True)))
    print("build watched visits dispatches instructions peak_KiB seconds", flush=True)
    for visits, size in ((1, 1), (1000, 100), (1, 100000)):
        for name, binary in builds:
            for watch in (False, True):
                source, expected = experiment(watch, visits, size)
                check(run(binary, source) == expected, (name, watch, visits, size))
                command = [str(binary), "--quiet", "--lang", "relay", "-e", source]
                ins, rss, sec = measure_cmd(command, args.runs, expected)
                print(name, watch, visits, size, int(ins), int(rss), round(sec, 4), flush=True)


if __name__ == "__main__":
    main()
