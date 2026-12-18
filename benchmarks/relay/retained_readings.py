#!/usr/bin/env python3
"""Read two-hop counts as a route network grows between pages.

A repeated edge is another route. Each round inserts one new origin;
its old and new replies are specified by counting occurrences, not by
one of the measured paths. Independent requests are a comparison only
when the client already knows the next origin. They do not retain the
same investigation or check its history.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def workload(mode, pages, width):
    code = ["(road 0 a)", "(road 0 a)", "(road 0 b)"]
    code.extend(f"(road {hub} city{i})" for hub in ("a", "b") for i in range(width))
    code.append("""(= (ask $n)
        (count (reify (match &self (, (road $n $y) (road $y $z)) $z))))""")
    expected = []

    def step(expr, observation="()"):
        code.append(f"!({expr})")
        expected.append(f"[{observation}]")

    origins = " ".join(f"(ask {i})" for i in range(pages))
    counts = []
    for i in range(pages):
        if i:
            step(f"add-atom &self (road {i} a)")
            if not i % 2:
                step(f"add-atom &self (road {i} b)")
        if not i or mode == "restart":
            if mode != "separate":
                step(f"bind! &s (search (amb {origins}))")
                step("work:schedule &s dfs", "dfs")
                if i:
                    step(f"take &s {i}", f"(Page ({' '.join(counts)}) more)")
        elif mode == "validate":
            step("work:revalidate &s", "revalidated")
        answer = str(width * (3 if not i else 1 + (i % 2 == 0)))
        if mode == "separate":
            step(f"ask {i}", answer)
        else:
            status = "complete" if i+1 == pages else "more"
            step("take &s 1", f"(Page ({answer}) {status})")
            if mode == "restart" and i+1 < pages:
                step("work:cancel &s", "cancelled")
        counts.append(answer)
    return "\n".join(code), "\n".join(expected) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--pages", nargs="+", type=int, default=[1, 8, 16])
    parser.add_argument("--width", type=int, default=24)
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if min(*args.pages, args.repeat) < 1 or args.width < 8:
        parser.error("use positive pages and repetitions, and at least eight cities per hub")
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("pages strategy instructions peak_KiB")
    modes = ["restart", "validate", "separate"]
    for pages in args.pages:
        samples = {mode: [] for mode in modes}
        for rep in range(args.repeat):
            for mode in modes[::1 if rep % 2 == 0 else -1]:
                source, expected = workload(mode, pages, args.width)
                samples[mode].append(measure(binary, source, expected))
        for mode, group in samples.items():
            print(pages, mode, *(median(xs) for xs in zip(*group)), flush=True)


if __name__ == "__main__":
    main()
