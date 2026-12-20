"""Same powerset question via direct inclusion, graph materialization or a symbolic query."""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def ordinal(n):
    rows = ["(" + " ".join(map(str, range(k))) + ")" for k in range(n+1)]
    return f"(Picture {n} ({' '.join(rows)}))"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", type=int, nargs="+", default=[0, 3, 5, 6])
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("members route instructions peak_KiB")
    for n in args.sizes:
        if n < 0:
            parser.error("negative ordinal")
        queries = {
            "eager": "(set:member X (set:power Y))",
            "symbolic": "(set:ask (Member X (Power Y)))",
            "direct": "(set:subset X Y)",
        }
        samples = {route: [] for route in queries}
        for rep in range(args.repeat):
            for route in list(queries)[::1 if rep % 2 == 0 else -1]:
                source = "!(import! &self relay_sets)\n"
                for x in [n, n+1]:
                    source += "!" + queries[route].replace("X", ordinal(x)).replace("Y", ordinal(n)) + "\n"
                samples[route].append(measure(binary, source, "[()]\n[True]\n[False]\n"))
        for route, data in samples.items():
            print(n, route, *(median(xs) for xs in zip(*data)), flush=True)


if __name__ == "__main__":
    main()
