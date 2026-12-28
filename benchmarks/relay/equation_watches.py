"""An open contextual equation with independently arriving output fields.

Report process instructions and peak KiB, including setup and observation.
The joint case knows every answer at the same time. The bound case has
already fixed all fields by matching; the new values need checking.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


def workload(n, fields, mode):
    keys = [f"$v{i}" for i in range(fields)]
    names = " ".join(keys)
    values = " ".join(map(str, range(fields)))
    suffix = f" {values}" if mode == "bound" else ""
    pattern = f" {names}" if mode == "bound" else ""
    facts = f"(f (fn x x){suffix}) " * n
    query = (f"(match &self (f (fn x (ctx $F x x)){pattern}) "
             f"(Result (ctx $F left right) {names}))")
    packets = [f"({key} {i})" for i, key in enumerate(keys)]
    joint = " ".join(packets) if mode == "joint" else ""
    staged = "" if joint else " ".join(
        f"((Refined 0 {n} 0) (work:refine $h (quote ({pair}))))" for pair in packets)
    source = facts + f"""
!(let* (($p (unify (fn x (fn y (ctx $k x y))) (fn i (fn j i)) $k bad))
        ($h (search (count (collapse (let (Result left {values}) {query} yes)))))
        ((Page () waiting) (take $h 1))
        {staged}
        ($receipt (work:refine $h (quote ({joint} ($F $p))))))
    (Report $receipt (take $h 1)))
"""
    return source, f"[(Report (Refined {n} 0 0) (Page ({n}) complete))]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--repeat", type=int, default=3)
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    binaries = [p.resolve(strict=True) for p in args.binaries]
    for i, binary in enumerate(binaries):
        print(i, sha256(binary.read_bytes()).hexdigest())
    print("matches fields arrival binary instructions peak_KiB")
    for n, k, mode in [(64, 0, "staged"), (64, 8, "staged"), (64, 32, "staged"),
                       (64, 16, "bound"), (512, 64, "staged"), (512, 64, "joint")]:
        case = workload(n, k, mode)
        rows = [[] for _ in binaries]
        for trial in range(args.repeat):
            for i in range(len(rows))[::1 if trial % 2 == 0 else -1]:
                rows[i].append(measure(binaries[i], *case))
        for i, samples in enumerate(rows):
            print(n, k, mode, i, *map(median, zip(*samples)), flush=True)


if __name__ == "__main__":
    main()
