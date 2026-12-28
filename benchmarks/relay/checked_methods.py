"""Cost of checking generated methods anew versus preparing two independent readers.

Both commands generate the same leaf algebra, construct each proof and
check it at the rebuilt conclusion. Include preparation and process setup.
"""
import argparse
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter


ROOT = Path(__file__).resolve().parents[2]
START = """!(import! &self derive)
!(import! &self routes)
!(import! &self mathematics)
!(bind! &m (mathematics:freeze))
"""


def subject(profile, i):
    def grow(n, x):
        for _ in range(n):
            x = f"(succ {x})" if profile == "Dependent" else f"(Lift {x})"
        return x

    if profile == "Dependent":
        return f"(Case succ (fn n (fn ih (Pair {grow(i // 4, 'n')} {grow(i % 4, 'ih')}))))"
    return f"(Abs (fn x (Call {grow(i // 4, 'x')} {grow(i % 4, 'x')})))"


def workload(profile, n, prepare):
    root, cuts = ('"Method"', "()") if profile == "Dependent" else ('"Term"', '(quote (("Seal" 0)))')
    key = f"{profile} {cuts} {root}"
    terms = " ".join(subject(profile, i) for i in range(n))
    choose = f"((Directions $model $first $last) (routes:directions {key}))"
    if prepare:
        setup = f"""((Ready $send) (derive:prover &m {key} $model $last))
                   ((Ready $read) (derive:reader &m {key} $model))"""
        prove = "($send (quote (For $term 60000)))"
        replay = "($read (quote (Read $term $proof 60000)))"
    else:
        setup = ""
        prove = f"(derive:prove &m {key} $model $last $term 60000)"
        replay = f"(derive:replay &m {key} $model $term $proof 60000)"
    src = START + f"""!(let* ({choose} {setup})
        (map-atom (quote ({terms})) $term (let $proof {prove} {replay})))"""
    return src, "[(" + " ".join([f"(CheckedInstance {profile} {root})"] * n) + ")]"


def measure(binary, profile, n, prepare):
    src, expected = workload(profile, n, prepare)
    cmd = ["perf", "stat", "-x,", "-e", "instructions:u", "--", "/usr/bin/time", "-f",
           "%M,RSS,", binary, "--quiet", "--lang", "relay", "-e", src]
    t = perf_counter()
    p = subprocess.run(cmd, text=True, capture_output=True, check=True, cwd=ROOT, timeout=100)
    elapsed = perf_counter() - t
    if p.stdout.strip() != expected:
        raise ValueError((expected, p.stdout[:300]))
    instructions, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",instructions:u," in s]
    rss, = [int(s.split(",")[0]) for s in p.stderr.splitlines() if ",RSS," in s]
    return instructions, rss, elapsed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--sizes", type=int, nargs="+", default=[1, 16])
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    print("profile terms mode instructions:u RSS(KiB) seconds")
    for profile in ("Sealed", "Dependent"):
        for n in args.sizes:
            for prepare in (False, True):
                runs = [measure(binary, profile, n, prepare) for _ in range(args.runs)]
                ins, rss, sec = map(median, zip(*runs))
                print(profile, n, "prepared" if prepare else "fresh", ins, rss, f"{sec:.4f}", flush=True)


if __name__ == "__main__":
    main()
