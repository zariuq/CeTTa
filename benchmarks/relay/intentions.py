"""Spend the same turns on distinct inputs, retaining or rebuilding the method.

Measure the whole process, including task construction, decisions, checks
and the final task state. This is not a comparison with plain evaluation.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_intention import EXAMPLE
from transport_support import ROOT, check, measure_cmd, run


DRIVER = """
(= (reading $x)
   (quote (Call (Ref assess) ((fn n Nat (succ n))) ($x $x (Refl $x)))))
(= (collect $next $past (Considered $route (Advice (Turn $name $left $q) $p $v $answer)))
   (let $rows (cons-atom (quote (Row $left $q $answer)) $past)
     (case $next
       ((() (Return $rows))
        ($more (let ($x $xs) (decons-atom $more)
          (Try (reading $x) (fn event (collect $xs $rows event)))))))))
!(let* (($owner (intent:start sample COUNT))
        ($xs (quote (READINGS)))
        ((Back $rows $last) (intent:pursue $owner (reading zero) (fn e (collect $xs () e)) 2000000)))
   (Seen $rows (world:facts $owner)))
"""


def number(n):
    return "(succ " * n + "zero" + ")" * n


def program(count, fresh):
    source = EXAMPLE.read_text().split("!(bind! &question", 1)[0]
    tail = " ".join(map(number, range(1, count)))
    controller = DRIVER.replace("COUNT", str(count)).replace("READINGS", tail)
    return source + (controller.replace("(Try ", "(TryNew ") if fresh else controller)


def expected(count):
    rows = []
    for i in range(count):
        x, y = number(i), number(i+1)
        call = f"(Call (Ref assess) ((Lam Nat (succ (idx 0)))) ({x} {x} (Refl {x})))"
        rows.append(f"(Row {count-i-1} {call} (Pair {x} (Pair {y} (Refl {y}))))")
    return [f"[(Seen ({' '.join(reversed(rows))}) ((Turn sample 0 {call})))]"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    check(args.runs > 0, "positive repetition count required")
    print("turns mode instructions peak_KiB seconds", flush=True)
    for count in (1, 4, 12):
        rows = expected(count)
        for fresh in (False, True):
            source = program(count, fresh)
            check(run(binary, source) == rows, (count, fresh))
            cmd = [str(binary), "--quiet", "--lang", "relay", "-e", source]
            ins, peak, sec = measure_cmd(cmd, args.runs, rows)
            print(count, "fresh" if fresh else "keep", int(ins), int(peak), round(sec, 4), flush=True)


if __name__ == "__main__":
    main()
