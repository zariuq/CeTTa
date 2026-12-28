"""What is saved by keeping constructor equations open at the method vector?

All three runs emit the identical stamp, input, type and next expression
at each subject. Only the Transform route also builds and replays proof
articles. A native normal form is a different observation.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_prepared_layers import TREE, next_tree
from transport_support import ROOT, S, check, measure_cmd, parse_row, run


PREPARE = "(interface:prepare-layer &m &head 0)"
PREPARED = f"""!(let (Prepared $plan $f) {PREPARE}
    (map-atom &sample $s (App $f $s)))"""
REPEAT = f"""!(map-atom &sample $s
    (let (Prepared $plan $f) {PREPARE} (App $f $s)))"""
TRANSFORM = """!(map-atom &sample $s
    (let (Layer $k $x $a $rhs $proof) (interface:layer &m (apply-head &head $s) 4000000)
       (Step $k $x $a $rhs)))"""


def increasing(binary, key, runs):
    """Eight distinct indices, each used once. Keep the methods only."""
    indices, subjects = [], []
    n, tree = "zero", "(leaf Nat zero)"
    for _ in range(8):
        indices.append(f"(Indices {n})")
        subjects.append(tree)
        tree, n = f"(shift Nat {n} {tree})", f"(succ {n})"
    pairs = " ".join(f"({i} {t})" for i, t in zip(indices, subjects, strict=True))
    prefix = TREE + f"""
!(bind! &common (let (IndG $name $p $P $cases $is) &head
    (quote (IndG $name $p $P $cases))))
!(bind! &requests (quote ({pairs})))
"""
    common = """!(let (Family $plan $at) (interface:prepare-layer &m &common 0)
     (map-atom &requests ($is $s)
       (let (Prepared $one $f) (App $at $is) (App $f $s))))"""
    separate = """!(map-atom &requests ($is $s)
     (let (Prepared $one $f) (interface:prepare-layer &m (let (IndG $name $p $P $cases) &common
           (quote (IndG $name $p $P $cases $is))) 0)
       (App $f $s)))"""
    view, = run(binary, prefix + "!(Sample &common &requests)")
    _, head, inputs = parse_row(view)
    expected = []
    for i, (coords, subject) in enumerate(inputs):
        full = (*head, coords)
        if i == 0:
            method = head[4][1][2]
            out = (S("App"), method, S("zero"))
        else:
            method = head[4][2][2]
            _, _, d, child = subject
            out = method
            for arg in [d, child, (*head, (S("Indices"), d), child)]:
                out = (S("App"), out, arg)
        expected.append((S("Step"), key, (*full, subject), S("Nat"), out))
    rows = run(binary, prefix + common)
    check(len(rows) == 1 and parse_row(rows[0]) == tuple(expected), "changing-index steps")
    for label, method in [("vary-shared", common), ("vary-separate", separate)]:
        ins, peak, sec = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", prefix + method], runs, rows)
        print(len(inputs), label, int(ins), int(peak), round(sec, 3), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs > 0, "positive repetition count required")
    binary = args.binary.resolve(strict=True)
    view, = run(binary, TREE + "!(Sample &head &subjects (math:stamp &m))")
    _, head, subjects, (tag, key) = parse_row(view)
    check(tag == S("Signature") and len(set(subjects)) == 8, view)
    print("subjects route instructions peak_KiB seconds")
    for n in (1, 8):
        prefix = TREE + f"!(bind! &sample (map-atom (range-atom 0 {n}) $i (index-atom &subjects $i)))\n"
        rows = run(binary, prefix + PREPARED)
        expected = tuple((S("Step"), key, (*head, x), S("Nat"), next_tree(head, x)) for x in subjects[:n])
        check(len(rows) == 1 and parse_row(rows[0]) == expected, rows)
        for label, method in [("prepared", PREPARED), ("repeat", REPEAT), ("transform", TRANSFORM)]:
            ins, peak, sec = measure_cmd(
                [str(binary), "--quiet", "--lang", "relay", "-e", prefix + method], args.runs, rows)
            print(n, label, int(ins), int(peak), round(sec, 3), flush=True)
    increasing(binary, key, args.runs)


if __name__ == "__main__":
    main()
