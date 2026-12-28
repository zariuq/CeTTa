"""First exclusion and complete two-edit proof search, including setup."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_reopening_reasons import example_parts
from transport_support import ROOT, check, measure_cmd, run


# Control: same region splits and deletion order, rescanning every
# support from the beginning and testing each possible deletion.
CONTROL = """
(= (old-seek $stack $supports)
   (if (== $stack ()) Done
      (let ((Region $yes $no) $rest) (decons-atom $stack)
        (case (cuts:needs $supports $yes)
          ((Ready (Ask (cuts:reduce $supports $yes) $stack))
           ((Hit $s) (old-seek (cuts:split $yes $no $s $rest) $supports)))))))
"""


def compare(binary, runs, label, prefix, queries, expected):
    for name, expr in queries:
        source = prefix + expr
        ins, rss, sec = measure_cmd(
            [str(binary), "--quiet", "--lang", "relay", "-e", source], runs, expected)
        print(label, name, int(ins), int(rss), round(sec, 4), flush=True)


def first(binary, runs, n):
    rows = " ".join(f"(a{i:03} b{i:03})" for i in range(n))
    # Charge both methods for the same definitions. Use their internal
    # functions so the baseline shares the actual splitter and trimmer.
    prefix = (ROOT / "lib/relay_exclusions.metta").read_text() + "\n" + CONTROL
    prefix += f"!(bind! &ss (quote ({rows})))\n"
    choices = [("rescan", "(old-seek ((Region () ())) &ss)"),
               ("forward", "(cuts:seek ((Region () ())) () &ss)")]
    expected = ["[(First (" + " ".join(f"a{i:03}" for i in range(n)) + f") {n+1})]"]
    compare(binary, runs, str(n), prefix,
            [(name, f"!(let (Ask $omit $stack) {q} (First $omit (size-atom $stack)))")
             for name, q in choices], expected)

PRELUDE = """
(= (drain $w)
   (case (App $w Next)
      ((Done $w)
       ((Yield $row $next) (drain $next)))))
(= (open-here $m)
   (let (Ready $w) (reasons:retain $m &claim 500000) (drain $w)))
(= (keep-here $w $m)
   (let (Revised $yes $no $next) (App $w (At $m 500000)) (drain $next)))
(= (brief $w)
   (let (Frontier (Known $ks) (Unresolved $gs) Done) (App $w View)
     (Found (sort-atom $ks) (sort-atom $gs))))
"""


def edits(binary, runs):
    prefix = example_parts()[0] + PRELUDE
    fresh = "!(Results (brief (open-here &v1)) (brief (open-here &v2)) (brief (open-here &v3)))"
    keep = """
!(let* (($a (open-here &v1)) ($b (keep-here $a &v2)) ($c (keep-here $b &v3)))
    (Results (brief $a) (brief $b) (brief $c)))
"""
    expected = run(binary, prefix + fresh)
    check(len(expected) == 1 and expected[0].count("(Found ") == 3, expected)
    compare(binary, runs, "edits", prefix, [("fresh", fresh), ("carry", keep)], expected)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs > 0, "positive repetition count required")
    binary = args.binary.resolve(strict=True)
    print("workload policy instructions peak_KiB seconds")
    for n in (1, 16, 64, 256):
        first(binary, args.runs, n)
    edits(binary, args.runs)


if __name__ == "__main__":
    main()
