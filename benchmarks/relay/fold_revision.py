"""What can travel between immutable revisions of one higher-order fold?

The same module versions and full stamped step are charged to both
strategies, including the first compilation. A separate control asks the
receiving module for the normal values and predicts the unreduced calls.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_changing_fold import example_parts, peano_to_int
from transport_support import ROOT, S, check, measure_cmd, parse_row, run


def succ(count, value):
    return "(succ " * count + value + ")" * count


def setup(count, changing):
    programs = []
    for i in range(count):
        f = f"(quote (: f (Definition (Pi x Nat Nat) (fn x {succ(i+1, 'x')}))))"
        g = "(quote (: g (Definition (Pi x Nat Nat) (fn x x))))"
        head = f"(leaf-change &head (quote (fn v {succ(i if changing else 0, 'v')})))"
        programs.append(f"(At (make-sig {f} {g}) {head})")
    return example_parts()[0] + f"""
!(import! &self relay (reverse))
(= (leaf-change (IndG $name $params $p (Cases $old $tag $wrap $fan) $is) $new)
   (quote (IndG $name $params $p (Cases (Case leaf $new) $tag $wrap $fan) $is)))
!(bind! &versions ({' '.join(programs)}))
"""


FRESH = """
!(map-atom &versions (At $m $head)
    (let (Prepared $plan $f) (interface:prepare-layer $m $head 0)
      (App $f &child-fan)))
"""
REUSE = """
!(let* (((At $m $head) (car-atom &versions))
        ((Retained Built (Prepared $plan $f) $again) (interface:retain-layer $m $head 0))
        ((State $end $results)
          (foldl-atom (cdr-atom &versions) (State $again ((App $f &child-fan)))
            $state (At $mod $h)
            (let* (((State $next $acc) $state)
                   ((Retained MODE (Prepared $info $g) $move) (App $next (At $mod $h))))
              (State $move (cons-atom (App $g &child-fan) $acc))))))
    (reverse $results))
"""


def validate(binary, prefix, count, changing):
    row, = run(binary, prefix + """
!(Checked &child-fan (map-atom &versions (At $m $head)
    (Entry (math:stamp $m) $head (norm-in (math:reviewer $m) (apply-head $head &child-fan)))))
""")
    tag, subject, entries = parse_row(row)
    check(tag == S("Checked") and len(entries) == count, row)
    check(len({sig for _, sig, _, _ in entries}) == count, "signatures repeat")
    expected = []
    _, _, depth, child = subject
    for i, (entry, (stamp, key), head, normal) in enumerate(entries):
        check(entry == S("Entry") and stamp == S("Signature"), entry)
        check(peano_to_int(normal) == 3 + i * (2 if changing else 1), normal)
        wrap = head[4][3]
        check(wrap[:2] == (S("Case"), S("wrap")), wrap)
        call = (*head[:5], (S("Indices"), depth), child)
        out = wrap[2]
        for arg in (depth, child, call):
            out = S("App"), out, arg
        expected.append((S("Step"), key, (*head, subject), S("Nat"), out))
    steps = run(binary, prefix + FRESH)
    check(len(steps) == 1 and parse_row(steps[0]) == tuple(expected), "fresh reference steps")
    return steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    args = parser.parse_args()
    check(args.runs > 0, "positive repetition count required")
    binary = args.binary.resolve(strict=True)
    print("versions change policy instructions peak_KiB seconds")
    for changing in (False, True):
        for count in (1, 4, 16):
            prefix = setup(count, changing)
            steps = validate(binary, prefix, count, changing)
            shared = REUSE.replace("MODE", "Rebound" if changing else "Reused")
            for label, route in (("retain", shared), ("fresh", FRESH)):
                ins, peak, sec = measure_cmd(
                    [str(binary), "--quiet", "--lang", "relay", "-e", prefix + route],
                    args.runs, steps)
                print(count, "methods" if changing else "definitions", label,
                      int(ins), int(peak), round(sec, 3), flush=True)


if __name__ == "__main__":
    main()
