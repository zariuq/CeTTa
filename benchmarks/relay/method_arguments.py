"""What does an exact, checked, *unreduced* call cost after many inputs?

The ordinary and prepared routes return the same stamp, full question,
exact residual and written type. Both include setup. The benchmark also
prices a different observation: direct normalization versus explicit
execution of the prepared method. Do not compare unlike outputs.
"""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tests" / "relay"))
from check_late_witness import example_parts, parse_obs
from check_method_arguments import HEADER
from prefix_oracle import codomain, py_peel_prefix, to_db
from transport_support import ROOT, S, check, measure_cmd, parse_row, run


FRESH = """
!(map-atom &requests $xs
    (let (Prefix $id $call (Has $term $T) $p)
           (interface:prefix &v1 (call-at $xs) 2000000)
       (Observation $id $call $term $T)))
"""
PREPARED = """
!(let (Prepared $plan $use) (interface:prepare-prefix &v1 &base 2000000)
   (map-atom &requests $xs
     (let (Application $id $call $term (Has $guard $T)) (App $use (Apply $xs))
       (Observation $id $call $term $T))))
"""
DIRECT = """
!(let $reviewer (math:reviewer &v1)
   (map-atom &requests $xs
     (let* (($t (term-at $xs))
            ((Judged $id $q $value) (App $reviewer (quote (type:normal $t)))))
       (Outcome $id $value))))
"""
EXECUTE = """
!(let (Prepared $plan $use) (interface:prepare-prefix &v1 &base 2000000)
   (map-atom &requests $xs
     (let* (((Prepared $p $ready) (App $use (Supply $xs)))
            ((Judged $id $q $value) (App $ready Run)))
       (Outcome $id $value))))
"""


def numeral(n):
    return "(succ " * n + "zero" + ")" * n


def workload(n):
    pairs = [f"({numeral(i)} (Pair {numeral(i+1)} (Refl {numeral(i+1)})))" for i in range(n)]
    return example_parts()[0] + HEADER + "!(bind! &requests (quote (" + " ".join(pairs) + ")))\n"


def verify(binary, source, n):
    details, = run(binary, source + """
!(let* (((Signature $id) (math:stamp &v1))
        ((Answers ((Declarations $nat $a $shift $read (: decide (Definition $type $rule)))))
          (module:query &v1 (quote (type:declarations))))
        ($review (math:reviewer &v1)))
   (Predict $id $rule $type &policy &requests
      (map-atom &requests $xs (observe-term $review (term-at $xs)))))
""")
    tag, key, rule, ty, policy, pairs, observed = parse_row(details)
    check(tag == S("Predict") and len(set(pairs)) == n, details)
    check([parse_obs(o) for o in observed] == [(i+4, i+5) for i in range(n)], observed)
    expected = run(binary, source + FRESH)
    row, = expected
    for pair, entry in zip(pairs, parse_row(row), strict=True):
        label, stamp, call, raw, result = entry
        check(label == S("Observation") and key == stamp, entry)
        check(call == (S("Call"), (S("Ref"), S("decide")), (policy,), pair), call)
        wanted = py_peel_prefix(to_db(rule), [to_db(policy)], list(map(to_db, pair)))
        check(to_db(raw) == wanted, raw)
        check(to_db(result) == codomain(to_db(ty), (policy, *pair)), result)
    check(run(binary, source + PREPARED) == expected, "unequal written applications")
    outcomes = run(binary, source + DIRECT)
    normals, = outcomes
    for item in parse_row(normals):
        label, stamp, normal = item
        check((label, stamp, normal[0]) == (S("Outcome"), key, S("Normal")), item)
    check(run(binary, source + EXECUTE) == outcomes, "unequal executions")
    return expected, outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--counts", type=int, nargs="+", default=[1, 5, 12])
    args = parser.parse_args()
    check(args.runs > 0 and min(args.counts) > 0, "positive counts required")
    binary = args.binary.resolve(strict=True)
    print("calls observation route instructions peak_KiB seconds", flush=True)
    for count in args.counts:
        source = workload(count)
        expected, outcomes = verify(binary, source, count)
        for label, route, program, output in (
            ("written", "fresh", FRESH, expected), ("written", "prepared", PREPARED, expected),
            ("normal", "direct", DIRECT, outcomes), ("normal", "prepared", EXECUTE, outcomes),
        ):
            cmd = [str(binary), "--quiet", "--lang", "relay", "-e", source + program]
            ins, peak, sec = measure_cmd(cmd, args.runs, output)
            print(count, label, route, int(ins), int(peak), round(sec, 4), flush=True)


if __name__ == "__main__":
    main()
