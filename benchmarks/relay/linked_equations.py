#!/usr/bin/env python3
"""Compare a linked recurrence, its checked expansion and the derived map.

The client supplies an integer depth, fixes the parameter at three, and
requests the full unary result. The first three routes install the same
two definitions. The fourth knows the multiplication law in advance and
does not pay for any source, proof or translation. Include process startup,
conversion, all setup and printing. Use the same depths for each route.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from statistics import median

from normalize import measure


SOURCE = """!(bind! &m (eqs:install (quote (Source
    (Record (: rec.sum (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.sum zero $v) $v))
    (Record (= (rec.sum (succ $k) $v) (succ (rec.sum $k $v))))
    (Record (: rec.product (Pi n Nat (Pi m Nat Nat))))
    (Record (= (rec.product zero $v) zero))
    (Record (= (rec.product (succ $k) $v) (rec.sum $v (rec.product $k $v))))))))"""


def workload(mode, depth, count):
    code = ["(= (unary $n) (foldl-atom (range-atom 0 $n) zero $z $i (succ $z)))"]
    expected = []
    if mode != "hand":
        libraries = ["!(import-as! &self equations eqs)"]
        if mode == "linked":
            libraries += ["!(import-as! &self affine aff)", "!(import! &self link)"]
        code.extend([*libraries, SOURCE])
        expected.extend(["[()]"] * (len(libraries) + 1))
    if mode == "linked":
        code.append("!(bind! &method (link:prepare &m rec.product 3))")
        expected.append("[()]")
    for i in range(count):
        n = max(0, depth - i % 2)
        if mode in ("linked", "hand"):
            expr = f"(aff:apply &method {n})" if mode == "linked" else f"(* {n} 3)"
            code.append(f"!(let $y (unary {expr}) (quote (Answers ($y))))")
        else:
            head = "Ref rec.product" if mode == "checked" else "rec.product"
            code.append(f"!(let $n (unary {n}) (module:query &m "
                        f"(quote ({head} $n (succ (succ (succ zero)))))))")
        value = "(succ " * (3*n) + "zero" + ")" * (3*n)
        expected.append(f"[(Answers ({value}))]")
    if mode == "linked":
        code.append("!(aff:stats &method)")
        expected.append(f"[(Executions {count} 0 0 native)]")
    return "\n".join(code), "\n".join(expected) + "\n"


def batch(mode, count, distinct, mixed=False):
    # The same repeated and distinct requests, each with a fresh handle.
    if mixed:
        example = Path(__file__).resolve().parents[2] / "examples/relay/returned_evidence.metta"
        program = example.read_text()
        setup = program[:program.index("!(bind! &two ")]
        times, plus = "rec.times", "rec.plus"
    else:
        setup = """!(import-as! &self equations eqs)
!(import-as! &self affine aff)
!(import! &self link)
""" + SOURCE
        times, plus = "rec.product", "rec.sum"
    requests = [(times if i % 2 == 0 else plus, i if distinct else i % 7)
                for i in range(count)]
    names = " ".join(f"({f} {x})" for f, x in requests)
    code = [setup, f"!(bind! &requests (quote ({names})))"]
    if mode == "shared":
        code.append("!(bind! &plans (link:prepare-many &m &requests))")
    else:
        code.append("!(bind! &plans (map-atom &requests ($f $x) (link:prepare &m $f $x)))")
    code.append("!(map-atom &plans $p (aff:apply $p 100))")
    code.append("!(map-atom &plans $p (aff:stats $p))")
    values = " ".join(str(100*x if f == times else 100+x) for f, x in requests)
    counters = " ".join(["(Executions 1 0 0 native)"] * count)
    return "\n".join(code), "[()]\n" * (8 if mixed else 6) + f"[({values})]\n[({counters})]\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", nargs="+", type=int, default=[2, 24, 48])
    parser.add_argument("--batch", action="store_true", help="compare one analysis with repeated preparation; sizes count requests")
    parser.add_argument("--calls", type=int, default=3)
    parser.add_argument("--repeat", type=int, default=5)
    parser.add_argument("--distinct", action="store_true", help="use a new parameter at each batch position")
    parser.add_argument("--mixed", action="store_true", help="include dependent proofs between the batch targets")
    opts = parser.parse_args()
    if (opts.distinct or opts.mixed) and not opts.batch:
        parser.error("--distinct and --mixed need --batch")
    if min(opts.sizes) < int(opts.batch) or min(opts.calls, opts.repeat) < 1:
        parser.error("use nonnegative depths and positive counts")
    binary = opts.binary.resolve(strict=True)
    print(binary.name, sha256(binary.read_bytes()).hexdigest())
    print("size route instructions peak_KiB")
    modes = ["separate", "shared"] if opts.batch else ["source", "checked", "linked", "hand"]
    for depth in opts.sizes:
        samples = {mode: [] for mode in modes}
        for i in range(opts.repeat):
            for mode in modes[::1 if i % 2 == 0 else -1]:
                source, expected = (batch(mode, depth, opts.distinct, opts.mixed) if opts.batch else
                                    workload(mode, depth, opts.calls))
                samples[mode].append(measure(binary, source, expected))
        for mode, group in samples.items():
            print(depth, mode, *(median(c) for c in zip(*group)), flush=True)


if __name__ == "__main__":
    main()
