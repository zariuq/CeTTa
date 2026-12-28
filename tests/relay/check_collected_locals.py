"""Lexical matches inside a collection and the substitutions a reader can see."""
import argparse
from itertools import product
from pathlib import Path

from check_together import check, run


PRELUDE = """
(= (choose (Row $a $a)) Same)
(= (choose (Row $x $y)) (Pick $y $x))
(= (choose (Row red $t)) (First $t))
(= (bind-one (Row $x $y)) (let $t $y (Pair $x $t)))
(= (which (Row $x $y))
   (case (Row $y $x) (((Row $a $a) Same) ((Row $b $c) (Unequal $b $c)))))
(= (walk (More $x $xs)) (Pair $x (walk $xs)))
(= (walk End) End)
"""


def observations():
    values = ['red', 'True', '7', '"a string"', '(Box red)', '(More 2 End)', '7.0', '1/3']
    for x, y in product(values, repeat=2):
        row = f'(Row {x} {y})'
        pairs = [f"(Pick {y} {x})"]
        if x == y:
            pairs.insert(0, "Same")
        if x == "red":
            pairs.insert(-1, f"(First {y})")
        yield f"(choose {row})", pairs
        yield f"(bind-one {row})", [f"(Pair {x} {y})"]
        yield f"(which {row})", ["Same" if x == y else f"(Unequal {y} {x})"]
        yield f"(let (Row $x $y) {row} (let $x $y (Pair $y $x)))", [f"(Pair {y} {y})"]
        yield f"(walk (More {x} (More {y} End)))", [f"(Pair {x} (Pair {y} End))"]
        yield f"(let $p (bind-one {row}) (amb $p $p))", [f"(Pair {x} {y})"] * 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    cases = list(observations())
    for i in range(0, len(cases), 24):
        batch = cases[i:i + 24]
        src = PRELUDE + "\n".join(f"!(answers:values (reify {expr}))" for expr, _ in batch)
        rows = run(binary, src)
        if args.reference and rows != run(args.reference.resolve(strict=True), src):
            raise AssertionError((src, rows))
        for (expr, wanted), got in zip(batch, rows, strict=True):
            if got != "[(" + " ".join(wanted) + ")]":
                raise AssertionError((expr, wanted, got))

    extra = PRELUDE + """
!(let $bag (reify (let (Row $x $y) (Row left right) (chain (unify $z $x) $_ $y)))
   (let $q (reflect $bag) (R $z $q)))
!(let $bag (reify (let (Row $x $y) (Row a b) (let $v (amb $x $y) (chain (unify $z $v) $_ mark))))
   (let $q (reflect $bag) (R $z $q)))
!(let $xs (reify (let (Row $x $x) (Row same $free) $x))
   (let $r (reflect $xs) (R $free $r)))
!(answers:values (reify (let (Row $x $y) (Row 4 5)
   (answers:values (reify (+ $x $y))))))
!(answers:values (reify (which (Row 1 1.0))))
!(answers:values (reify (let $p (fn x (Pair x x)) ($p 7))))
"""
    if args.reference and run(binary, extra) != run(args.reference.resolve(strict=True), extra):
        raise AssertionError(extra)
    check(binary, extra, "(R left right)", "(R b mark), (R a mark)", "(R same same)",
          "((9))", "((Unequal 1.0 1))", "((Pair 7 7))")
    print(f"PASS: {len(cases)} collected lexical calls and caller-binding controls")


if __name__ == "__main__":
    main()
