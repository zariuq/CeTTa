"""Authored alternatives, data emission, post-cut code and finite result demand."""
import argparse
from collections import Counter
from pathlib import Path

from check_together import check, run


def choices(binary):
    check(binary, """
          !(amb (+ 1 2) 5)
          !(superpose ((+ 1 2) 5))
          !(superpose ((superpose (1 2)) (superpose (3 4))))
          !(superpose ((amb 1 1) (amb) 2))
          !(count (reify (superpose ())))
          !(let $n 4 (superpose ((+ $n 1) (+ $n 2))))
          !(emit ((+ 1 2) 5))
          !(emit (add-atom &self surprise))
          !(count (reify (match &self surprise yes)))""",
          "3, 5", "3, 5", "1, 2, 3, 4", "1, 1, 2", "0", "5, 6",
          "5, (+ 1 2)", "surprise, &self, add-atom", "0")
    data = "((+ 1 2) (add-atom &self surprise))"
    for op in ("superpose", "emit", "reflect"):
        check(binary, f"""
            (Letters {data})
            !(let $xs (match &self (Letters $v) $v) ({op} $xs))
            !((fn xs ({op} xs)) (quote {data}))
            !(let $xs (quote {data}) (case ({op} $xs) (($v (Pair 5 $v)))))
            !(count (reify (match &self surprise yes)))""",
            "(add-atom &self surprise), (+ 1 2)", "(add-atom &self surprise), (+ 1 2)",
            "(Pair 5 (add-atom &self surprise)), (Pair 5 (+ 1 2))", "0")
    for term in ("(amb (zeros) 42)", "(superpose ((zeros) 42))"):
        check(binary, f"""
              (= (zeros) (amb (amb) (zeros)))
              !(let* (($h (search {term})) ($a (take $h 1 80))) (Pair $a (take $h 1 80)))""",
              "(Pair (Page (42) more) (Page () paused))")


def list_term(items):
    result = "nil"
    for item in reversed(items):
        result = f"(cons {item} {result})"
    return result


def splits(binary):
    program = """(= (glue nil $ys) $ys)
    (= (glue (cons $x $xs) $ys) (cons $x (glue $xs $ys)))"""
    for n in range(13):
        values = [i % 3 for i in range(n)]
        pairs = [f"(Join {list_term(values[:i])} {list_term(values[i:])})"
                 for i in range(n + 1)]
        goal = f"(let {list_term(values)} (glue $a $b) (Join $a $b))"
        check(binary, program + f"\n!(take (search {goal}) {n+2} 10000)",
              f"(Page ({' '.join(pairs)}) complete)")
        direct = run(binary, program + f"\n!{goal}")
        if len(direct) != 1 or Counter(direct[0][1:-1].split(", ")) != Counter(pairs):
            raise AssertionError((n, pairs, direct))
    check(binary, """
          (= (grow stop $v) $v)
          (= (grow (s $x) $v) (tick (grow $x $v)))
          !(take (search (let (tick (tick q)) (grow $x $y) (Hit $x $y))) 6 300)""",
          "(Page ((Hit stop (tick (tick q))) (Hit (s stop) (tick q)) (Hit (s (s stop)) q)) complete)")
    # A rewritten head, a waiting primitive or an effect is not a constructor.
    check(binary, "(= (wrap $x) target) (= (f $x) (wrap $x)) !(take (search (let target (f foo) yes)) 2 300)", "(Page (yes) complete)")
    check(binary, "(= (f $x) (Cons (+ $x 1))) !(take (search (let nil (f $y) yes)) 2 300)", "(Page () waiting)")
    check(binary, "(= (f $x) (Cons (add-atom &self foo))) !(take (search (let nil (f $y) yes)) 2 300)",
          "(Page () (fault (Error (add-atom &self foo) ReadOnlyCollection)))")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    binary = parser.parse_args().binary.resolve(strict=True)
    choices(binary)
    splits(binary)
    example = Path(__file__).resolve().parents[2] / "examples/relay/letter_and_handler.metta"
    check(binary, example.read_text(), "(Committed ((News)))", "(Refused stale)", "revalidated",
          "(Published (Pair (Firing dispatch (send (Filed (payload))) (audit)) ()))",
          "(Refused spent)", "((Seal) (News) (Filed (payload)))", "3, 5", "5, (+ 1 2)",
          "(Pair 5 (payload)), (Pair 5 (+ 1 2))", "0", "1")
    print("PASS: choice, held values, post-commit handlers, 13 inverse list sizes and controls")


if __name__ == "__main__":
    main()
