"""What remains after a wait? Inspect data separately from resuming the owner."""
import argparse
from itertools import product
from pathlib import Path
import re

from check_together import run


EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/unfinished_thoughts.metta"


def plain(row):
    return re.sub(r"#\d+", "", row)


def ask(body, x=2):
    return f"""!(let* (($h (search {body})) ($a (take $h 12 500))
                  ($b (work:obligations $h)) ($r (work:input $h $x {x})))
              (Report $a $b $r (take $h 12 500)))"""


def report(view, values, start="", wake=1):
    return f"[(Report (Page ({start}) waiting) ({view}) {wake} (Page ({values}) complete))]"


def residual(steps, goal="(+ $slot0 1)", given=""):
    return f"(Residual (Needs {goal}) (Then {steps}) (Given{given}))"


def check(binary, source, *expected):
    got = run(binary, source)
    if list(map(plain, got)) != list(expected):
        raise AssertionError((source, expected, got))


def examples(binary):
    first = residual("(Bind 3 $slot0) (Apply + (1) ())")
    shared = report(residual("(Remember $slot1) (Apply Pair () ((force $slot1)))"),
                    "(Pair 3 3)", "(Pair 7 7)")
    inert = residual("(Bind $slot1 (Pair $slot1 $slot2 (fire)))", given=" ($slot2 (fire))")
    projection = ('(Residual (Equations (((f (Lam (ctx $slot0 (idx 0) (idx 0)))) (f (Lam (idx 0)))))) '
                  '(Then (Yield (ctx $slot0 left right)) (Apply Pair (left) (done))) (Given))')
    check(binary, EXAMPLE.read_text(),
          report(first, "3", "42"), report(inert, "(Pair 3 (fire) surprise)"),
          report(projection, "(Pair left left done)", wake="(Refined 1 0 0)"), shared)
    # Same observation at the diagonal, a different admissible completion.
    check(binary, EXAMPLE.read_text().replace("(fn i (fn j i))", "(fn i (fn j j))"),
          report(first, "3", "42"), report(inert, "(Pair 3 (fire) surprise)"),
          report(projection, "(Pair left right done)", wake="(Refined 1 0 0)"), shared)


def families(binary):
    # A small independent interpreter for one missing integer. The placement
    # of the surrounding arithmetic is observable even when it commutes.
    pending = []
    total = 0
    for x, left, k, shift, accept, outer in product(range(4), (True, False), (1, 2, 3),
                                                   range(3), (True, False), range(3)):
        expr, numeral = "(+ $x 1)", x + 1
        expr = f"(* {k} {expr})" if left else f"(* {expr} {k})"
        pattern = numeral * k + int(not accept)
        term = f"(+ {outer} (let {pattern} {expr} (+ $x {shift})))"
        args = f"({k}) ()" if left else f"() ({k})"
        view = residual(f"(Apply * {args}) (Bind {pattern} (+ $slot0 {shift})) (Apply + ({outer}) ())")
        values = str(x + shift + outer) if accept else ""
        pending.append((ask(term, x), report(view, values)))
        total += 1
    for i in range(0, total, 24):
        group = pending[i:i+24]
        lines = run(binary, "\n".join(q for q, _ in group))
        for (q, want), got in zip(group, lines, strict=True):
            if plain(got) != want:
                raise AssertionError((q, want, got))
    return total


def boundaries(binary):
    # Allocate the value in the child, then inspect it only after
    # cancellation and a fresh round of allocations in its parent.
    check(binary, """!(let* (($h (search (let $t (Pair (range-atom 1 101) (quote (fire)))
                     (let $r (+ $x 2) (Pair $r $t)))))
         ($_ (take $h 1)) ($v (work:obligations $h)) ($_ (work:cancel $h))
         ($pressure (map-atom (range-atom 0 64) $n (range-atom $n (+ $n 128))))
         (((Residual (Needs (+ $input 2)) (Then (Bind $r (Pair $r $local)))
                     (Given ($local (Pair $xs $tag))))) $v))
     (Snapshot (work:obligations $h) (size-atom $pressure)
               (size-atom $xs) (index-atom $xs 99) $tag))""",
          "[(Snapshot cancelled 64 100 100 (fire))]")
    for op in ("superpose", "emit", "reflect"):
        check(binary, ask(f"({op} $x)", "(quote ((+ 1 2) 5))"),
              report(residual("Reflect", "$slot0"), "5 (+ 1 2)"))
        check(binary, ask(f"(Pair key ({op} $x))", "(quote ((+ 1 2) 5))"),
              report(residual("Reflect (Apply Pair (key) ())", "$slot0"),
                     "(Pair key 5) (Pair key (+ 1 2))"))
    check(binary, ask("(if $x (Right $x) (Left $x))", "True"),
          report(residual("(Test (Right $slot0) (Left $slot0))", "$slot0"), "(Right True)"))
    # A copy is locally refinable, but it does not name a live input.
    check(binary, """!(let* (($h (search (let 3 (+ $x 1) (+ $x 5)))) ($_ (take $h 1))
   ($v (work:obligations $h))
   (((Residual (Needs (+ $a 1)) (Then (Bind 3 (+ $a 5))) (Given))) $v)
   ($n (work:input $h $a 9)) ($bad (work:refine $h (quote (($a 2)))))
   ($_ (unify $a 100)) ($m (work:input $h $x 2)))
 (Checked $v $n $bad $m (take $h 1)))""",
          "[(Checked ((Residual (Needs (+ 100 1)) (Then (Bind 3 (+ 100 5))) (Given))) "
          "0 outside-scope 1 (Page (7) complete))]")
    check(binary, """!(let* (($h (search (let $t (quote (fire)) (let $u (+ $x 1) (Pair $t $u))))) ($_ (take $h 1))
   ($v (work:obligations $h)) ($_ (work:cancel $h))) (Checked $v (work:obligations $h)))""",
          "[(Checked ((Residual (Needs (+ $slot0 1)) (Then (Bind $slot1 (Pair $slot2 $slot1))) "
          "(Given ($slot2 (fire))))) cancelled)]")
    check(binary, """!(let* (($h (search (let $x (+ $x 1) (Pair $x (let $x (+ $x 3) $x))))) ($_ (take $h 1))
   ($v (work:obligations $h))
   (((Residual (Needs (+ $a 1)) (Then (Bind $b (Pair $b (let $c (+ $b 3) $c)))) (Given))) $v)
   ($_ (unify $a A)) ($_ (unify $b B)) ($_ (unify $c C)) ($_ (work:input $h $x 2)))
 (Checked $v (take $h 1)))""",
          "[(Checked ((Residual (Needs (+ A 1)) (Then (Bind B (Pair B (let C (+ B 3) C)))) "
          "(Given))) (Page ((Pair 3 6)) complete))]")
    duplicates, = run(binary, """!(let* (($h (search (amb (let 3 (+ $x 1) (+ $x 5)) (let 3 (+ $x 1) (+ $x 5))))) ($_ (take $h 8))
   ($v (work:obligations $h)) ($r (work:input $h $x 2))) (Checked $v $r (take $h 8)))""")
    ids = re.findall(r"\$slot0#(\d+)", duplicates)
    row = residual("(Bind 3 (+ $slot0 5))")
    if (len(ids) != 4 or ids[0] != ids[1] or ids[2] != ids[3] or ids[0] == ids[2] or
            plain(duplicates) != f"[(Checked ({row} {row}) 2 (Page (7 7) complete))]"):
        raise AssertionError(duplicates)

    for value in ("&self", "(reify (amb 1 2))"):
        check(binary, f"""!(let* (($h (search (let $v {value}
                                        (let $n (+ $x 1) (Pair $v $n)))))
                                   ($_ (take $h 1))) (work:obligations $h))""",
              "[(Protected)]")
    check(binary, ask("(if (== (+ $x 1) 3) green red)"),
          report(residual("(Apply == () (3)) (Test green red)"), "green"))
    check(binary, ask("(Pair (quote (fire)) (+ $x 1) (amb $x 9))"),
          report(residual("(Apply Pair ((fire)) ((amb $slot0 9)))"),
                 "(Pair (fire) 3 2) (Pair (fire) 3 9)"))

    # A and B may point to the same interned atom; they are two slots.
    # Force growth and lookup in the environment with a wide frame.
    for width in (2, 9, 40):
        names = " ".join(f"$a{i}" for i in range(width))
        slots = " ".join(f"$slot{i+1}" for i in range(width))
        data = " ".join(["red"] * width)
        given = "".join(f" ($slot{i+1} red)" for i in range(width))
        check(binary, f"(= (read {names} $x) (let 3 (+ $x 1) (Row {names} $a0)))\n"
              + ask(f"(read {data} $x)"),
              report(residual(f"(Bind 3 (Row {slots} $slot1))", given=given),
                     f"(Row {data} red)"))


def sharing(binary):
    check(binary, """!(let* (($h (search (delay $d (amb (+ $x 1) 7) (Pair (force $d) (force $d)))))
   ($p (take $h 10)) ($v (work:obligations $h))
   (((Residual (Needs (+ $input 1)) (Then (Remember $cell) (Apply Pair () ((force $cell)))) (Given))) $v)
   ($n (work:input $h $cell 7)) ($_ (unify $cell paper))
   ($t (take (search (force $cell)) 1)) ($r (work:input $h $x 2)))
 (Checked $p $v $n $t $r (take $h 10)))""",
          "[(Checked (Page ((Pair 7 7)) waiting) ((Residual (Needs (+ $slot0 1)) "
          "(Then (Remember paper) (Apply Pair () ((force paper)))) (Given))) 0 "
          "(Page () (fault (Error paper ExpectedNeedInCurrentBranch))) 1 (Page ((Pair 3 3)) complete))]")
    check(binary, ask("(delay $d (+ $x 1) (let $alias $d (Triple (force $alias) (force $d) (force $alias))))"),
          report(residual("(Remember $slot1) (Apply Triple () ((force $slot1) (force $slot1)))"),
                 "(Triple 3 3 3)"))
    check(binary, ask("(delay $d (+ $x 1) (delay $e (Pair (force $d) (force $d)) (Pair (force $e) (force $e))))"),
          report(residual("(Remember $slot1) (Apply Pair () ((force $slot1))) "
                          "(Remember $slot2) (Apply Pair () ((force $slot2)))"),
                 "(Pair (Pair 3 3) (Pair 3 3))"))
    # Equal origin, different allocation. No name for a pending store
    # should be used for a cell whose evaluation has not even started.
    check(binary, ask("(delay $d (+ $x 1) (delay $e (+ $x 1) (Triple (force $d) (force $e) (force $d))))"),
          report("Protected", "(Triple 3 3 3)"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    examples(binary)
    boundaries(binary)
    sharing(binary)
    print(f"PASS: residuals, both projections and {families(binary)} conditional contexts")


if __name__ == "__main__":
    main()
