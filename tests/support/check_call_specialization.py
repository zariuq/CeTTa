#!/usr/bin/env python3
"""Check scoped result summaries against ordinary, unprepared calls."""

import os
from pathlib import Path
import subprocess
import sys


ROWS = """!(bind! &rows (new-space))
!(add-atom &rows (col 1))
!(add-atom &rows (col 3))
!(add-atom &rows (col 4))
"""
VISIT = """(= (visit) (match &rows (col $v)
   (case (eligible $v) ((True (+ $v 1)) (True 100) (False 0)))))
!(visit)
"""
SIMPLE = "(= (eligible $x) (> $x 2))\n"
NESTED = "(= (eligible $x) (inner $x))\n(= (inner $v) (> $v 2))\n"
RECURSIVE = """(= (eligible $x) (even-n $x))
(= (even-n $x) (if (== $x 0) True (odd-n (- $x 1))))
(= (odd-n $x) (if (== $x 0) False (even-n (- $x 1))))
"""
RECURSIVE_CASE = """(= (eligible $x) (even-n $x))
(= (even-n $x) (case (== $x 0) ((True True) (False (odd-n (- $x 1))))))
(= (odd-n $x) (case (== $x 0) ((True False) (False (even-n (- $x 1))))))
"""
LIVE = ROWS + NESTED + VISIT + """!(visit)
(= (unrelated) idle)
!(visit)
!(add-atom &rows (col 5))
!(visit)
(= (inner 3) True)
!(visit)
!(remove-atom &self (= (inner 3) True))
!(visit)
"""

# Equal call syntax can still expose new scopes, choices, writes or reads.
REPEATED = """(= (fresh) $v)
(= (token $x) (let $t (fresh) (Item $x $t $t)))
!(let* (((Item $key $a $b) (token A)) ((Item $other $c $d) (token A))
        ($a first-value) ($c second-value)) (distinct $key $other $a $b $c $d))
(= (branch $x) (superpose ((f $x) (f $x) (g $x))))
!(let* (($a (branch A)) ($b (branch A))) (two $a $b))
!(bind! &seen (new-space))
(= (marker $x) (let $_ (add-atom &seen (seen $x)) (f $x)))
(= (apply-to $fn $x) ($fn $x))
!(let* (($a (apply-to marker A)) ($b (apply-to marker A))) (two $a $b))
!(collapse (match &seen (seen $x) $x))
!(bind! &rows (new-space))
(= (fetch $x) (collapse (match &rows (row $x $v) $v)))
!(fetch A)
!(add-atom &rows (row A foo))
!(fetch A)
!(add-atom &rows (row A foo))
!(fetch A)
!(remove-atom &rows (row A foo))
!(fetch A)
"""
# An entry in a lexical environment is constructed as ($name $v).
# Adding an equation for the name makes that construction effectful.
SHADOW = """!(bind! &events (new-space))
(= (fresh) $x)
(= (open-binding $name)
   (let $v (fresh)
     (let $env (cons-atom ($name $v) ())
       (let (($a $b) $tail) ((car-atom $env) (cdr-atom $env))
         (if (== $a $name) (renamed $b $v) (kept $name))))))
(= (twice) (let* (($a (open-binding x)) ($b (open-binding x))) (pair $a $b)))
(= (check-scope)
   (let* (((pair (renamed $a $b) (renamed $c $d)) (twice))
          ($a left) ($c right)) (scope $b $d)))
!(check-scope)
(= (x $arg) (let $_ (add-atom &events (invoked)) (seen $arg)))
!(twice)
!(collapse (match &events (invoked) yes))
!(remove-atom &self (= (x $arg) (let $_ (add-atom &events (invoked)) (seen $arg))))
!(check-scope)
!(collapse (match &events (invoked) yes))
"""

# Contracting the repeated fact check must leave the two independent
# reads intact. One duplicate gives four paths, and an open row or a
# wildcard gives nine. A second receiver can change independently.
REPEATED_LEG = """!(bind! &rows (new-space))
!(bind! &other (new-space))
!(add-atom &rows (pair 3 4))
!(add-atom &rows (fact 3))
!(add-atom &other (fact 5))
(= (visit) (match &rows (, (pair $key $n) (fact $key) (fact $key)) (+ $n 1)))
!(visit)
!(visit)
!(add-atom &rows (fact 3))
!(visit)
!(add-atom &rows (fact $free))
!(visit)
!(remove-atom &rows (fact $free))
!(visit)
!(add-atom &rows ($r 3))
!(visit)
!(remove-atom &rows ($r 3))
!(visit)
(= (also) (match &other (fact $val) (+ $val 10)))
(= (either) (superpose ((visit) (also))))
!(either)
!(either)
!(add-atom &other (fact 7))
!(either)
!(add-atom &other ($h 9))
!(either)
!(remove-atom &other ($h 9))
!(either)
"""
SCALAR_CALL = """!(bind! &rows (new-space))
!(add-atom &rows (fact 2))
!(add-atom &rows (fact 3))
(= (choice $n) (match &rows (fact $x) (+ $n $x)))
!(choice 1)
!(choice 1)
!(choice 2)
!(choice 2)
!(choice (+ 2 3))
!(choice 1)
(= (choice 1) 99)
!(choice 1)
!(choice 1)
!(choice 2)
!(remove-atom &self (= (choice 1) 99))
!(choice 1)
!(choice 1)
"""

# A row added after warmup can itself supply code. Its write must
# execute once for every occurrence delivered to the consumer.
LIVE_WRITE = """!(bind! &rows (new-space))
!(bind! &seen (new-space))
(= (put $v) (let $_ (add-atom &seen (seen $v)) $v))
(= (visit) (match &rows (row $x) (let $y $x $y)))
!(add-atom &rows (row 2))
!(visit)
!(visit)
!(add-atom &rows (row (put 3)))
!(visit)
!(add-atom &rows (row (put 3)))
!(visit)
!(collapse (match &seen (seen $x) $x))
"""


def execute(binary, profile, source, flags, fuel=None):
    cmd = [binary, "--lang", *profile]
    if fuel is not None:
        cmd += ["--fuel", str(fuel)]
    r = subprocess.run(cmd + ["-e", source], text=True, capture_output=True,
                       env=dict(os.environ, **flags), timeout=30)
    return r.returncode, r.stdout, r.stderr


def live_guards(binary, profile, compare):
    def verify(label, src, groups):
        output = compare(label, src)
        direct = execute(binary, profile, src, {"CETTA_HE_LIVE_QUERY_REFERENCE": "1"})
        if direct != (0, output, ""):
            raise AssertionError((label, profile, "live reference", direct))
        expected = "".join(str(row) + "\n" for row in groups)
        if output.replace("[()]\n", "") != expected:
            raise AssertionError((label, profile, output, expected))

    four = [5] * 4
    nine = [5] * 9
    verify("live conjunction", REPEATED_LEG, [
        [5], [5], four, nine, four, nine, four, four + [15], four + [15],
        four + [15, 17], four + [15, 17, 19], four + [15, 17]])
    values = [3, 4]
    verify("live scalar calls", SCALAR_CALL, [
        values, values, [4, 5], [4, 5], [7, 8], values,
        values + [99], values + [99], [4, 5], values, values])
    verify("callable receiver rows", LIVE_WRITE,
           [[2], [2], [2, 3], [2, 3, 3], "[(3 3 3)]"])
    # An unrecorded final leg would make rechecking unsound.
    for width in (4, 5):
        rows = "".join(f"!(add-atom &rows (f{i} 1))\n" for i in range(width))
        uses = " ".join(f"(f{i} $x)" for i in range(width))
        source = ("!(bind! &rows (new-space))\n" + rows +
                  f"(= (visit) (match &rows (, {uses}) (+ $x 10)))\n!(visit)\n!(visit)\n")
        verify("live footprint", source, [[11], [11]])


def main():
    binary = Path(sys.argv[1]).resolve()
    ref = dict(CETTA_HE_SHARED_EXECUTION="0", CETTA_OPEN_EQUATIONS_REFERENCE="1",
               CETTA_PREPARED_PURE_REFERENCE="1")
    stress = dict(CETTA_OEM_COLLECT_STRESS="1", CETTA_PETTA_COLLECT_STRESS="1")
    total = 0
    for profile in (["he"], ["he", "--profile", "he-dtt"], ["petta"]):
        def compare(label, source, fuel=None):
            nonlocal total
            oracle = execute(binary, profile, source, ref, fuel)
            if label == "open row" and profile[0] == "petta":
                # PeTTa raises on comparison of an uninstantiated variable.
                if oracle[0] != 2 or "instantiation_error" not in oracle[2]:
                    raise AssertionError((label, profile, oracle))
            elif oracle[0] and fuel is None:
                raise AssertionError((label, profile, oracle))
            for flags in (stress, {}):
                actual = execute(binary, profile, source, flags, fuel)
                if actual != oracle:
                    raise AssertionError((label, profile, flags, fuel, oracle, actual))
                total += 1
            return actual[1]

        def answers(groups):
            if profile[0] == "he":
                return "".join(str(row) + "\n" for row in groups)
            return "".join(f"{n}\n" for row in groups for n in row)

        for name, defs in (
            ("single", SIMPLE), ("nested", NESTED),
            ("let", "(= (eligible $x) (let $y $x (> $y 2)))\n"),
            ("let*", "(= (eligible $x) (let* (($y $x) ($z 2)) (> $y $z)))\n"),
            ("recursive-if", RECURSIVE), ("recursive-case", RECURSIVE_CASE),
        ):
            output = compare(name, ROWS + defs + VISIT)
            expected = [[0, 0, 5]] if name.startswith("recursive") else [[0, 4, 5]]
            if not output.endswith(answers(expected)):
                raise AssertionError((profile, name, output))

        # Declarations the query never calls change none of its answers,
        # forward references included.
        unused = "".join(f"(= (unused-{i} $x) (inner $x))\n" for i in range(32))
        base = ROWS + NESTED + VISIT
        small = compare("direct demand", base)
        large = compare("extra declarations", unused + base)
        eager = execute(binary, profile, unused + base,
                        {"CETTA_EQUATION_PREPARATION_REFERENCE": "1"})
        if small != large or eager != (0, large, ""):
            raise AssertionError((profile, "declaration scope", small, large, eager))

        output = compare("live", LIVE)
        short, full = [0, 4, 5], [0, 4, 5, 6]
        rows = output.replace("[()]\n", "").replace("true\n", "")
        if rows != answers([short, short, short, full, [0, 4, 4, 5, 6], full]):
            raise AssertionError((profile, "edit", rows))
        if profile[0] == "he":
            # A publication between two visits, unrelated or a second answer.
            prefix = ROWS + NESTED + VISIT
            for edit in ("(= (other) idle)", "!(add-atom &rows (col 5))", "(= (inner 3) True)"):
                compare("publication", prefix + edit + "\n!(visit)")

        # A failed call with a complex operand must not poison later calls.
        compare("argument", SIMPLE + "!(eligible (abs-math -2))\n" + ROWS + VISIT)
        compare("missing", ROWS + "(= (eligible $x) (inner $x))\n" + VISIT +
                "(= (inner $x) (> $x 2))\n!(visit)\n")
        # Change the receiver while keeping the consumer and helper stable.
        compare("wildcard row", ROWS + NESTED + VISIT + """
!(add-atom &rows ($rel 7))
!(visit)
!(remove-atom &rows ($rel 7))
!(visit)
""")
        compare("open row", ROWS + NESTED + VISIT + """
!(add-atom &rows (col $open))
!(visit)
""")
        compare("typed edit", ROWS + NESTED + VISIT + """
!(add-atom &self (: inner (-> Number Bool)))
!(visit)
!(remove-atom &self (: inner (-> Number Bool)))
!(visit)
""")
        compare("open return", ROWS + NESTED + VISIT + """
!(add-atom &self (= (inner 3) $free))
!(visit)
!(remove-atom &self (= (inner 3) $free))
!(visit)
""")
        compare("alias modes", ROWS + """
(= (both $x $y) (== $x $y))
(= (same) (match &rows (col $v) (case (both $v $v) ((True 1) (False 0)))))
(= (cross) (match &rows (, (col $v) (col $w))
    (case (both $v $w) ((True 1) (False 0)))))
!(same)
!(cross)
!(same)
""")
        compare("effects", ROWS + """(= (eligible $x)
            (let $_ (add-atom &self (seen $x)) (> $x 2)))\n""" +
                VISIT + "!(collapse (match &self (seen $n) $n))")
        compare("multiple", ROWS + "(= (eligible $x) (superpose (True True False)))\n" + VISIT)
        compare("empty", ROWS + "(= (eligible $x) (empty))\n" + VISIT)
        compare("branch binding", ROWS + SIMPLE + VISIT.replace("(True 100) (False 0)", "($a $a)"))
        # Independently enumerate the product. Sharing a choice would
        # silently lose six rows even if all three outcomes looked right.
        repeated = compare("independent firings", REPEATED)
        choices = ("f", "f", "g")
        product = [f"(two ({x} A) ({y} A))" for x in choices for y in choices]
        expected = ["(distinct A A first-value first-value second-value second-value)"]
        he = profile[0] == "he"
        expected += [", ".join(product), "()"] if he else product
        expected += ["(two (f A) (f A))", "(A A)"]
        if he:
            expected += ["()"]  # bind! of the receiver
        update = "()" if he else "true"
        # HE removes the first matching row. PeTTa removes both.
        expected += ["()", update, "(foo)", update, "(foo foo)", update,
                     "(foo)" if he else "()"]
        if he:
            expected = [f"[{row}]" for row in expected]
        if repeated.splitlines() != expected:
            raise AssertionError((profile, "independent firings", repeated, expected))

        shadow = compare("computed head changes meaning", SHADOW)
        expected = ["(scope left right)", "(pair (kept x) (kept x))", "(yes yes)",
                    update, "(scope left right)", "(yes yes)"]
        if he:
            expected = ["[()]"] + [f"[{row}]" for row in expected]
        if shadow.splitlines() != expected:
            raise AssertionError((profile, "computed head", shadow, expected))

        if he:
            live_guards(binary, profile, compare)

        for fuel in (1, 4, 12, 100):
            compare("fuel", ROWS + SIMPLE + VISIT, fuel)
    print(f"PASS: {total} helper, recursion, dependency edit and fallback observations")


if __name__ == "__main__":
    main()
