#!/usr/bin/env python3
"""What a function is handed stays data, also beside a function it is handed.

The programs define functions that take a function and a value, use the value in functions
written in their bodies, and hand both on.  The values name (boom) and none of the programs
evaluates one, so each program must print the same whether boom has an equation or not."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

LIBRARY = """(= (inc $x) (+ 1 $x))
(= (pairup $x $y) (pr $x $y))
(= (wrap $x) (w $x))
(= (const $x $y) $x)
"""
BOOM = "(= (boom) (let $_ (println! BOOM) bang))\n"
FUNCTIONS = ["inc", "wrap", "(|-> ($a) (+ 1 $a))", "(|-> ($a) (w2 $a))", "(pairup 7)", "(const 5)", "(|-> ($a) (pr $a $a))"]
VALUES = ["(quote (boom))", "(quote (w (boom)))", "(quote ((boom) (boom)))", "(quote (pr (boom) 1))"]
WRITTEN = [
    "((|-> ($z) (pr $z INNER)) 1)",
    "((|-> ($z $w) (pr3 $z $w INNER)) 1 2)",
    "((|-> () (only INNER)))",
    "(let $g (|-> ($z) (pr $z INNER)) ($g 3))",
    "(((|-> ($z) (|-> ($q) (pr3 $z $q INNER))) 1) 2)",
    "(map-atom (1 2) $m ((|-> ($z) (pr $z INNER)) $m))",
    "(collapse ((|-> ($z) (pr $z INNER)) (superpose (1 2))))",
    "(foldl-atom (1 2) 0 $x $m (pr3 $x $m INNER))",
]
SHAPES = [
    "(pr ONE TWO)",
    "(let $u ONE (pr $u TWO))",
    "(let* (($u ONE) ($t TWO)) (pr $u $t))",
    "(if (> 2 1) ONE TWO)",
    "(progn ONE TWO)",
    "(case ONE (($c (got $c TWO))))",
]


def body(choose):
    """An expression over $f, a function, and $l, a value."""
    data = choose.choice(["$l", "(k $l)", "$l"])
    written = lambda inner: choose.choice(WRITTEN).replace("INNER", inner)
    parts = [written(data), "($f 1)", written("$l"), data, f"(if (== 1 1) {written(data)} no)",
             "((|-> ($z) ($f $z)) 4)", "(map-atom (1 2) $m ($f $m))"]
    # In one function the same name is one variable, so each part has its own.
    one, two = (re.sub(r"\$([a-z])\b", lambda name: name.group() if name.group(1) in "fl" else name.group() + number,
                       choose.choice(parts)) for number in "12")
    return choose.choice(SHAPES).replace("ONE", one).replace("TWO", two)


def program(choose):
    lines, defined = [LIBRARY], []
    for number in range(4):
        parameters = choose.choice(["$f $l", "$l $f"])
        if defined and choose.random() < 0.3:
            other, order = choose.choice(defined)
            code = f"(let $u ($f 1) (pr $u ({other} {order})))"
        else:
            code = body(choose)
        lines.append(f"(= (h{number} {parameters}) {code})")
        defined.append((f"h{number}", parameters))
    for name, parameters in defined:
        for _ in range(3):
            function, value = choose.choice(FUNCTIONS), choose.choice(VALUES)
            call = f"({name} {parameters})".replace("$f", function)
            asked = f"(println! (q{len(lines)} {{}}))"
            if choose.random() < 0.5:
                lines.append("!" + asked.format(call.replace("$l", value)))
            else:
                lines.append(f"!(let $l {value} {asked.format(call)})")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("cetta")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--programs", type=int, default=60)
    parser.add_argument("--jobs", type=int, default=int(
        os.environ.get("CETTA_SUITE_FIXTURE_JOBS") or min(4, os.cpu_count() or 1)))
    parser.add_argument("--keep", help="a folder for the programs")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="cetta-data-", dir=os.environ.get("TMPDIR")) as folder:
        folder = Path(options.keep or folder)
        folder.mkdir(exist_ok=True)

        def lines(number, defined):
            text = program(random.Random(f"{options.seed}/{number}"))
            path = folder / f"{options.seed}-{number}-{'boom' if defined else 'data'}.metta"
            path.write_text((BOOM if defined else "") + text)
            done = subprocess.run([options.cetta, "--lang", "petta", "--no-results", str(path)], stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
            return re.sub(r"\$[\w.\-#]+", "$", done.stdout).splitlines(), text

        def differs(number):
            (alone, text), (beside, _) = lines(number, False), lines(number, True)
            if len(alone) != 12:
                return f"program {number} gives {len(alone)} lines: {alone}"
            wrong = [pair for pair in zip(alone, beside) if pair[0] != pair[1]]
            if alone == beside:
                return None
            name = re.match(r"\(q(\d+) ", wrong[0][0]) if wrong else None
            return f"program {number} of seed {options.seed}: {wrong[0] if wrong else (alone, beside)}\n{text}"

        with ThreadPoolExecutor(options.jobs) as pool:
            reports = [report for report in pool.map(differs, range(options.programs)) if report]
    for report in reports[:2]:
        print(f"FAIL: {report}", file=sys.stderr)
    if reports:
        sys.exit(f"{len(reports)} of {options.programs} programs run what they were handed")
    print(f"PASS: what a function is handed stays data beside a function it is handed ({options.programs} programs)")


if __name__ == "__main__":
    main()
