#!/usr/bin/env python3
"""Questions in many sizes: a right one, and one that is wrong in its last part.

A table that ends somewhere, or a walk that stops somewhere, must not decide a
question. Each function below makes programs of one kind of size: how many
premises an inference has, how many variables and arguments, how many binders
stand around a place, how many assumptions, how deep and how wide the terms are,
and so on. The sizes are those around powers of two. The right question has to be
answered, and the wrong one, which differs from it only where a walk comes last,
has to be refused. Each program is asked in a session as usual, and with
CETTA_CHECK=tcalc.shortcuts=reference, where every step is looked at by itself.

usage: check_question_sizes.py RUNNER [KIND ...]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled."""
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from fixture_jobs import fixture_jobs

SIZES = (1, 2, 31, 32, 33, 63, 64, 65, 128, 129, 255, 256, 257, 1025, 4097, 65537)
SECONDS = 600
KINDS = {}
HEAD = '(budget 100000000) (step one) (native-binder lam)\n(result-sort "a" "P") (result-sort "b" "P")\n'
A, B = '("a")', '("b")'


def kind(top, low=1):
    def add(make):
        KINDS[make.__name__] = (make, low, top)
        return make
    return add


def judgment(name, *sorts, outputs=0):
    places = [str(i) for i in range(len(sorts))]
    inputs = len(sorts) - outputs
    return (f'(mode {name} (in {" ".join(places[:inputs])}) (out {" ".join(places[inputs:])}) (sorts {" ".join(sorts)}))'
            f' (family {name} {name})\n')


def variables(sort, *names):
    return '(' + ' '.join(f'(${name} {sort})' for name in names) + ')'


def constructor(name, sort, *parts):
    """a part (A, B) binds an A in a B"""
    text = f'(result-sort "{name}" {sort})'
    for i, part in enumerate(parts):
        text += (f' (congruence "{name}" {i} (Arrow {part[0]} {part[1]}) (body {part[0]}))' if isinstance(part, tuple)
                 else f' (congruence "{name}" {i} {part})')
    return text + '\n'


def nested(n, inside, wrap):
    for i in reversed(range(n)):
        inside = wrap(i, inside)
    return inside


def all_but_the_last(n):
    return [A] * (n - 1) + [B]


# ---- Inferences.

@kind(1025)
def premises(n):
    program = ''.join(judgment(f'p{i}', '"P"') + f'(infer p{i}-a --- (p{i} {A})) ' for i in range(n))
    program += ''.join(f'(infer p{i}-b --- (p{i} {B})) ' for i in range(n - 1))
    asked = ' '.join(f'(p{i} $x)' for i in range(n))
    return program + judgment('ok', '"P"') + f'(infer ok {variables(chr(34) + "P" + chr(34), "x")} {asked} --- (ok $x))', f'(ok {A})', f'(ok {B})'


@kind(1025)
def variables_of_an_inference(n):
    names = [f'x{i}' for i in range(n)]
    program = constructor('T', '"S"', *['"P"'] * n) + judgment('good', '"P"') + f'(infer good --- (good {A}))\n'
    program += judgment('ok', '"S"')
    asked = ' '.join(f'(good ${name})' for name in names)
    shown = ' '.join(f'${name}' for name in names)
    program += f'(infer ok {variables(chr(34) + "P" + chr(34), *names)} {asked} --- (ok ("T" {shown})))'
    return program, f'(ok ("T" {" ".join([A] * n)}))', f'(ok ("T" {" ".join(all_but_the_last(n))}))'


@kind(257)
def arguments_of_a_judgment(n):
    program = judgment('ok', *['"P"'] * n) + f'(infer ok {variables(chr(34) + "P" + chr(34), "x")} --- (ok {" ".join(["$x"] * n)}))'
    if n == 1:
        program = judgment('ok', '"P"') + f'(infer ok --- (ok {A}))'
    return program, f'(ok {" ".join([A] * n)})', f'(ok {" ".join(all_but_the_last(n))})'


@kind(257)
def answers_in_many_places(n):
    program = judgment('gives', *['"P"'] * (n + 1), outputs=n) + f'(infer gives --- (gives {" ".join([A] * (n + 1))}))\n'
    program += judgment('ok', '"P"')
    names = [f'x{i}' for i in range(n)]
    program += (f'(infer ok {variables(chr(34) + "P" + chr(34), "y", *names)} (gives {A} {" ".join("$" + x for x in names)}) '
                f'(check (= $x{n - 1} $y)) --- (ok $y))')
    return program, f'(ok {A})', f'(ok {B})'


@kind(65537)
def inferences_of_a_judgment(n):
    program = ''.join(f'(result-sort "c{i}" "P") ' for i in range(n + 1)) + judgment('ok', '"P"')
    return program + ''.join(f'(infer c{i} --- (ok ("c{i}")))\n' for i in range(n)), f'(ok ("c{n - 1}"))', f'(ok ("c{n}"))'


@kind(4097)
def judgments_that_ask_the_next(n):
    program = ''.join(judgment(f'p{i}', '"P"') for i in range(n + 1))
    program += ''.join(f'(infer p{i} {variables(chr(34) + "P" + chr(34), "x")} (p{i + 1} $x) --- (p{i} $x))\n' for i in range(n))
    program += f'(infer last --- (p{n} {A}))\n'
    return program + judgment('ok', '"P"') + f'(infer ok {variables(chr(34) + "P" + chr(34), "x")} (p0 $x) --- (ok $x))', f'(ok {A})', f'(ok {B})'


@kind(1025)
def judgments_in_a_circle(n):
    """The last one asks the first again, and that is no reason."""
    program = ''.join(judgment(f'p{i}', '"P"') for i in range(n))
    program += ''.join(f'(infer p{i} {variables(chr(34) + "P" + chr(34), "x")} (p{(i + 1) % n} $x) --- (p{i} $x))\n' for i in range(n))
    program += f'(infer out --- (p{n - 1} {A}))\n'
    return program + judgment('ok', '"P"') + f'(infer ok {variables(chr(34) + "P" + chr(34), "x")} (p0 $x) --- (ok $x))', f'(ok {A})', f'(ok {B})'


@kind(4097)
def steps_of_a_derivation(n):
    program = constructor('S', '"N"', '"N"') + constructor('Z', '"N"') + constructor('W', '"N"') + judgment('ok', '"N"')
    program += f'(infer zero --- (ok ("Z"))) (infer next {variables(chr(34) + "N" + chr(34), "x")} (ok $x) --- (ok ("S" $x)))'
    return program, *(f'(ok {nested(n, end, lambda i, inside: "(" + chr(34) + "S" + chr(34) + " " + inside + ")")})' for end in ('("Z")', '("W")'))


@kind(1025)
def answers_of_a_question(n):
    """The last answer is the one that is wanted."""
    program = ''.join(f'(result-sort "c{i}" "P") ' for i in range(n + 1)) + judgment('has', '"P"', '"P"', outputs=1) + judgment('ok', '"P"')
    program += ''.join(f'(infer has{i} --- (has {A} ("c{i}")))\n' for i in range(n))
    program += f'(infer ok {variables(chr(34) + "P" + chr(34), "x", "y")} (has {A} $y) (check (= $x $y)) --- (ok $x))'
    return program, f'(ok ("c{n - 1}"))', f'(ok ("c{n}"))'


@kind(1025)
def absences(n):
    """What is not there has to be looked for to the end."""
    program = ''.join(f'(result-sort "c{i}" "P") ' for i in range(n + 1)) + judgment('has', '"P"') + judgment('ok', '"P"')
    program += ''.join(f'(infer has{i} --- (has ("c{i}")))\n' for i in range(n))
    return program + f'(infer ok {variables(chr(34) + "P" + chr(34), "x")} (absent (has $x)) --- (ok $x))', f'(ok ("c{n}"))', f'(ok ("c{n - 1}"))'


# ---- Binders and assumptions.

LAMBDA = (constructor('L', '"E"', ('"E"', '"E"')) + constructor('c', '"E"') + judgment('known', '"E"') + judgment('ok', '"E"')
          + '(infer known (($x "E")) (known $x) --- (ok $x))\n'
          + '(infer under (($f (Arrow "E" "E"))) (fresh ($x "E") (with (known $x) (ok (@apply $f $x)))) --- (ok ("L" $f)))\n')


@kind(4097)
def assumptions(n):
    """The oldest assumption, below n binders, and a constant that is none."""
    return LAMBDA, *(f'(ok {nested(n, end, lambda i, inside: f"({chr(34)}L{chr(34)} (x{i}. {inside}))")})' for end in ('x0', '("c")'))


@kind(257)
def binders_of_a_function(n):
    """Two functions of n arguments: the same, and one that gives another argument."""
    names = [f'x{i}' for i in range(n)]
    sort = nested(n, '"P"', lambda i, inside: f'(Arrow "P" {inside})')
    def function(body): return nested(n, body, lambda i, inside: f'(x{i}. {inside})')
    program = judgment('ok', sort, sort)
    pattern = function(f'(@apply $f {" ".join(names)})')
    program += f'(infer ok (($f {sort})) --- (ok {pattern} {pattern}))'
    return program, f'(ok {function("x0")} {function("x0")})', f'(ok {function("x0")} {function(names[-1] if n > 1 else A)})'


@kind(129)
def fresh_names_of_a_premise(n):
    names = [f'x{i}' for i in range(n)]
    sort = nested(n, '"P"', lambda i, inside: f'(Arrow "P" {inside})')
    applied = f'(@apply $f {" ".join("$" + x for x in names)})'
    program = judgment('good', '"P"') + f'(infer good --- (good {A}))\n' + judgment('ok', sort)
    program += f'(infer ok (($f {sort})) {nested(n, f"(good {applied})", lambda i, inside: f"(fresh ($x{i} {chr(34)}P{chr(34)}) {inside})")} --- (ok $f))'
    def function(body): return nested(n, body, lambda i, inside: f'(x{i}. {inside})')
    return program, f'(ok {function(A)})', f'(ok {function(names[-1])})'


# ---- Terms.

SAME = judgment('ok', '"T"', '"T"') + '(infer same (($x "T")) --- (ok $x $x))\n'


def same_and_other(term, last, other):
    return f'(ok {term(last)} {term(last)})', f'(ok {term(last)} {term(other)})'


@kind(65537)
def depth_of_a_term(n):
    def term(end): return '("S" ' * n + end + ')' * n
    return constructor('S', '"T"', '"T"') + constructor('Z', '"T"') + constructor('W', '"T"') + SAME, *same_and_other(term, '("Z")', '("W")')


@kind(4097)
def width_of_a_term(n):
    def term(end): return f'("W" {" ".join([A] * (n - 1) + [end])})'
    return constructor('W', '"T"', *['"P"'] * n) + SAME, *same_and_other(term, A, B)


@kind(4097)
def binders_in_a_term(n):
    """The oldest variable, and the one after it."""
    def term(end): return nested(n + 1, end, lambda i, inside: f'("L" (x{i}. {inside}))')
    return constructor('L', '"T"', ('"T"', '"T"')) + SAME, *same_and_other(term, 'x0', 'x1')


@kind(65537)
def length_of_a_text(n):
    return '(object-signature (String "T"))\n' + SAME, *same_and_other(lambda end: '"' + 't' * (n - 1) + end + '"', 'a', 'b')


@kind(1025, 2)
def members_of_a_bag(n):
    """In the other order it is the same bag, with another member it is not."""
    program = ''.join(f'(result-sort "c{i}" "P") ' for i in range(n + 1))
    program += '\n(result-sort "Bag" "T") (collection "Bag" bag (rest (HashBag "P")) (sort "T"))\n' + SAME
    def bag(numbers): return f'("Bag" {" ".join(f"({chr(34)}c{i}{chr(34)})" for i in numbers)})'
    return program, f'(ok {bag(range(n))} {bag(reversed(range(n)))})', f'(ok {bag(range(n))} {bag(range(1, n + 1))})'


def run(runner, place, name, size, reference):
    program, right, wrong = KINDS[name][0](size)
    folder = Path(place) / f'{name}-{size}-{int(reference)}'
    folder.mkdir()
    (folder / 'program').write_text(HEAD + program + '\n')
    (folder / 'questions').write_text(f'(query {right[1:]}\n(query {wrong[1:]}\n')
    environment = {**os.environ, 'CETTA_CHECK': 'tcalc.shortcuts=reference'} if reference else os.environ
    try:
        done = subprocess.run([runner, folder / 'program', folder / 'questions'], text=True, capture_output=True,
                              timeout=SECONDS, env=environment)
    except subprocess.TimeoutExpired:
        return 'no end'
    said = [line for line in done.stdout.splitlines() if line.startswith('(queried ')]
    if said == ['(queried ok answered)', '(queried ok refused)']:
        return None
    return f'status {done.returncode}, {" ".join(said)[:200] or done.stdout.strip()[:200]} {done.stderr.strip()[:200]}'


def main():
    runner, chosen = os.path.abspath(sys.argv[1]), sys.argv[2:] or list(KINDS)
    jobs = [(name, size, reference) for name in chosen for size in SIZES for reference in (False, True)
            if KINDS[name][1] <= size <= KINDS[name][2]]
    workers = fixture_jobs(min(6, os.cpu_count() or 1))
    with tempfile.TemporaryDirectory(prefix='question-sizes-') as place, ThreadPoolExecutor(workers) as pool:
        results = list(pool.map(lambda job: run(runner, place, *job), jobs))
    wrong = [(job, result) for job, result in zip(jobs, results) if result]
    for (name, size, reference), result in wrong:
        print(f'FAIL: {name.replace("_", " ")}, size {size}{", step by step" if reference else ""}: {result}')
    if wrong:
        sys.exit(1)
    print(f'PASS: {2 * len(jobs)} questions of {len(chosen)} kinds of size, half of them wrong in their last part')


if __name__ == '__main__':
    main()
