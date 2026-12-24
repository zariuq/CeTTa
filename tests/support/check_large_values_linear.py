#!/usr/bin/env python3
"""How the work on values larger than any walk budget grows in HE.

Linear, at most 2.25x the instructions at 2n as at n: a list built by one
call and passed by let to another, typed and untyped, with the answers
n(n+1)/2; a value that holds n variables, carried unchanged through a fixed
number of calls; a recursion of n steps asked with a free variable, each
step binding variables of its own.  The typed list costs less per cell than
the untyped one: its types tell HE what the untyped program must evaluate
again.

Quadratic, at most 4.5x: walking a list whose elements hold variables,
where every step looks at the rest of the list.
Usage: check_large_values_linear.py BINARY"""
import os
import subprocess
import sys
import tempfile

BUILD = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
         "(= (sum Nil) 0)\n(= (sum (Cons $x $xs)) (+ $x (sum $xs)))\n"
         "!(let $l (build @N@ Nil) (sum $l))\n")
TYPES = ("(: List (-> Type Type))\n(: Nil (List $a))\n(: Cons (-> $a (List $a) (List $a)))\n"
         "(: build (-> Number (List Number) (List Number)))\n(: sum (-> (List Number) Number))\n")
SIZES = (5000, 10000)
CARRY = ("(= (carry 0 $value) $value)\n"
         "(= (carry $n $value) (if (> $n 0) (carry (- $n 1) $value) (empty)))\n"
         "(= (open) (quote (@ITEMS@)))\n"
         "!(let $value (open) (== $value (carry 100 $value)))\n")
OPEN_SIZES = (200, 400)
STEPS = ("(= (walk $q $n) (if (> $n 0) (let $x (+ $n 1) (let $y (s $x) (walk $q (- $n 1))))\n"
         "                     (done $q)))\n"
         "@SECOND@!(let (done $answer) (walk $q @N@) (== $answer $q))\n")
SECOND = "(= (walk $q $n) (if (< $n 0) never (empty)))\n"
WALK = ("(= (size Nil $k) $k)\n(= (size (Cons $x $xs) $k) (size $xs (+ $k 1)))\n"
        "(= (items) (quote @LIST@))\n!(let (quote $l) (items) (size $l 0))\n")


def measure(binary, directory, name, text):
    path = os.path.join(directory, name + '.metta')
    with open(path, 'w') as handle:
        handle.write(text)
    counts = path + '.perf'
    run = subprocess.run(['perf', 'stat', '-x,', '-e', 'instructions:u', '-o', counts,
                          '--', binary, '--lang', 'he', path],
                         capture_output=True, text=True, timeout=600)
    instructions = None
    with open(counts) as handle:
        for line in handle:
            fields = line.split(',')
            if len(fields) > 2 and 'instructions' in fields[2] and fields[0].isdigit():
                instructions = int(fields[0])
    return run.stdout.strip(), instructions


def main():
    binary = sys.argv[1]
    with tempfile.TemporaryDirectory(prefix='large-values-linear-') as directory:
        return check(binary, directory)


def check(binary, directory):
    failures = []
    slopes = {}
    linear, quadratic = 2.25, 4.5
    families = (
        ('untyped', SIZES, linear, lambda n: (BUILD.replace('@N@', str(n)), n * (n + 1) // 2)),
        ('typed', SIZES, linear, lambda n: (TYPES + BUILD.replace('@N@', str(n)),
                                          n * (n + 1) // 2)),
        ('open', OPEN_SIZES, linear, lambda n: (CARRY.replace(
            '@ITEMS@', ' '.join(f'(p $a{i} $b{i})' for i in range(n))), 'True')),
        ('steps', OPEN_SIZES, linear, lambda n: (STEPS.replace('@SECOND@', '').replace(
            '@N@', str(n)), 'True')),
        ('branching steps', OPEN_SIZES, linear, lambda n: (STEPS.replace(
            '@SECOND@', SECOND).replace('@N@', str(n)), 'True')),
        ('open list', OPEN_SIZES, quadratic, lambda n: (WALK.replace(
            '@LIST@', ''.join(f'(Cons (p $a{i} $b{i}) ' for i in range(n))
            + 'Nil' + ')' * n), n)),
    )
    for family, sizes, bound, program in families:
        counts = []
        for n in sizes:
            text, expected = program(n)
            answer, instructions = measure(binary, directory,
                                           f'{family}_{n}'.replace(' ', '_'), text)
            if answer != f'[{expected}]' or instructions is None:
                failures.append(f'{family} n={n}: answer {answer!r}')
            counts.append(instructions or 0)
        ratio = counts[1] / counts[0] if counts[0] else float('inf')
        print(f'{family}: {counts[0]:,} -> {counts[1]:,} instructions '
              f'({ratio:.2f}x, at most {bound}x)')
        if ratio > bound:
            failures.append(f'{family}: {ratio:.2f}x from {sizes[0]} to {sizes[1]} cells')
        slopes[family] = (counts[1] - counts[0]) / (sizes[1] - sizes[0])
    if slopes['untyped'] > 0:
        per_cell = slopes['typed'] / slopes['untyped']
        print(f'per cell: typed {slopes["typed"]:,.0f}, untyped '
              f'{slopes["untyped"]:,.0f} ({per_cell:.2f}x)')
        if per_cell >= 1.0:
            failures.append(f'typed costs {per_cell:.2f}x untyped per cell')
    if failures:
        print('FAIL: ' + '; '.join(failures))
        return 1
    print('PASS: linear work on lists of numbers, a value with variables and recursions '
          'asked with a free variable; at most quadratic work on a list of elements '
          'with variables; typed lists cost less per cell')
    return 0


if __name__ == '__main__':
    sys.exit(main())
