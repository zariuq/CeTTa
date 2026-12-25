#!/usr/bin/env python3
"""How the work on values larger than any walk budget grows in HE.

Linear, at most 2.25x the instructions at 2n as at n: a list built by one
call and passed by let to another, typed and untyped, with the answers
n(n+1)/2; a value that holds n variables, carried unchanged through a fixed
number of calls; a recursion of n steps asked with a free variable, each
step binding variables of its own; a list built and read with a let in an
argument of every step; a recursion whose let in one argument binds the
variable that the next one reads; a recursion
of n steps whose body ends in match, collapse and car-atom, each of which
hands the answer up with the bindings of its step; a recursion that calls a
function over the rest of a list of n cells at every step, one of n steps
that asks a list of n cells for its first element at every step, and one of n
steps that hands on a collapsed tuple of n items; a recursion through a
branch of case over a list of n cells, and one of n steps that asks a stored
list of n cells for its first element: a call is not charged for the size of
the values it is given.  The typed list costs at most 2x the
untyped one per cell: HE checks every call of the typed program against its
types.  A name costs nothing: the untyped program whose constructors are
LCons and LNil, and the one whose functions are sort and last, words of
PeTTa's that HE does not know, cost at most 1.25x the untyped one per cell;
so does the recursion over the stored list, whose function is called first.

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
ARGUMENTS = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (let $c (Cons $n $acc) $c))))\n"
             "(= (sum Nil $total) $total)\n"
             "(= (sum (Cons $x $xs) $total) (sum (let $rest $xs $rest) (+ $x $total)))\n"
             "!(let $l (build @N@ Nil) (sum $l 0))\n")
BESIDE = ("(= (count $n $total)\n"
          "   (if (== $n 0) $total (count (let $m (- $n 1) $m) (+ $m $total))))\n"
          "!(count @N@ 0)\n")
HANDED = ("(fact a)\n"
          "(= (down $q $n) (if (> $n 0)\n"
          "    (let $m (- $n 1)\n"
          "      (match &self (fact $x)\n"
          "        (let ($r) (collapse (car-atom ((down $q $m) $n))) $r)))\n"
          "    (found $q)))\n"
          "!(let (found $answer) (down $q @N@) (== $answer $q))\n")
REST = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
        "(= (sum Nil $total) $total)\n"
        "(= (sum (Cons $x $xs) $total) (sum (let $rest $xs $rest) (next $rest $x $total)))\n"
        "(= (next $rest $x $total) (+ $x $total))\n"
        "!(let $l (build @N@ Nil) (sum $l 0))\n")
FIRST = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
         "(= (first (Cons $x $xs)) $x)\n"
         "(= (ask $n $l $total) (if (== $n 0) $total\n"
         "    (let ($x) (collapse (first $l)) (ask (- $n 1) $l (+ $x $total)))))\n"
         "!(let $l (build @N@ Nil) (ask @N@ $l 0))\n")
TUPLE = ("(= (item) (superpose (@ITEMS@)))\n"
         "(= (hand $n $items) (if (== $n 0) done (hand (- $n 1) $items)))\n"
         "!(let $items (collapse (item)) (hand @N@ $items))\n")
BRANCH = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
          "(= (walk $l) (case $l ((Nil (Ok Nil)) ((Cons $x $xs)\n"
          "    (case (walk $xs) (((Ok $ys) (Ok (Cons $x $ys))) ($bad $bad)))))))\n"
          "!(let (Ok (Cons $x $l)) (walk (build @N@ Nil)) $x)\n")
STORED = ("(data @LIST@)\n(= (front (Cons $x $xs)) $x)\n"
          "(= (ask $n) (if (== $n 0) done\n"
          "    (let $x (match &self (data $l) (front $l)) (ask (- $n 1)))))\n"
          "!(ask @N@)\n")
CALL_SIZES = (500, 1000)
BRANCH_SIZES = (1000, 2000)
NAMES = {'constructor names': (('Cons', 'LCons'), ('Nil', 'LNil')),
         'function names': (('build', 'sort'), ('sum', 'last'))}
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


def renamed(names):
    text = BUILD
    for name, other in names:
        text = text.replace(name, other)
    return lambda n: (text.replace('@N@', str(n)), n * (n + 1) // 2)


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
        ('let in arguments', SIZES, linear, lambda n: (ARGUMENTS.replace('@N@', str(n)),
                                                     n * (n + 1) // 2)),
        ('variable of an argument', OPEN_SIZES, linear, lambda n: (
            BESIDE.replace('@N@', str(n)), n * (n - 1) // 2)),
        ('open', OPEN_SIZES, linear, lambda n: (CARRY.replace(
            '@ITEMS@', ' '.join(f'(p $a{i} $b{i})' for i in range(n))), 'True')),
        ('steps', OPEN_SIZES, linear, lambda n: (STEPS.replace('@SECOND@', '').replace(
            '@N@', str(n)), 'True')),
        ('branching steps', OPEN_SIZES, linear, lambda n: (STEPS.replace(
            '@SECOND@', SECOND).replace('@N@', str(n)), 'True')),
        ('handed up', OPEN_SIZES, linear, lambda n: (HANDED.replace('@N@', str(n)), 'True')),
        ('call over the rest', CALL_SIZES, linear, lambda n: (
            REST.replace('@N@', str(n)), n * (n + 1) // 2)),
        ('call over a list', CALL_SIZES, linear, lambda n: (FIRST.replace('@N@', str(n)), n)),
        ('tuple handed on', CALL_SIZES, linear, lambda n: (TUPLE.replace(
            '@ITEMS@', ' '.join(f'(p {i})' for i in range(n))).replace('@N@', str(n)), 'done')),
        ('branch of case', BRANCH_SIZES, linear, lambda n: (BRANCH.replace('@N@', str(n)), 1)),
        ('stored list', BRANCH_SIZES, linear, lambda n: (STORED.replace(
            '@LIST@', '(Cons 1 ' * n + 'Nil' + ')' * n).replace('@N@', str(n)), 'done')),
        ('stored list of first', BRANCH_SIZES, linear, lambda n: (STORED.replace(
            'front', 'first').replace('@LIST@', '(Cons 1 ' * n + 'Nil' + ')' * n).replace(
            '@N@', str(n)), 'done')),
        ('open list', OPEN_SIZES, quadratic, lambda n: (WALK.replace(
            '@LIST@', ''.join(f'(Cons (p $a{i} $b{i}) ' for i in range(n))
            + 'Nil' + ')' * n), n)),
        *((family, SIZES, linear, renamed(names)) for family, names in NAMES.items()),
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
        if per_cell > 2.0:
            failures.append(f'typed costs {per_cell:.2f}x untyped per cell')
        for family, plain in (*((family, 'untyped') for family in NAMES),
                              ('stored list of first', 'stored list')):
            per_cell = slopes[family] / slopes[plain]
            print(f'per cell: {family} {slopes[family]:,.0f} ({per_cell:.2f}x)')
            if per_cell > 1.25:
                failures.append(f'{family}: {per_cell:.2f}x {plain} per cell')
    if failures:
        print('FAIL: ' + '; '.join(failures))
        return 1
    print('PASS: linear work on lists of numbers, a value with variables and recursions '
          'asked with a free variable; at most quadratic work on a list of elements '
          'with variables; typed lists cost at most twice as much per cell, and other '
          'names the same')
    return 0


if __name__ == '__main__':
    sys.exit(main())
