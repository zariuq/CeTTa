#!/usr/bin/env python3
"""Keyed reads and removals of the ordered kinds cost linear work.

Usage: check_space_kind_scaling.py BINARY

Counted in instructions (perf stat), at n and 2n atoms, each at most 2.3x at
2n what it costs at n:
- n atoms (j k i) and copies of the first half, counts of the atoms of a key
  (size-atom of a collapsed match) every third key, removals of every other
  atom, the counts again: a priority space, strict and full, whose order
  finds a key's atoms; a full stack, a full queue and a full atom space,
  whose indexes find them, and whose removals erase by marks;
- n atoms (e i) in a full stack and a full queue, then a removal and a pop
  in turn, n/4 times: a pop between removals erases by one more mark.
A strict stack or queue keeps no index and reads its atoms in turn for a
keyed read or a removal, by its profile; it is not counted here.
"""
import os
import subprocess
import sys
import tempfile

SIZES = (6000, 12000)
LINEAR = 2.3

KEYED = """(= (push $s $i $n) (if (> $i $n) done (let $_ (add-atom $s (j (% (* $i 7919) 100003) $i)) (push $s (+ $i 1) $n))))
(= (rem $s $i $n) (if (> $i $n) done (let $_ (remove-atom $s (j (% (* $i 7919) 100003) $i)) (rem $s (+ $i 2) $n))))
(= (look $s $i $n $acc) (if (> $i $n) $acc (look $s (+ $i 3) $n (+ $acc (size-atom (collapse (match $s (j (% (* $i 7919) 100003) $x) $x)))))))
!(bind! &s (new-space {kind} {profile}))
!(push &s 1 {n})
!(push &s 1 {half})
!(look &s 1 {n} 0)
!(rem &s 1 {n})
!(look &s 1 {n} 0)
!(size-atom (collapse (get-atoms &s)))
"""

INTERLEAVED = """(= (push $s $i $n) (if (> $i $n) done (let $_ (add-atom $s (e $i)) (push $s (+ $i 1) $n))))
(= (turns $s $k $m) (if (> $k $m) done (let* (($v (* 2 $k)) ($_ (remove-atom $s (e $v))) ($_ ({pop} $s))) (turns $s (+ $k 1) $m))))
!(bind! &s (new-space {kind} full))
!(push &s 1 {n})
!(turns &s 1 {quarter})
!(space-len &s)
"""


def keyed_answers(n):
    half = n // 2
    look = range(1, n + 1, 3)
    first = sum(1 + (i <= half) for i in look)
    second = sum(1 + (i <= half) for i in look if i % 2 == 0)
    kept = sum(1 + (i <= half) for i in range(1, n + 1) if i % 2 == 0)
    return ['done', 'done', str(first), 'done', str(second), str(kept)]


def interleaved_answers(n):
    return ['done', 'done', str(n - 2 * (n // 4))]


def measure(binary, directory, name, text):
    path = os.path.join(directory, name + '.metta')
    with open(path, 'w') as handle:
        handle.write(text)
    counts = path + '.perf'
    run = subprocess.run(['perf', 'stat', '-x,', '-e', 'instructions:u', '-o', counts,
                          '--', binary, '--lang', 'petta', '--profile', 'extended',
                          path],
                         capture_output=True, text=True, timeout=600)
    instructions = None
    with open(counts) as handle:
        for line in handle:
            fields = line.split(',')
            if len(fields) > 2 and 'instructions' in fields[2] and fields[0].isdigit():
                instructions = int(fields[0])
    answers = [line for line in run.stdout.splitlines() if line != 'true']
    return answers, instructions


def main():
    binary = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix='space-kind-scaling-') as directory:
        return check(binary, directory)


def check(binary, directory):
    failures = []
    cases = [('keyed', kind, profile)
             for kind, profile in (('priority', 'strict'), ('priority', 'full'),
                                   ('stack', 'full'), ('queue', 'full'),
                                   ('atom', 'full'))]
    cases += [('interleaved', kind, 'full') for kind in ('stack', 'queue')]
    for shape, kind, profile in cases:
        counts = []
        for n in SIZES:
            name = f'{shape}-{kind}-{profile}-{n}'
            if shape == 'keyed':
                text = KEYED.format(kind=kind, profile=profile, n=n, half=n // 2)
                expected = keyed_answers(n)
            else:
                text = INTERLEAVED.format(kind=kind, n=n, quarter=n // 4,
                                          pop=f'space:{kind}:pop')
                expected = interleaved_answers(n)
            answers, instructions = measure(binary, directory, name, text)
            if answers != expected:
                failures.append(f'{name}: answers {answers}, expected {expected}')
            if instructions is None:
                failures.append(f'{name}: no instruction count')
                instructions = 0
            counts.append(instructions)
        ratio = counts[1] / counts[0] if counts[0] else float('inf')
        line = f'{shape} {kind} {profile}: {counts[0]} -> {counts[1]} instructions, x{ratio:.2f}'
        print(line)
        if ratio > LINEAR:
            failures.append(f'{line} exceeds x{LINEAR}')
    for failure in failures:
        print('FAIL:', failure)
    if failures:
        return 1
    print('PASS: keyed reads and removals of the ordered kinds cost linear work')
    return 0


if __name__ == '__main__':
    sys.exit(main())
