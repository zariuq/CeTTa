#!/usr/bin/env python3
"""A step in a state with many equal atoms costs as much as there are atoms, and not as there are pairs of them.

An atom with an unknown is met together with its number among the atoms that are equal to it. Each program runs in a
state with N and with 2N copies of one atom, and must cost at most 2.5 times as much with 2N. Numbering the copies in
one pass gives about 2, and looking back for the equal ones from each of them about 4:
- a rule reads one of the copies;
- a rule reads none of them;
- two rules fire in one round, and the checks of the second one see the atoms that the first one leaves;
- a rule reads one of the copies, and every step is computed in full as well and compared.
The cost is counted in instructions (perf stat) and start-up is taken off, so what else the machine does is no part of
it.

usage: check_equal_atoms.py CETTA WORK"""
import os
from pathlib import Path
import shutil
import subprocess
import sys

COPIES = 10000
READS = '(step one)\n(go)\n(transform reads (take (go)) (read (fact $x)) (make (done)))\n'
PROGRAMS = (
    ('a rule that reads one', READS, 'fast'),
    ('a rule that reads none', '(step one)\n(go)\n(transform goes (take (go)) (make (done)))\n', 'fast'),
    ('two rules in one round', '(step round)\n(go)\n(come)\n(transform goes (take (go)) (make (done)))\n'
     '(transform comes (take (come)) (absent (gone)) (make (done)))\n', 'fast'),
    ('steps computed in full as well', READS, 'checked'),
)


def cost(cetta, work, program, mode, copies):
    path, counts = work / 'program.tcalc', work / 'instructions'
    path.write_text(program + '(fact $x)\n' * copies)
    done = subprocess.run(['perf', 'stat', '-x,', '-e', 'instructions:u', '-o', counts, '--', cetta, '--lang', 'tcalc', path],
                          capture_output=True, text=True, timeout=600,
                          env={**os.environ, 'CETTA_CHECK': f'tcalc.shortcuts={mode}'})
    assert done.returncode == 0, done.stderr[-400:]
    assert done.stdout.count('(outcome ') == 1 and done.stdout.count('(fact ?0)') == copies, done.stdout[-400:]
    assert '(finished true)' in done.stdout and 'disagreed' not in done.stdout, done.stdout[-400:]
    fields = [line.split(',') for line in counts.read_text().splitlines()]
    return next(int(line[0]) for line in fields if len(line) > 2 and line[2].startswith('instructions'))


def main():
    cetta, work = sys.argv[1], Path(sys.argv[2])
    if not shutil.which('perf'):
        print('SKIP the cost of a step with many equal atoms, needs perf')
        return
    work.mkdir(parents=True, exist_ok=True)
    said = []
    for what, program, mode in PROGRAMS:
        start, small, large = (cost(cetta, work, program, mode, copies) for copies in (1, COPIES, 2 * COPIES))
        ratio = (large - start) / (small - start)
        said.append(f'{what}: {ratio:.2f}')
        assert ratio <= 2.5, f'{said[-1]} times as much with twice the atoms'
    print('PASS: twice as many equal atoms make a step cost about twice as much; ' + ', '.join(said))


main()
