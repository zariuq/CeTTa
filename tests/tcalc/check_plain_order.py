#!/usr/bin/env python3
"""What an allowance has laid aside gets another try in the plain order, each time with twice the units.

With allowances an inference that does not end hides no answer. But one that is laid aside can wait longer and longer for
its turns, where the others open one question after the other without end. In the plain order it has them all, and there an
inference that does not end hides what stands behind it. A question that one of these two orders decides has to be decided
with at most a constant factor more units than that order takes.

A question that waits for itself, by way of others, gets no answer from that inference. It takes the next one, and has to do
so in time whatever goes on beside it.

So each program here is asked in a small and in a large size, and the units that are enough may grow with the size, and no
faster.

    check_plain_order.py SESSION

SESSION is tests/tcalc/tcalc_session_main.c, compiled."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWANCES = (1, 50, 1000)
SMALL, LARGE = 1000, 8000  # both are more steps than each allowance pays for
FEW = 200  # with no room for what is over each step looks at all terms
LEAST, MOST = 256, 1 << 23

# Up has no end. Down has one after as many steps as the number is large. Each of the questions of Spread begins with Up, and
# asks another one of them after that.
STEPS = """(native-binder lam)
(mode Up (in $i) (first))
(infer Up (Up ("s" $x)) --- (Up $x))
(mode Down (in $i) (first))
(infer Down (Down $x) --- (Down ("s" $x)))
(infer DownZ --- (Down ("z")))
(mode Spread (in $i) (first (SpreadUp UNITS)))
(infer SpreadUp (Up ("a" $x)) --- (Spread $x))
(infer SpreadOn (Spread ("t" $x)) --- (Spread $x))
"""
PROGRAMS = {
    'the first inference is longer than its allowance, and the other ones have no end': """
(mode Goal (in $i) (first (A UNITS)))
(infer A (Down $x) --- (Goal $x))
(infer B (Spread $x) --- (Goal $x))""",
    'so it is for three questions that ask each other': """
(mode Goal (in $i))
(infer Goal (Second $x) --- (Goal $x))
(mode Second (in $i) (first (A UNITS)))
(infer A (Third $x) (Down $x) --- (Second $x))
(infer B (Spread $x) --- (Second $x))
(mode Third (in $i) (first (A UNITS)))
(infer A (Down $x) --- (Third $x))
(infer B (Spread $x) --- (Third $x))""",
    'the first inference has no end': """
(mode Goal (in $i) (first (A UNITS)))
(infer A (Spread $x) --- (Goal $x))
(infer B (Down $x) --- (Goal $x))""",
    'the first inference has no end, and the plain order is no use to the question that asks': """
(mode Goal (in $i) (first (A UNITS)))
(infer A (Up $x) --- (Goal $x))
(infer B (Second $x) --- (Goal $x))
(mode Second (in $i) (first (A UNITS)))
(infer A (Up $x) --- (Second $x))
(infer B (Down $x) --- (Second $x))""",
    'each question of the longer one comes back to itself, and between them others end': """
(mode Goal (in $i) (first (A UNITS)))
(infer A (Circle $x) --- (Goal $x))
(infer B (Spread $x) --- (Goal $x))
(mode Circle (in $i) (first (Gone 10)))
(infer Gone (Slow """ + 10 * '("s" ' + '("z")' + 10 * ')' + """ $x) (Never $x) --- (Circle ("s" $x)))
(infer Back (Small $x) (Circle ("s" $x)) --- (Circle ("s" $x)))
(infer On (Circle $x) --- (Circle ("s" $x)))
(infer End --- (Circle ("z")))
(mode Slow (in $i $j))
(infer Slow (Slow $n $x) --- (Slow ("s" $n) $x))
(infer SlowEnd --- (Slow ("z") $x))
(mode Never (in $i))
(infer Never --- (Never ("never")))
(mode Small (in $i))
(infer Small --- (Small $x))""",
    'the longer one does most of its work for questions that it asks again, and for others that end': """
(mode Goal (in $i) (first (A UNITS)))
(infer A (Steps $x) --- (Goal $x))
(infer B (Spread $x) --- (Goal $x))
(mode Steps (in $i))
(infer Step (Step $x) (Steps $x) --- (Steps ("s" $x)))
(infer NoStep --- (Steps ("z")))
(mode Step (in $i) (first))
(infer Back (Around $x) --- (Step $x))
(infer Answer --- (Step $x))
(mode Around (in $i))
(infer Around """ + ' '.join(f'(Small ("{i}" $x))' for i in range(16)) + """ (Step $x) --- (Around $x))
(mode Small (in $i))
(infer Small --- (Small $x))""",
    'the first inference of each question comes back to it, and others go on beside them without end': """
(mode Goal (in $i))
""" + ''.join(f'(infer Beside{i} (Up ("{i}" $x)) --- (Goal $x))\n' for i in range(8)) + """(infer Goal (Circle $x) --- (Goal $x))
(mode Circle (in $i) (first))
(infer Back (Around ("s" $x)) --- (Circle ("s" $x)))
(infer On (Circle $x) --- (Circle ("s" $x)))
(infer End --- (Circle ("z")))
(mode Around (in $i))
(infer Around (Circle $x) --- (Around $x))"""}


def number(size, end='z'):
    return size * '("s" ' + f'("{end}")' + size * ')'


def verdict(session, place, program, question, budget, room=None):
    (place / 'program').write_text(f'(budget {budget})\n{program}\n')
    (place / 'question').write_text(f'(ask t {question})\n')
    environment = {**os.environ, **({} if room is None else {'CETTA_TCALC_SESSION_ROOM': room})}
    said = subprocess.run([session, place / 'program', place / 'question'], text=True, capture_output=True, env=environment)
    last = said.stdout.splitlines()[-1:]
    assert said.returncode == 0 and last and last[0].startswith('(asked '), (said.returncode, last, said.stderr)
    return last[0].split()[1].rstrip(')')


def enough(session, place, program, size):
    """A budget with which the question of this size is answered, and half of it is too small."""
    budget = LEAST
    while (said := verdict(session, place, program, f'(Goal {number(size)})', budget)) == 'incomplete' and budget < MOST:
        budget *= 2
    assert said == 'answered', f'{program}\nwith size {size}: {said} with a budget of {budget}'
    return budget


def main():
    session = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory(prefix='plain-order-') as folder:
        place = Path(folder)
        for what, program in PROGRAMS.items():
            for units in ALLOWANCES if 'UNITS' in program else ALLOWANCES[:1]:
                text = (STEPS + program).replace('UNITS', str(units))
                small, large = (enough(session, place, text, size) for size in (SMALL, LARGE))
                assert large <= 2 * LARGE // SMALL * small, \
                    f'{what}, with {units} units: {small, large} are enough for {SMALL, LARGE}'
                # if the terms of what is over go at once, then each try has to ask again what the one before had answered
                few = enough(session, place, text, FEW)
                assert verdict(session, place, text, f'(Goal {number(FEW)})', 4 * few, room='0') == 'answered', (what, units, few)
                # a number with another end has no answer, and that is never said of an answer that is not there yet
                for room in (None, '0'):
                    assert verdict(session, place, text, f'(Goal {number(FEW, "y")})', 1 << 15, room) == 'incomplete', (what, units, room)
    print(f'PASS: {len(PROGRAMS)} programs are decided with units in proportion to their size, whichever order of work is good for them')


if __name__ == '__main__':
    main()
