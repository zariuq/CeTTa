#!/usr/bin/env python3
"""What a session answers when something has come or gone between its questions.

What earlier questions have found can be used again only as long as nothing comes or goes that it rests on. Each case
below asks something, changes something, and asks again: once with a change after which the answer is another one, and
once with a change beside it, which leaves the answer as it was.

In random sessions lines are given, atoms come and go, constructors are added, extensions are refused in the middle, and
derivations assume something for a while. A model says what holds at each moment.

Each question of these sessions is asked for its refusals, too: every question that is told as refused behind it is
refused when it is asked by itself.

Everything is asked three times: as usual, where every question finds out by itself what it needs to know
(CETTA_CHECK=tcalc.shortcuts=reference), and where the terms of an operation are dropped before the next one, so that
other terms get their numbers (CETTA_TCALC_SESSION_ROOM=0).

usage: check_session_answers.py RUNNER [SEED ...]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled."""
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
import os
import random
import re
import subprocess
import sys
import tempfile

from ask_in_session import Answers, nameless, parts
from check_session_sequents import LOGIC as STATEMENTS, NONE, every, itself, lacks, p, under

WAYS = ({}, {'CETTA_CHECK': 'tcalc.shortcuts=reference'}, {'CETTA_TCALC_SESSION_ROOM': '0'})


def sorted_modes(*modes):
    """judgments about points, each with a family of its name: NAME for one point, NAME> for one that gives a second one"""
    return ''.join(f'(mode {name} (in 0) (out 1) (sorts "P" "P")){end} (family {name} {name})\n' if gives
                   else f'(mode {name} (in 0) (out) (sorts "P")) (family {name} {name})\n'
                   for name, gives, end in (re.fullmatch(r'(\w+)(>?)(.*)', mode).groups() for mode in modes))


LOGIC = '''(budget 20000 (again 20000)) (step one) (space multiset) (object-signature)
(result-sort "P" "Sort") (result-sort "a" "P") (result-sort "b" "P") (result-sort "c" "P") (result-sort "d" "P")
(telescope "s" (Pi ("P") (x. (result ("P")))))
''' + sorted_modes('good', 'fine', 'leads>', 'after>', 'far>', 'rare', 'special', 'clean', 'safe', 'knows', 'holds', 'under', 'picks', 'beside>', 'whole', 'both', 'deep') + '''
(mode marked (in) (out 0) (sorts "P"))
(mode some (in 0) (out 1) (sorts "P" "P") (first))
(mode chosen (in 0 1) (out) (sorts "P" "P"))
(infer good-d --- (good ("d")))
(infer good-mark (($x "P")) (read (mark $x)) --- (good $x))
(infer good-next (($x "P")) (good $x) --- (good ("s" $x)))
(infer good-leads (($x "P") ($y "P")) (leads $x $y) (good $y) --- (good $x))
(infer fine (($x "P")) (good $x) --- (fine $x))
(infer leads-d --- (leads ("d") ("a")))
(infer after (($x "P") ($y "P")) (leads $x $y) --- (after $x $y))
(infer far (($x "P") ($y "P")) (leads $x $y) --- (far $x $y))
(infer farther (($x "P") ($y "P") ($z "P")) (leads $x $y) (far $y $z) --- (far $x $z))
(infer special (($x "P")) (rare $x) (good $x) --- (special $x))
(infer clean (($x "P")) (absent (fine $x)) --- (clean $x))
(infer safe (($x "P")) (clean $x) --- (safe $x))
(infer holds (($x "P")) (good $x) --- (holds $x))
(infer under (($x "P")) (with (knows $x) (holds $x)) --- (under $x))
(infer marked (($x "P")) (read (mark $x)) --- (marked $x))
(infer some (($x "P") ($y "P")) (leads $x $y) --- (some $x $y))
(infer chosen (($x "P") ($y "P")) (some $x $y) --- (chosen $x $y))
(infer round (($x "P") ($y "P") ($z "P")) (= $y $z) (= $y $x) (= $z $x) (picks $y) --- (picks $x))
(infer picks (($x "P")) (fine $x) --- (picks $x))
(infer beside (($x "P") ($y "P")) (picks $x) (read (pair $x $y)) --- (beside $x $y))
(infer whole (($x "P") ($y "P")) (beside $x $y) (rare $y) --- (whole $x))
(infer both (($x "P") ($y "P")) (beside $x $y) (whole $x) --- (both $x))
(infer deep (($x "P")) (fine $x) (deep ("s" $x)) --- (deep $x))
(admit put (read (put $x)) --- $x)
(admit drop (read (drop $x)) (take $x) ---)
(admit move (read (move $x $y)) (take $x) --- $y)
(admit promote (read (promote $x)) (fine $x) --- (mark $x))
'''
MODES = {name: number for number, name in enumerate(re.findall(r'\(mode (\w+)', LOGIC))}
RULES = {name: number for number, name in enumerate(re.findall(r'\(infer ([\w-]+)', LOGIC))}
A, B, C, D = (f'("{name}")' for name in 'abcd')


def after(x): return f'("s" {x})'
def mark(x): return f'(mark {x})'


# ---- Commands. What is expected of a question is its verdict with the values, in any order.
labels = iter(range(1, 1 << 30))


def ask(question, expected): return f'(ask t {question})', expected
def fire(command, expected='published'): return f'(ask-command t {command})', expected
def given(says): return f'(given l{next(labels)} {says})', 'given'
def follows(premise, says): return given(f'(sequent (context (given {premise})) {says})')
def for_all(says): return given(f'(sequent (context (binding @1 ("P"))) {says})')
def extend(name, *says, expected='extended'): return f'(extend (result-sort "{name}" "P") ({" ".join(says)}))', expected


def replies(said):
    """The replies of a session, each as its verdict with its values."""
    answers, question = Answers(), SimpleNamespace(judgment='it', outputs=[])
    for line in said:
        if line.startswith('error: '): yield 'incomplete' if ' than one can have here' in line else 'error'
        elif line.startswith('(asked '):
            *found, verdict = answers.write(question, line)
            values = sorted(re.fullmatch(r'\(answer it (?:\(arguments (.*)\)|arguments) \(evidence \d+\)\)', one)[1] or '' for one in found)
            yield ' '.join([verdict[len('(queried it '):-1], *filter(None, values)])
        elif line.startswith('(fired '):
            answers.write(question, re.sub(r'^\(fired (\w+) (\(terms .*\))[\d ]*\)$', r'(asked \1 \2)', line))
            yield line.split()[1]
        elif line.startswith(('(proof ', '(lemma ')): yield line.rstrip(')').split()[-1]
        elif line.startswith('(queried '): yield line.rstrip(')').split()[-1]
        elif line.startswith(('(given ', '(extended ')): yield line[1:].split()[0]


def talk(runner, page, commands, work, **environment):
    program, operations = work / 'page.tcalc', work / 'commands'
    program.write_text(page)
    operations.write_text('\n'.join(command for command, _ in commands) + '\n')
    done = subprocess.run([runner, program, operations], text=True, capture_output=True, timeout=600, env={**os.environ, **environment})
    assert not done.stderr, (commands, done.stderr[-2000:])
    return done.stdout.splitlines()


def check(what, runner, page, commands, work):
    """The session says what is expected of it, and the same in all three ways: its replies."""
    said = talk(runner, page, commands, work)
    got = list(replies(said))
    assert len(got) == len(commands), (what, len(got), len(commands), said[-3:])
    for number, ((command, expected), reply) in enumerate(zip(commands, got)):
        assert expected in (None, reply), (what, number, command, 'expected', expected, 'got', reply, [c for c, _ in commands[:number]])
    for way in WAYS[1:]:
        other = list(replies(talk(runner, page, commands, work, **way)))
        assert other == got, (what, way, next(((c, a, b) for (c, _), a, b in zip(commands, got, other) if a != b), (len(got), len(other))))
    return got


# ---- Cases: what is asked before, a change with the answer behind it, and one beside it.
CASES = []


def case(what, before, change, now, beside, still=None, page=LOGIC):
    """BEFORE is a question with its answer. It has another one after CHANGE, and the same after BESIDE."""
    question, first = before
    changed = lambda way, answer: [ask(question, first), *way, ask(question, answer), ask(question, answer)]
    CASES.append((what, page, changed(change, now), changed(beside, still or first)))


# An inference comes. What was refused, or had no other answer, can have rested on what it says.
REFUSED = f'(fine {B})', 'refused'
case('a line for what was asked on the way', REFUSED, [given(f'(good {B})')], 'answered', [given(f'(good {C})')])
case('a line that says it of all points', REFUSED, [for_all('(good @1)')], 'answered', [for_all('(good ("s" @1))')])
case('a line with a hypothesis', REFUSED, [follows(f'(good {D})', f'(good {B})')], 'answered', [follows(f'(good {C})', f'(good {B})')])
case('a second answer', (f'(after {D})', f'answered {A}'), [given(f'(leads {D} {C})')], f'answered {A} {C}', [given(f'(leads {A} {C})')])
case('a line for a judgment without an inference', (f'(special {D})', 'refused'), [given(f'(rare {D})')], 'answered', [given(f'(rare {A})')])
case('a line for what is asked under an assumption', (f'(under {B})', 'refused'),
     [follows(f'(knows {B})', f'(holds {B})')], 'answered', [follows(f'(knows {C})', f'(holds {C})')])

def course(what, page, wrong, right): CASES.append((what, page, wrong, right))


HOLDS, UNDER = ask(f'(holds {B})', 'refused'), ask(f'(under {B})', 'answered')
course('a question with an assumption, and without it', LOGIC, [follows(f'(knows {B})', f'(holds {B})'), HOLDS, UNDER, HOLDS, UNDER],
       [follows(f'(knows {C})', f'(holds {C})'), HOLDS, ask(f'(under {B})', 'refused'), HOLDS])

# Which first answer a question of a circle has depends on the question that comes first.
CIRCLE = '''(budget 20000) (step one) (native-binder lam)
(mode p (in $x) (out $y) (first)) (infer p-by-q (q $x $y) --- (p $x $y)) (infer p-one --- (p ("a") ("one")))
(mode q (in $x) (out $y) (first)) (infer q-by-p (p $x $y) --- (q $x $y)) (infer q-two --- (q ("a") ("two")))
(mode has (in $of $y)) (infer has-p (p ("a") $y) --- (has "p" $y)) (infer has-q (q ("a") $y) --- (has "q" $y))
'''
course('a circle that begins at another question', CIRCLE, [ask('(has "p" ("two"))', 'answered'), ask('(has "q" ("two"))', 'undecided')],
       [ask('(has "p" ("two"))', 'answered'), ask('(has "q" ("one"))', 'answered')])

# What rests on an absence. A line can take it away, or make it rest on itself, so that nothing is decided any more.
CLEAN = f'(safe {B})', 'answered'
case('a line for what was absent', CLEAN, [given(f'(good {B})')], 'refused', [given(f'(good {C})')])
case('a line that asks the absence', CLEAN, [follows(f'(clean {C})', f'(fine {C})')], 'undecided', [follows(f'(good {C})', f'(fine {C})')])

# Atoms come and go.
PUT = fire(f'(put {mark(B)})')
HAS = f'(fine {B})', 'answered'
case('an atom that was looked for', REFUSED, [PUT], 'answered', [fire(f'(put {mark(C)})')])
case('and it goes again', REFUSED, [PUT, ask(*HAS), fire(f'(drop {mark(B)})')], 'refused',
     [PUT, ask(*HAS), fire(f'(drop {mark(B)})'), fire(f'(put {mark(C)})')])
case('one more of the atoms that a pattern has', ('(marked)', 'refused'), [PUT, fire(f'(put {mark(C)})')], f'answered {B} {C}',
     [fire(f'(put (pair {B} {C}))')])


def with_atoms(*atoms, page=LOGIC): return page + ''.join(f'{atom}\n' for atom in atoms)


case('the last atom goes and another one comes', HAS, [fire(f'(move {mark(B)} {mark(C)})')], 'refused',
     [fire(f'(move {mark(A)} {mark(C)})')], page=with_atoms(mark(A), mark(B)))
case('the first atom goes and another one comes', HAS, [fire(f'(move {mark(B)} {mark(C)})')], 'refused',
     [fire(f'(move {mark(A)} {mark(C)})')], page=with_atoms(mark(B), mark(A)))
case('one of two equal atoms goes', HAS, [fire(f'(drop {mark(B)})')] * 2, 'refused', [fire(f'(drop {mark(B)})')], page=with_atoms(mark(B), mark(B)))

STORE = '''(budget 1000000) (step one)
(mode any (in) (out)) (mode found (in) (out)) (infer any (read $x) --- (any)) (infer found (any) --- (found))
(mode key (in) (out)) (mode opened (in) (out)) (infer key (read key) --- (key)) (infer opened (key) --- (opened))
(mode second (in $y) (out)) (mode paired (in $y) (out))
(infer second (read (pair $x $y)) --- (second $y)) (infer paired (second $y) --- (paired $y))
(admit put (read (put $x)) --- $x)
(admit check (read (check $x)) (paired $x) ---)
'''
case('any atom', ('(found)', 'refused'), [fire('(put key)')], 'answered', [fire(f'(check {A})', 'refused')], page=STORE)
case('an atom without arguments', ('(opened)', 'refused'), [fire('(put key)')], 'answered', [fire('(put lock)')], page=STORE)
case('an atom whose first argument is open', (f'(paired {B})', 'refused'), [fire(f'(put (pair {A} {B}))')], 'answered',
     [fire(f'(put (pair {B} {A}))')], page=STORE)

# The stack leaves an equation between two unknowns to the queue, so what is behind one is found and read there.
case('an atom that the queue has looked for', (f'(whole {D})', 'refused'),
     [given(f'(rare {C})'), ask(f'(whole {D})', 'refused'), fire(f'(put (pair {D} {C}))')], 'answered',
     [given(f'(rare {C})'), ask(f'(whole {D})', 'refused'), fire(f'(put (pair {D} {B}))')])

# A constructor comes. In a closed signature a term without a declaration is not formed.
case('a constructor that an atom had already', ('(marked)', 'refused'), [extend('new')], 'answered ("new")', [extend('other')],
     page=with_atoms(mark('("new")')))
case('and after an extension that was refused', ('(marked)', 'refused'),
     [extend('new', '(good ("new"))', f'(good {B})', expected='error'), ask('(marked)', 'refused'), extend('new')], 'answered ("new")',
     [extend('new', '(good ("new"))', f'(good {B})', expected='error')], page=with_atoms(mark('("new")')))
case('a line of an extension that was refused', REFUSED, [extend('new', f'(leads {B} ("new"))', '(good ("new"))', expected='error'), given(f'(good {B})')],
     'answered', [extend('new', '(good ("new"))', f'(good {B})', expected='error')])

# Where a first answer is enough, others are hidden, and with (again N) they are found.
COLOURS = '''(budget 100000{})
(result-sort "Red" "C") (result-sort "Blue" "C") (result-sort "Green" "C") (result-sort "White" "C")
(mode colour (in) (out 0) (sorts "C") (first)) (mode likes (in 0) (out) (sorts "C"))
(infer Red --- (colour ("Red"))) (infer Blue --- (colour ("Blue"))) (infer Green --- (colour ("Green")))
(infer likes (($c "C")) (colour $c) --- (likes $c))
(mode choice (in) (out 0) (sorts "C") (first)) (mode picks (in 0) (out) (sorts "C"))
(infer A (likes ("Blue")) --- (choice ("Blue"))) (infer B (likes ("Green")) --- (choice ("Green")))
(infer picks (($c "C")) (choice $c) --- (picks $c))
'''


course('a first answer leaves doubt', COLOURS.format(''), [ask('(likes ("Blue"))', 'undecided')] * 2, [ask('(likes ("Red"))', 'answered')] * 2)
course('what a first answer hides is found', COLOURS.format(' (again 1000)'), [ask('(likes ("Blue"))', 'answered')] * 2, [ask('(likes ("White"))', 'refused')] * 2)
course('the first answer of a second search', COLOURS.format(' (again 1000)'), [ask('(choice)', 'answered ("Blue")'), ask('(picks ("Green"))', 'answered')],
       [ask('(choice)', 'answered ("Blue")'), ask('(picks ("Red"))', 'refused')])
# With kept answers an inference needs less of its allowance, and what comes from it can be the answer with which nothing is decided.
ALLOWED = '''(budget 3000)
(mode down (in $n) (first)) (infer down (down $n) --- (down ("s" $n))) (infer end --- (down ("z")))
(mode colour (in $n) (out $c) (first (slow 60)))
(infer slow (down $n) --- (colour $n ("red"))) (infer other --- (colour $n ("blue")))
(mode blue (in $n)) (infer blue (colour $n ("blue")) --- (blue $n))
(mode up (in $n) (first)) (infer up (up ("s" $n)) --- (up $n))
(mode goes (in $c)) (infer goes-red (up ("z")) --- (goes ("red"))) (infer goes-blue --- (goes ("blue")))
(mode way (in $n)) (infer way (colour $n $c) (goes $c) --- (way $n))
(mode ring (in $n)) (infer round (= $x $y) (= $x $n) (= $y $n) (ring $x) --- (ring $n)) (infer ring (absent (blue $n)) --- (ring $n))
(mode hue (in $n) (out $c) (first (hue-slow 60)))
(infer hue-slow (down $n) --- (hue $n ("red"))) (infer hue-other (down ("y")) --- (hue $n ("blue")))
(mode bluish (in $n)) (infer bluish (hue $n ("blue")) --- (bluish $n))
(mode clear (in $n)) (infer clear (absent (bluish $n)) --- (clear $n))
'''
FAR, NEAR = ('("s" ' * n + '("z")' + ')' * n for n in (40, 1))
CLEAR = {name: number for number, name in enumerate(re.findall(r'\(mode (\w+)', ALLOWED))}['clear'], ALLOWED.count('(infer ') - 1
def proof_of_absence(n, said):
    return f'(proof (clear {n}) (derivation (inference (sequent {CLEAR[0]} (arguments {n}) arguments (context)) {CLEAR[1]})))', said


for other, near, far in ('blue', 'undecided', 'answered'), ('way', 'incomplete', 'answered'), ('ring', 'undecided', 'refused'), ('clear', 'undecided', 'answered'):
    course(f'an allowance suffices after another question: {other}', ALLOWED, [ask(f'(down {FAR})', 'answered'), ask(f'({other} {FAR})', far)],
           [ask(f'(down {NEAR})', 'answered'), ask(f'({other} {NEAR})', near)])
course('an absence is checked after another question', ALLOWED, [ask(f'(down {FAR})', 'answered'), proof_of_absence(FAR, 'checked')],
       [ask(f'(down {NEAR})', 'answered'), proof_of_absence(NEAR, 'undecided')])
course('a question that has asked one of the queue', with_atoms(f'(pair {D} {B})'),
       [given(f'(rare {C})'), ask(f'(both {D})', 'refused'), fire(f'(put (pair {D} {C}))'), ask(f'(whole {D})', 'answered')],
       [given(f'(rare {C})'), ask(f'(both {D})', 'refused'), fire(f'(put (pair {D} {A}))'), ask(f'(whole {D})', 'refused')])
course('two answers', LOGIC, [given(f'(leads {D} {B})'), *[ask(f'(after {D})', f'answered {A} {B}')] * 2],
       [given(f'(leads {A} {B})'), *[ask(f'(after {D})', f'answered {A}')] * 2])

# Numbers. What the machine has found rests on inferences that nobody has asked, and it writes a zero in one way.
NUMBERS = '''(budget 1000000)
(result-sort "Zero" "N") (telescope "Even" (Pi ("N") (x. (result ("N"))))) (telescope "Odd" (Pi ("N") (x. (result ("N")))))
(binary-digits ("Zero") "Even" "Odd")
(mode next (in 0) (out 1) (sorts "N" "N")) (mode behind (in 0) (out 1) (sorts "N" "N"))
(infer next-zero --- (next ("Zero") ("Odd" ("Zero"))))
(infer next-even --- (next ("Even" $x) ("Odd" $x)))
(infer next-odd (next $x $y) --- (next ("Odd" $x) ("Even" $y)))
(infer behind (next $x $y) --- (behind $x $y))
(compute (next $a) (next $a))
(mode less (in 0) (out 1) (sorts "N" "N")) (mode before (in 0) (out 1) (sorts "N" "N")) (mode padded (in 0) (out) (sorts "N"))
(infer less-odd --- (less ("Odd" $x) ("Even" $x)))
(infer less-even (less $x $y) --- (less ("Even" $x) ("Odd" $y)))
(infer before (less $x $y) --- (before $x $y))
(infer padded (less $x ("Even" ("Zero"))) --- (padded $x))
(compute (less $a) (previous $a))
(mode power (in 0 1) (out 2) (sorts "N" "N" "N"))
(infer power --- (power $a ("Zero") ("Odd" ("Zero"))))
(compute (power $a $b) (power $a $b))
(mode size (in 0) (out 1) (sorts "N" "N") (first)) (mode sized (in 0 1) (out) (sorts "N" "N"))
(infer size-power (power ("Even" ("Odd" ("Zero"))) $n $x) --- (size $n ("Odd" ("Zero"))))
(infer size-zero --- (size $n ("Zero")))
(infer sized (size $n $x) --- (sized $n $x))
(mode smaller (in 0) (out) (sorts "N"))
(infer smaller-before (before $x $y) --- (smaller $x))
(infer smaller-padded (padded $x) --- (smaller $x))
'''
ONE, TWO = '("Odd" ("Zero"))', '("Even" ("Odd" ("Zero")))'
HUGE = '("Odd" ' * 60 + '("Zero")' + ')' * 60
case('a line below what was computed', (f'(behind {ONE})', f'answered {TWO}'), [given(f'(next ("Zero") {TWO})')], f'answered ("Even" {TWO}) {TWO}',
     [given(f'(next {TWO} ("Zero"))')], page=NUMBERS)
course('a computed answer, and one of the inferences', NUMBERS, [ask(f'(before {ONE})', 'answered ("Zero")'), ask(f'(padded {ONE})', 'answered')],
       [ask(f'(before {TWO})', f'answered {ONE}'), ask(f'(padded {TWO})', 'refused')])
course('an answer of the inferences, and a computed one', NUMBERS, [ask(f'(padded {ONE})', 'answered'), ask(f'(before {ONE})', 'answered ("Zero")')],
       [ask(f'(padded {TWO})', 'refused'), ask(f'(before {TWO})', f'answered {ONE}')])
course('a limit is told each time', NUMBERS, [ask(f'(sized {HUGE} ("Odd" ("Zero")))', 'incomplete')] * 2, [ask(f'(sized {HUGE} ("Zero"))', 'answered')] * 2)

# Functions. A question is computed before it is asked, and an atom before it is there. A line, and the text of an inference,
# can have something left to compute.
FUNCTIONS = '''(budget 100000) (native-binder lam) (step one) (space multiset)
(telescope "a" (result "S")) (telescope "f" (Pi "S" (x. (result "S")))) (object-signature)
(mode holds (in 0) (sorts "S")) (infer holds --- (holds ("f" ("f" ("a")))))
(mode asks (in 0) (sorts "S")) (infer asks (($x "S")) (holds $x) --- (asks $x))
(mode at (in 0 1) (sorts (Pi "S" (x. "S")) "S")) (infer at (($g (Pi "S" (x. "S"))) ($x "S")) (holds (@apply $g $x)) --- (at $g $x))
(mode marked (in 0) (sorts "S")) (infer marked (($x "S")) (read (mark $x)) --- (marked $x))
(mode reads (in 0) (sorts "S")) (infer reads (($x "S")) (read (mark (@apply (x. x) ("a")))) --- (reads $x))
(mode one (in) (out)) (infer one (read (x. (@apply (y. y) x))) --- (one))
(admit put (read (put $x)) --- $x)
'''
A_POINT, AFTER_IT = '("a")', '("f" ("a"))'
SAME, NEXT = f'(@apply (x. x) {A_POINT})', f'(@apply (x. ("f" x)) {A_POINT})'
case('a line for what is asked as something to compute', (f'(asks {NEXT})', 'refused'), [given(f'(holds {AFTER_IT})')], 'answered',
     [given(f'(holds {A_POINT})')], page=FUNCTIONS)
case('a line for what an inference computes', (f'(at (x. ("f" x)) {A_POINT})', 'refused'), [given(f'(holds {AFTER_IT})')], 'answered',
     [given(f'(holds {A_POINT})')], page=FUNCTIONS)
case('a line in which something is left to compute', (f'(asks {A_POINT})', 'refused'), [given(f'(holds {SAME})')], 'answered',
     [given(f'(holds {NEXT})')], page=FUNCTIONS)
case('an atom in which something is left to compute', (f'(marked {A_POINT})', 'refused'), [fire(f'(put {mark(SAME)})')], 'answered',
     [fire(f'(put {mark(NEXT)})')], page=FUNCTIONS)
case('an atom for an inference with something to compute in its text', (f'(reads {A_POINT})', 'refused'), [fire(f'(put {mark(A_POINT)})')], 'answered',
     [fire(f'(put {mark(AFTER_IT)})')], page=FUNCTIONS)
case('an atom that is a function', ('(one)', 'refused'), [fire('(put (x. x))')], 'answered', [fire('(put (x. ("f" x)))')], page=FUNCTIONS)

# Collections. Their members have no order, and one of them alone is no collection.
BAGS = '''(budget 100000) (native-binder lam) (step one) (space multiset)
(collection "Par" bag (rest (HashBag "P")) (sort "P") flatten (unit ("Stop")))
(result-sort "Stop" "P") (result-sort "a" "P") (result-sort "b" "P") (telescope "f" (Pi ("P") (x. (result ("P"))))) (object-signature)
(mode holds (in 0) (sorts "P")) (infer holds --- (holds ("Stop")))
(mode asks (in 0) (sorts "P")) (infer asks (($x "P")) (holds $x) --- (asks $x))
(mode marked (in 0) (sorts "P")) (infer marked (($x "P")) (read (mark $x)) --- (marked $x))
(admit put (read (put $x)) --- $x)
'''
case('a line with the members in another order', (f'(asks ("Par" {A} {B}))', 'refused'), [given(f'(holds ("Par" {B} ("Par" {A} ("Stop"))))')], 'answered',
     [given(f'(holds ("Par" {B} {B}))')], page=BAGS)
case('a line with any member', (f'(asks ("Par" {A} {B}))', 'refused'), [given(f'(sequent (context (binding @1 ("P"))) (holds ("Par" @1 {B})))')], 'answered',
     [given(f'(sequent (context (binding @1 ("P"))) (holds ("Par" ("f" @1) {B})))')], page=BAGS)
case('an atom with the members in another order', (f'(marked ("Par" {A} {B}))', 'refused'), [fire(f'(put {mark(f"""("Par" {B} {A})""")})')], 'answered',
     [fire(f'(put {mark(f"""("Par" {B} {B})""")})')], page=BAGS)

# A free atom can stand only where the outermost question has it.
ATOMS = '''(budget 100000) (native-binder lam)
(telescope "a" (result "S")) (telescope "f" (Pi "S" (x. (result "S")))) (object-signature)
(mode free (in 0) (out 1) (sorts "S" "S")) (infer free --- (free ("f" $x) ((Free "S") "u")))
(mode uses (in 0) (sorts "S")) (infer uses (($x "S") ($y "S")) (free $x $y) --- (uses $x))
(mode beside (in 0 1) (sorts "S" "S")) (infer beside (($x "S") ($z "S")) (uses $x) --- (beside $x $z))
'''
WITH_ATOM, WITHOUT = ask('(beside ("f" ("a")) ((Free "S") "u"))', 'answered'), ask('(beside ("f" ("a")) ("a"))', 'refused')
course('an atom that the first question lacks', ATOMS, [WITHOUT, WITH_ATOM, WITHOUT], [WITH_ATOM] * 2)
course('an atom that the second question lacks', ATOMS, [WITH_ATOM, WITHOUT, WITH_ATOM], [WITHOUT] * 2)


UNBOUND_FACT = '(given unbound (fine $x))'


def check_open_input(runner, work):
    """A question can ask for a point. A given fact must already name one."""
    page = '''(budget 100) (step one) (object-signature)
(result-sort "P" "Sort") (result-sort "a" "P")
''' + sorted_modes('fine')
    question = '(ask t (fine $x))'
    commands = [question, UNBOUND_FACT, question, '(given point (fine ("a")))', question,
                '(query fine $x)', '(ask t (fine ("a")))']
    expected = [
        '(asked refused (terms t 1))',
        'error: 1:16: an argument here has no unknown',
        '(asked refused (terms t 1))',
        '(given point)',
        '(asked answered (terms t 1) (open arguments (instance ($x ("a")))))',
        '(answer fine arguments (instance ($x ("a"))) (evidence 1))',
        '(evidence 1 point (parents))',
        '(queried fine answered)',
        '(asked answered (terms t 1))',
    ]
    for way in WAYS:
        said = talk(runner, page, [(command, None) for command in commands], work, **way)
        assert said == expected, (way, said)


def check_restart_values(runner, work):
    """A search restarted without kept answers must pay for its candidate terms again."""
    page = '''(budget 60)
(result-sort "a" "S")
(mode ok (in 0) (sorts "S"))
(infer yes --- (ok ("a")))
(mode list (in) (out $x))
(infer from-ok (ok ("a")) --- (list ("a")))
(infer any --- (list $x))
'''
    known = '(ask known (ok ("a")))', '(asked answered (terms known 1))'
    # The unbounded conclusion of any exhausts the budget. Reusing the
    # discarded search's terms would let the retry give a fifth answer.
    listing = ('(ask t (list))',
               '(asked incomplete (terms t 1 "a" (app "@tuple" 1) (bound 0) (lam 3) (lam 2) (app "@apply" 2 2)) (2) (4) (5) (6))')
    for way in WAYS:
        for commands in ([listing], [known, listing]):
            said = talk(runner, page, commands, work, **way)
            assert said == [expected for _, expected in commands], (way, commands, said)


# ---- Random sessions with a model.
def write(fact): return f'({" ".join(fact)})'


class Session:
    """The model has the statements of the lines, what follows from another one, the atoms, and the points."""

    def __init__(self, seed, length=90):
        self.rng = random.Random(seed)
        self.points, self.undeclared = [A, B, C, D], ['("u")', '("v")']
        self.facts, self.lines, self.atoms = {('good', D), ('leads', D, A)}, [], Counter()
        self.all_successors, self.circular, self.asked, self.commands, self.changes = False, set(), [], [], []
        ways = {self.ask: 20, self.give: 3, self.give_with_hypothesis: 1, self.give_for_all: 0.1, self.give_with_absence: 0.2,
                self.change_atoms: 7, self.extend: 2, self.derive: 3, self.fail: 2}
        while len(self.commands) < length: self.rng.choices(list(ways), ways.values())[0]()
        self.last = [ask(write(question), self.said(*question)) for question in dict.fromkeys(self.asked)]
        self.commands += self.last

    def terms(self): return [*self.points, *map(after, self.points), *(after(after(x)) for x in self.points)]
    def term(self):
        """mostly one that a question has"""
        asked = [x for _, *terms in self.asked[-12:] for x in terms]
        return self.rng.choice(asked if asked and self.rng.random() < 0.6 else self.points if self.rng.random() < 0.8 else self.terms())


    def say(self, command, expected, changes=False):
        self.commands.append((command, expected))
        if changes: self.changes.append((command, expected))

    def holding(self, *assumed, perhaps=False):
        """all that holds, with what is assumed, or all that could hold as far as it is decided"""
        terms = self.terms()
        known = self.facts | set(assumed) | {('good', x) for x in terms if self.atoms[mark(x)]}
        if perhaps: known |= {('fine', x) for x in self.circular}
        if self.all_successors: known |= {('good', x) for x in terms if x.startswith('("s" ')}
        while True:
            leads, good = [fact[1:] for fact in known if fact[0] == 'leads'], {fact[1] for fact in known if fact[0] == 'good'}
            found = {conclusion for premise, conclusion in self.lines if premise in known}
            found |= {('good', x) for x, y in leads if y in good} | {('good', after(x)) for x in terms if x in good}
            found |= {(name, x) for x in good for name in ('fine', 'holds')} | {('special', x) for x in good if ('rare', x) in known}
            found |= {(name, *pair) for pair in leads for name in ('after', 'far', 'chosen')}
            found |= {('far', x, fact[2]) for x, y in leads for fact in known if fact[:2] == ('far', y)}
            found |= {('picks', fact[1]) for fact in known if fact[0] == 'fine'}
            found |= {('beside', x, y) for x in terms for y in terms if self.atoms[f'(pair {x} {y})'] and ('picks', x) in known}
            found |= {(name, fact[1]) for fact in known if fact[0] == 'beside' and ('rare', fact[2]) in known for name in ('whole', 'both')}
            if found <= known: return known
            known |= found

    def said(self, judgment, *terms):
        """what is said to a question, or None: the first of several answers can be any of them"""
        if judgment == 'some': return None
        if judgment in ('clean', 'safe'): return 'undecided' if self.circular else 'refused' if ('fine', *terms) in self.holding() else 'answered'
        if judgment == 'under': return 'answered' if ('holds', *terms) in self.holding(('knows', *terms)) else 'refused'
        if judgment == 'deep': return self.said_of_all(*terms)
        if judgment in ('beside', 'whole', 'both') and self.said('picks', *terms) == 'undecided': return 'undecided'   # their first premise
        if judgment == 'marked': values = [y for y in self.terms() if self.atoms[mark(y)]]
        elif judgment in ('after', 'far', 'beside'): values = [fact[2] for fact in self.holding() if fact[:2] == (judgment, *terms)]
        else:
            asked = (judgment, *terms)
            return 'answered' if asked in self.holding() else 'undecided' if asked in self.holding(perhaps=True) else 'refused'
        return ' '.join(['answered' if values else 'refused', *sorted(values)])

    def said_of_all(self, x):
        """whether this, its successor and so on are fine: that comes to no end if they are"""
        known, perhaps = self.holding(), self.holding(perhaps=True)
        while ('fine', x) in known:
            if ('good', x) in known: return 'incomplete'
            x = after(x)
        return 'undecided' if ('fine', x) in perhaps else 'refused'

    def ask(self):
        """a question, and mostly one that was asked before"""
        if self.rng.randrange(len(self.asked[-12:]) + 5) >= 5: question = self.rng.choice(self.asked[-12:])
        else:
            judgment = self.rng.choice(['fine', 'after', 'far', 'special', 'safe', 'holds', 'under', 'picks', 'beside', 'whole', 'both', 'marked', 'some', 'chosen', 'good', 'deep'])
            question = judgment, *(self.term() for _ in range({'marked': 0, 'chosen': 2}.get(judgment, 1)))
            self.asked.append(question)
        self.say(*ask(write(question), self.said(*question)))

    def statement(self):
        kind = self.rng.choice(['good', 'leads', 'leads', 'rare', 'rare', 'fine'])
        return (kind, self.term(), self.term()) if kind == 'leads' else (kind, self.term())

    def give(self):
        self.facts.add(fact := self.statement())
        self.say(*given(write(fact)), changes=True)

    def give_with_hypothesis(self):
        self.lines.append((self.statement(), self.statement()))
        self.say(*follows(*map(write, self.lines[-1])), changes=True)

    def give_with_absence(self):
        """something is fine if it is clean, so if it is not fine: this and all that asks for an absence stays open"""
        self.circular.add(x := self.term())
        self.say(*follows(f'(clean {x})', f'(fine {x})'), changes=True)

    def give_for_all(self):
        self.all_successors = True
        self.say(*for_all('(good ("s" @1))'), changes=True)

    def extend(self):
        """a constructor with statements, and every second time one of them is wrong or the constructor is there already"""
        expected = [new for new in self.undeclared if self.atoms[mark(new)] and new not in self.points]
        new, x = self.rng.choice(expected or [*self.undeclared, f'("n{len(self.commands)}")']), self.term()
        name = new[2:-2]
        says = [('good', new), ('leads', new, x), ('rare', new)][:self.rng.randrange(4)]
        if new in self.points or self.rng.random() < 0.5:
            wrong = f'(good {x})' if self.rng.random() < 0.5 else '(good ("nobody"))'
            self.say(*extend(name, *map(write, says), wrong, expected='error'))
        else:
            self.points.append(new)
            self.facts |= set(says)
            self.say(*extend(name, *map(write, says)), changes=True)

    def change_atoms(self):
        kind, x, y = self.rng.choice(['put', 'drop', 'move', 'promote']), self.term(), self.term()
        if kind == 'promote':
            said = self.said('fine', x)
            self.atoms[mark(x)] += said == 'answered'
            return self.say(*fire(f'(promote {x})', 'published' if said == 'answered' else said), changes=said == 'answered')
        one, two = self.rng.choice([mark(x), mark(x), f'(pair {x} {y})', mark(self.rng.choice(self.undeclared))]), self.rng.choice([mark(y), f'(pair {y} {x})'])
        present = [atom for atom, count in self.atoms.items() if count]
        if kind != 'put' and present and self.rng.random() < 0.8: one = self.rng.choice(present)
        done = kind == 'put' or self.atoms[one] > 0
        self.atoms[one] += done * (1 if kind == 'put' else -1)
        self.atoms[two] += done * (kind == 'move')
        self.say(*fire(f'({kind} {one}{" " + two if kind == "move" else ""})', 'published' if done else 'refused'), changes=done)

    def fail(self):
        """what is not read, or not formed"""
        self.say(*self.rng.choice([(UNBOUND_FACT, 'error'), ask('(nobody ("a"))', 'error'), ask('(fine ("nobody"))', 'error'), ask('(after)', 'error'),
                                   fire(f'(put {mark("$x")})', 'error'), fire(f'(good {A})', 'error'), (given('(good ("nobody"))')[0], 'error')]))

    def derive(self):
        """a derivation that rests on an absence, one with something assumed that no line says, or a question with its steps"""
        kind, x = self.rng.choice(['absence', 'lemma', 'query']), self.term()
        def step(judgment, context, how, parents=''): return f'(inference (sequent {MODES[judgment]} (arguments {x}) (context {context})) {how}{parents})'
        if kind == 'absence':
            said = {'answered': 'checked', 'refused': 'invalid', 'undecided': 'undecided'}[self.said('clean', x)]
            self.say(f'(proof (clean {x}) (derivation {step("clean", "", RULES["clean"])}))', said)
        elif kind == 'lemma':
            context = '(given (sequent (context (binding @1 ("P"))) (good @1)))'
            steps = f'{step("good", context, f"(hypothesis 1 {x})")} {step("fine", context, RULES["fine"], " (parents 1)")}'
            self.say(f'(lemma l{next(labels)} (derivation {steps}))', 'checked')
        else: self.say(f'(query (fine {x}))', self.said('fine', x))


# ---- Random pages in which the units say which answer comes first.
def page_with_choices(rng, first):
    """judgments with a colour for a number, whose inferences ask those before them. Without `first` they have all their answers."""
    page = f'''(budget {1500 if first else 200000})
(mode down (in $n) (first)) (infer down (down $n) --- (down ("s" $n))) (infer end --- (down ("z")))
(mode up (in $n) (first)) (infer up (up ("s" $n)) --- (up $n))
'''
    for i in range(5):
        def before(colour): return f'(j{rng.randrange(i)} $n {colour})'
        rules, colours = [], ('("red")', '("blue")', '("green")')
        for k in range(rng.choice([2, 2, 3])):
            colour, premises = rng.choice(colours), []
            for _ in range(rng.choice([0, 1, 1, 2])):
                kind = rng.randrange(13 if i else 5)
                if kind == 12: colour = '$c'
                premises.append('(down $n)' if kind < 4 else '(down ("y"))' if kind == 4 else '(up $n)' if kind == 5 else
                                f'(absent {before(rng.choice(colours))})' if kind < 8 else before(rng.choice(colours) if kind < 12 else '$c'))
            rules.append(f'(infer j{i}-{k} {" ".join(premises)} --- (j{i} $n {colour}))\n')
        allowed = ' '.join(f'(j{i}-{k} 40)' for k in range(len(rules)) if rng.random() < 0.7)
        # a circle, which the stack can close, or one behind an equation that it leaves to the queue
        if rng.random() < 0.3: rules.insert(0, f'(infer j{i}-round {rng.choice(["", "(= $x $y) (= $x $n) (= $y $n) "])}(j{i} $n $c) --- (j{i} $n $c))\n')
        wants = rng.random() < 0.8 and first
        page += f'(mode j{i} (in $n) (out $c){f" (first {allowed})" if wants else ""})\n' + ''.join(rules)
    return page


def check_choices(runner, work, pages=40):
    """What a session decides that has just begun is decided in the same way after other questions. And what is decided is
    what holds: that is what is said where no first answer is enough."""
    decided = 'answered', 'refused'
    for seed in range(pages):
        rng = random.Random(seed)
        questions = [ask(f'(down {FAR})', None)]
        while len(questions) < 9:
            questions.append(ask(f'(j{rng.randrange(5)} {rng.choice((NEAR, FAR, FAR))} {rng.choice(("red", "blue", "green")).join(("(\"", "\")"))})', None))
        page = page_with_choices(random.Random(seed), True)
        said = list(replies(talk(runner, page, questions, work)))
        holds = list(replies(talk(runner, page_with_choices(random.Random(seed), False), questions, work)))
        for question, after_others, right in zip(questions, said, holds, strict=True):
            alone, = replies(talk(runner, page, [question], work))
            what = seed, question[0], 'alone', alone, 'after others', after_others, 'without first answers', right
            assert alone not in decided or after_others == alone, what
            assert after_others not in decided or right not in decided or after_others == right, what


# ---- Why a question is refused.
# An inference for the one judgment has a premise for the other one, about the same points, and nothing else that can fail.
ONLY_PREMISE = {'fine': 'good', 'holds': 'good', 'picks': 'fine', 'safe': 'clean', 'after': 'leads', 'far': 'leads', 'some': 'leads'}


def refusals(said):
    """For each line (refusals VERDICT TERMS QUESTION ...) the verdict and the questions, with terms in place of their numbers."""
    answers = Answers()

    def written(form):
        head, *inside = parts(form)
        return f'({" ".join([head, *(written(part) if part[0] == "(" else answers.term(int(part)) for part in inside)])})'
    for line in said:
        if line.startswith(('(asked ', '(fired ', '(refusals ')):
            kind, verdict, table, *questions = parts(line)
            answers.entries |= dict(enumerate(parts(table)[3:], int(parts(table)[2])))
            if kind == 'refusals': yield verdict, [written(question) for question in questions]


def check_refusals(what, runner, page, commands, work):
    """Each question that is told to be refused behind another one is refused when it is asked by itself, and it is told once.
    The question itself is one of them if it is refused, and with a question the premise that it needs. What an absence asks
    is told as well. Which questions a search comes to is its own matter: each of the three ways is looked at by itself."""
    told = [command.startswith('(ask t ') and said not in ('error', 'incomplete', None) for command, said in commands]
    lines = [line for (command, _), tells in zip(commands, told) for line in [command, command.replace('(ask', '(refusals', 1)][:1 + tells]]
    ways = [refusals(talk(runner, page, [(line, None) for line in lines], work, **way)) for way in WAYS]
    alone = []
    for (command, said), tells in zip(commands, told):
        alone.append((command, said))
        asked, behind = command[len('(ask t '):-1], {}
        for verdict, refused in [next(way) for way in ways] if tells else []:
            assert verdict == said.split()[0] and len(set(refused)) == len(refused), (what, command, said, verdict, refused)
            assert (nameless(asked) in map(nameless, refused)) == (verdict == 'refused'), (what, command, verdict, refused)
            assert verdict != 'answered' or not asked.startswith('(safe ') or asked.replace('safe', 'fine') in refused, (what, command, refused)
            about = [parts(parts(question)[-1] if question.startswith('(sequent ') else question) for question in refused]
            for question, (judgment, *terms) in zip(refused, about):
                assert judgment not in ONLY_PREMISE or [ONLY_PREMISE[judgment], *terms] in about, (what, command, question, refused)
            behind |= dict.fromkeys(refused)
        alone += [(f'(ask u {question})', 'refused') for question in behind]
    for (command, said), reply in zip(alone, replies(talk(runner, page, alone, work)), strict=True):
        assert reply == said or not command.startswith('(ask u '), (what, command, reply)
    return len(alone) - len(commands)


# Questions about each point, where the premises are about a new name, and something is assumed about it.
BELOW_BINDERS = [ask(f'(ok {says})', said) for says, said in (
    (every(itself), 'answered'), (every(lambda x: f'("r" {x} {x})'), 'refused'), (every(lambda x: under(p(x), f'("r" {x} {x})')), 'refused'),
    (every(lambda x: under(p(x), under(p(A), lacks(p(x))))), 'refused'), (every(lambda x: under(p(x), lacks(itself(x)))), 'answered'),
    (every(lambda x: f'("all" (y. ("under" {p(x)} ("under" {p("y")} ("r" y {x})))))'), 'answered'), (under(p(A), NONE), 'refused'))]


# The number before zero is computed, and it is looked for by the inferences, since the premise of padded expects no number.
WITHOUT_LESS = [ask('(smaller ("Zero"))', 'refused'), ask(f'(smaller {ONE})', 'answered')]


def main():
    if len(sys.argv) < 2: sys.exit(__doc__)
    seeds = [int(seed) for seed in sys.argv[2:]] or range(40)
    runner = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        check_open_input(runner, work)
        check_restart_values(runner, work)
        for what, page, changed, beside in CASES:
            check((what, 'with a change'), runner, page, changed, work)
            check((what, 'with a change beside it'), runner, page, beside, work)
        asked, refused = 0, check_refusals('below binders', runner, STATEMENTS, BELOW_BINDERS, work)
        refused += check_refusals('numbers', runner, NUMBERS, WITHOUT_LESS, work)
        for seed in seeds:
            session = Session(seed)
            said = check(seed, runner, LOGIC, session.commands, work)
            # with the changes alone, without questions and without what has failed
            fresh = check((seed, 'fresh'), runner, LOGIC, session.changes + session.last, work)
            assert fresh[len(session.changes):] == said[-len(session.last):], (seed, 'a fresh session says something else')
            asked += len(session.commands)
            refused += check_refusals(seed, runner, LOGIC, session.commands, work)
        check_choices(runner, work)
    print(f'PASS: {len(CASES)} changes after which a question has another answer, each with one beside it, {asked} commands of {len(seeds)} random sessions, and {refused} questions that are refused behind others')


if __name__ == '__main__':
    main()
