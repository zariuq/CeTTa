#!/usr/bin/env python3
"""Lines whose hypotheses are sequents: a right derivation beside each wrong one.

The logic below has statements that are never right. ("r" X X) is not, since its
only inference asks that the two differ. ("under" X ("lacks" X)) and
("under" X ("none")) are not, since they assume what the others want to be
absent. A derivation of one of them through a line may not be checked. The same
derivation of a statement that is right has to be.

What a session writes about a line can be given again and is the same line.

What a derivation assumes is gone when it has been checked, and so are the
statements of an extension that is refused. In random sessions of such commands
every verdict is that of a model, which knows the lines that stand. The answers
are the same where each question finds out by itself what it needs to know of
them (CETTA_CHECK=tcalc.shortcuts=reference).

usage: check_session_sequents.py RUNNER [SEED ...]
where RUNNER is tests/tcalc/tcalc_session_main.c, compiled."""
from pathlib import Path
import os
import random
import re
import subprocess
import sys
import tempfile

LOGIC = """(budget 1000000) (step one) (native-binder lam)
(result-sort "P" "Sort") (result-sort "T" "Sort")
(result-sort Arrow "Sort") (congruence Arrow 0 "Sort") (congruence Arrow 1 "Sort")
(result-sort "a" "P") (result-sort "b" "P") (result-sort "n" (Arrow ("P") ("T")))
(telescope "El" (Pi ("P") (x. (result "Sort"))))
(telescope "el" (Pi ("P") (x. (result ("El" x)))))
(telescope "p" (Pi ("P") (x. (result ("T")))))
(telescope "r" (Pi ("P") (x. (Pi ("P") (y. (result ("T")))))))
(telescope "same" (Pi "Sort" (A. (Pi A (x. (Pi A (y. (result ("T")))))))))
(telescope "all" (Pi (Arrow ("P") ("T")) (f. (result ("T")))))
(telescope "both" (Pi ("T") (x. (Pi ("T") (y. (result ("T")))))))
(telescope "under" (Pi ("T") (x. (Pi ("T") (y. (result ("T")))))))
(telescope "lacks" (Pi ("T") (x. (result ("T"))))) (result-sort "none" "T")
(mode more (in 0) (out) (sorts "T")) (family more more)
(mode ok (in 0) (out) (sorts "T")) (family ok ok)
(infer same (($A "Sort") ($x $A)) --- (ok ("same" $A $x $x)))
(infer differ (($x ("P")) ($y ("P"))) (check (apart $x $y)) --- (ok ("r" $x $y)))
(infer lacks (($x ("T"))) (absent (more $x)) --- (ok ("lacks" $x)))
(infer none (empty (more)) --- (ok ("none")))
(infer under (($x ("T")) ($y ("T"))) (with (more $x) (ok $y)) --- (ok ("under" $x $y)))
(infer all (($f (Arrow ("P") ("T")))) (fresh ($x ("P")) (ok (@apply $f $x))) --- (ok ("all" $f)))
"""
RULES = {name: number for number, name in enumerate(re.findall(r'\(infer (\w+)', LOGIC))}

# ---- Statements.
POINT, SAYS, MAP, FUNCTION = '("P")', '("T")', '(Arrow ("P") ("P"))', '(Arrow ("P") ("T"))'
A, B, NONE = '("a")', '("b")', '("none")'


def p(x): return f'("p" {x})'
def same(x, y): return f'("same" ("P") {x} {y})'
def itself(x): return same(x, x)
def from_a(x): return f'("r" {x} {A})'
def lacks(says): return f'("lacks" {says})'
def under(says, other): return f'("under" {says} {other})'
def both(says, other): return f'("both" {says} {other})'
def function(says): return f'(x. {says("x")})'
def every(says): return f'("all" {function(says)})'
def at(f, x): return f'(@apply {f} {x})'


# ---- Lines and derivations.
def bind(number, sort=POINT): return f'(binding @{number} {sort})'
def given(says, family='ok'): return f'(given ({family} {says}))'
def sequent(own, says): return f'(given (sequent (context {own}) (ok {says})))'
def line(label, *values): return f'(line {" ".join((label, *values))})'
def hypothesis(number, *values): return f'(hypothesis {" ".join(map(str, (number, *values)))})'
def assume(says, context, entry): return f'(assumption (sequent 1 (arguments {says}) (context {context})) {entry})'


def step(says, context, how, parents=(), new=None):
    """What an inference shows in a context. NEW is a number and how many names from there on are new."""
    how = how if how.startswith('(') else str(RULES[how])
    new = f' (fresh {new[0]} {new[1]})' if new else ''
    parents = f' (parents {" ".join(map(str, parents))})' if parents else ''
    return f'(inference (sequent 1 (arguments {says}) (context {context})) {how}{new}{parents})'


def told(label, context, says): return f'(given {label} (sequent (context {context}) (ok {says})))'
def lemma(label, *steps): return f'(lemma {label} (derivation {" ".join(steps)}))'
def proof(says, *steps): return f'(proof (ok {says}) (derivation {" ".join(steps)}))'


# ---- Cases: what is wrong, the lines before it, the wrong command and what may be said of it, and the right one.
CASES = []


def case(what, lines, wrong, verdicts, right): CASES.append((what, [*lines, wrong], verdicts.split(), [*lines, right]))


# What holds for all x is shown for a new name, and each hypothesis has new names of its own.
EACH = f'{bind(0, FUNCTION)} {sequent(bind(1), at("@0", "@1"))}'
ALL = told('all', EACH, '("all" @0)')
BOTH = told('both', f'{EACH} {bind(9, FUNCTION)} {sequent(bind(1), at("@9", "@1"))}', both('("all" @0)', '("all" @9)'))


def for_all(new):
    return proof(every(itself), step(itself('@0'), bind(0), 'same'), step(every(itself), '', line('all', function(itself)), [1], new))


def for_both(second, new):
    says = both(every(itself), every(itself))
    return proof(says, step(itself('@0'), bind(0), 'same'), step(itself(f'@{second}'), bind(second), 'same'),
                 step(says, '', line('both', function(itself), function(itself)), [1, 2], new))


case('no name is new', [ALL], for_all(None), 'invalid error', for_all((0, 1)))
case('two hypotheses have one new name', [BOTH], for_both(0, (0, 1)), 'invalid error', for_both(1, (0, 2)))

# A new name is in no value and in no assumption.
MAPS = told('maps', f'{bind(7, MAP)} {sequent(bind(1), same("@1", at("@7", "@1")))}', p(A))
KNOWN = f'{bind(0)} {given(p("@0"))}'


def maps(value): return proof(p(A), step(itself('@0'), bind(0), 'same'), step(p(A), '', line('maps', value), [1], (0, 1)))


case('a value has the new name', [MAPS], maps('(x. @0)'), 'invalid error undecided', maps('(x. x)'))
case('something is assumed about the new name', [ALL],
     lemma('l', assume(p('@0'), KNOWN, 2), step(every(p), KNOWN, line('all', function(p)), [1], (0, 1))), 'invalid',
     lemma('l', step(itself('@1'), f'{KNOWN} {bind(1)}', 'same'), step(every(itself), KNOWN, line('all', function(itself)), [1], (1, 1))))

# A line can use its hypothesis at a. So the step for it has to hold at a too, and not only for a new name.
AT_A = lemma('at-a', step(at('@0', A), EACH, hypothesis(2, A)))
AT_POINT = lemma('at-point', step(at('@0', '@5'), f'{EACH} {bind(5)}', hypothesis(2, '@5')))
ONE = f'{bind(3, SAYS)} {given("@3")}'
ITSELF = lemma('itself', assume('@3', ONE, 2))


def at_a(says, how, through=False):
    steps = [step(says('@0'), bind(0), how)]
    if through: steps.append(step(says('@0'), bind(0), line('itself', says('@0')), [1]))
    return proof(says(A), *steps, step(says(A), '', line('at-a', function(says)), [len(steps)], (0, 1)))


def at_a_point(says, how):
    return proof(says(A), step(says('@1'), bind(0) + bind(1), how), step(says('@0'), bind(0), line('at-point', function(says), '@0'), [1], (1, 1)),
                 step(says(A), '', line('at-a', function(says)), [2], (0, 1)))


case('a step holds for its own name only', [AT_A], at_a(from_a, 'differ'), 'undecided invalid', at_a(itself, 'same'))
case('and another line is cited between', [AT_A, ITSELF], at_a(from_a, 'differ', True), 'undecided invalid', at_a(itself, 'same', True))
case('and that has such a hypothesis too', [AT_A, AT_POINT], at_a_point(from_a, 'differ'), 'undecided invalid', at_a_point(itself, 'same'))

# What rests on an absence, or on having nothing, may not be used below more assumptions or names.
WITHIN = f'{ONE} {bind(4, SAYS)} {sequent(given("@3"), "@4")}'
CUT = lemma('cut', assume('@3', WITHIN, 2), step('@4', WITHIN, hypothesis(4), [1]))
OPEN = f'{bind(3, SAYS)} {bind(4, SAYS)} {sequent(bind(1), "@4")}'
UNDER = lemma('under', step('@4', f'{OPEN} {given("@3", "more")}', hypothesis(3, A)), step(under('@3', '@4'), OPEN, 'under', [1]))
FOR_ALL = lemma('for-all', assume('@3', f'{ONE} {bind(4)}', 2), step(every(lambda x: '@3'), ONE, line('all', '(x. @3)'), [1], (4, 1)))


def cut(says, how):
    whole = under(p(A), says)
    return proof(whole, step(says, '', how), assume(says, f'{given(says)} {given(p(A), "more")}', 1), step(whole, given(says), 'under', [2]),
                 step(whole, '', line('cut', says, whole), [1, 3]))


def below(says, how): return proof(under(p(A), says), step(says, bind(0), how), step(under(p(A), says), '', line('under', p(A), says), [1], (0, 1)))
def constant(says, how):
    return proof(every(lambda x: says), step(says, '', how), step(every(lambda x: says), '', line('for-all', says), [1]))


case('an absence is used below the assumption', [CUT], cut(lacks(p(A)), 'lacks'), 'undecided invalid', cut(itself(A), 'same'))
case('having nothing is used below an assumption', [CUT], cut(NONE, 'none'), 'undecided invalid', cut(itself(A), 'same'))
case('the step for a sequent rests on an absence', [UNDER], below(lacks(p(A)), 'lacks'), 'undecided invalid', below(itself(A), 'same'))
case('having nothing is used below a new name', [ALL, FOR_ALL], constant(NONE, 'none'), 'undecided invalid', constant(itself(A), 'same'))

# The names of a sequent have sorts, and its own hypotheses are shown.
OF_SORT = f"""{bind(1)} {sequent(bind(2, '("El" @1)'), p(A))}"""


def of_sort(value): return lemma('l', step(p(A), OF_SORT, hypothesis(2, value)))
def of_names(own): return told('l', sequent(own, p('@1')), p(A))
def shows(says):
    context = f'{sequent(given(p(A)), NONE)} {given(says)}'
    return lemma('l', assume(says, context, 2), step(NONE, context, hypothesis(1), [1]))


case('a value has another sort than the name', [], of_sort('("el" ("a"))'), 'invalid error', of_sort('("el" @1)'))
case('a name is used before it is bound', [], of_names(given(p('@1')) + bind(1)), 'error', of_names(bind(1) + given(p('@1'))))
case('a name is bound twice', [], of_names(bind(1) + bind(1)), 'error', of_names(bind(1) + bind(2)))
case('a name has no sort', [], of_names(bind(1, A)), 'error', of_names(bind(1)))
case('a hypothesis of a sequent is not shown', [], shows(p(B)), 'invalid error', shows(p(A)))

# A line that comes after a derivation counts for an absence, whatever the derivation had assumed in its place.
def more(label, says, own=''): return f'(given {label} (sequent (context {own}) (more {says})))'
def absent(says, *before): return proof(lacks(says), *before, step(lacks(says), '', 'lacks'))
def applied(f): return f'("all" (x. {at(f, "x")}))'


CITES = step(p(A), sequent(bind(1), p('@1')), hypothesis(1, A))
CITES_APPLIED = step(every(p), sequent(bind(1, FUNCTION), applied('@1')), hypothesis(1, function(p)))
AFTER = [absent(p(B), CITES), more('l', p(A))]
ALONE = '("all" @1)'
NAMED = [absent(p(B), CITES_APPLIED), more('l', applied('@1'), bind(1, FUNCTION) + given(ALONE, 'more')), more('k', '("all" ("n"))')]
case('a line is given after a derivation', AFTER, absent(p(A)), 'invalid', absent(p(B)))
case('and another one', [*AFTER, more('k', p(B))], absent(p(A)), 'invalid', absent(itself(A)))
case('and another one is asked for', [*AFTER, more('k', p(B))], absent(p(B)), 'invalid', absent(itself(A)))
case('the line has a function alone, too', NAMED, absent(applied('("n")')), 'invalid undecided', absent(every(p)))


# ---- Sessions in which lines come, are assumed for a while, and are refused.
class Session:
    """Commands, and what is answered to each. The model has the statements that are given, what follows from another
    one, and whether ("p" x) is given for all x."""

    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.points, self.labels = [A, B], 0
        self.given, self.follows, self.all_points = set(), [], False
        self.commands, self.answers = [], []
        for _ in range(16): self.next()

    def add(self, command, answer):
        self.commands.append(command)
        self.answers.append(answer)

    def statement(self):
        x, y = self.rng.choice(self.points), self.rng.choice(self.points)
        return self.rng.choice([p(x), p(x), p(x), itself(x), from_a(x), under(p(x), p(y)), NONE])

    def known(self, says):
        found = self.given | ({p(x) for x in self.points} if self.all_points else set())
        while new := {b for a, b in self.follows if a in found} - found: found |= new
        return says in found

    def assumed(self):
        """steps that cite what is only assumed in them, and sometimes one that is wrong"""
        x = self.rng.choice(self.points)
        steps = [CITES, CITES_APPLIED, step(p(x), sequent(bind(1), p(x)), hypothesis(1, x)),
                 step(p(x), f'{given(p(x))} {sequent(given(p(x)), p(x))}', hypothesis(2), [1])]
        some = self.rng.sample(steps[:3], self.rng.randint(0, 3))
        if self.rng.random() < 0.3: some = [assume(p(x), f'{given(p(x))} {sequent(given(p(x)), p(x))}', 1), steps[3], *some]
        wrong = self.rng.random() < 0.2
        if wrong: some.append(step(from_a(A), '', 'differ'))
        return some, wrong

    def next(self):
        kind, says = self.rng.choice(['given'] * 3 + ['ask'] * 3 + ['absent'] * 5 + ['lemma'] * 2 + ['extend'] * 2), self.statement()
        self.labels += 1
        label = f'l{self.labels}'
        if kind == 'given':
            if (how := self.rng.randrange(6)) == 0:
                self.all_points = True
                self.add(more(label, p('@1'), bind(1)), f'(given {label})')
            elif how < 3:
                premise = self.statement()
                self.follows.append((premise, says))
                self.add(more(label, says, given(premise, 'more')), f'(given {label})')
            else:
                self.given.add(says)
                self.add(more(label, says), f'(given {label})')
        elif kind == 'ask': self.add(f'(ask t (more {says}))', f'(asked {"answered" if self.known(says) else "refused"} ')
        elif kind == 'absent':
            steps, wrong = self.assumed()
            self.add(absent(says, *steps), f'(proof {"invalid" if wrong or self.known(says) else "checked"})')
        elif kind == 'lemma':
            wrong = self.rng.random() < 0.3
            self.add(lemma(label, *[step(from_a(A), '', 'differ')] * wrong, CITES), f'(lemma {label} {"invalid" if wrong else "checked"})')
        else:
            new, wrong = f'("c{self.labels}")', self.rng.random() < 0.5
            others = f'(more {itself(new)}) (more {p(A)})' if wrong else f'(more {itself(new)})'
            self.add(f'(extend (result-sort {new[1:-1]} "P") ((more {p(new)}) {others}))', 'error: ' if wrong else f'(extended {new[1:-1]})')
            if not wrong:
                self.points.append(new)
                self.given |= {p(new), itself(new)}


# ---- The names of a line, and what it says. The names of its hypotheses have other numbers than these.
WRITTEN = [
    ((), f'(context {sequent(given(p(A)), itself(A))}) (ok {p(A)})'),
    ((0,), f'(context {bind(0)} {sequent(bind(1), same("@0", "@1"))}) (ok {p("@0")})'),
    ((1,), f'(context {OF_SORT}) (ok {p("@1")})'),
    ((3, 8), f'(context {bind(3, FUNCTION)} {bind(8)} {sequent(bind(1) + bind(2) + given(at("@3", "@1")), at("@3", "@2"))} '
             f'{sequent(bind(9), at("@3", "@8"))}) (ok ("all" @3))'),
]


def talk(runner, commands, work, **environment):
    program, operations = work / 'logic.tcalc', work / 'commands'
    program.write_text(LOGIC)
    operations.write_text('\n'.join(commands) + '\n')
    done = subprocess.run([runner, program, operations], text=True, capture_output=True, timeout=600, env={**os.environ, **environment})
    said = done.stdout.splitlines()
    assert len(said) == len(commands), (commands, done.returncode, said, done.stderr)
    return said


def verdict(said):
    if said.startswith('error'): return 'error'
    word = re.fullmatch(r'\((?:lemma|proof) .*?(checked|invalid|undecided|incomplete|needs-obligations)\)', said)
    return word[1] if word else 'checked' if said.startswith('(given ') else said


def main():
    if len(sys.argv) < 2: sys.exit(__doc__)
    seeds = [int(seed) for seed in sys.argv[2:]] or range(40)
    runner = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for what, wrong, verdicts, right in CASES:
            *before, last = map(verdict, talk(runner, right, work))
            assert last == 'checked' and set(before) <= {'checked'}, (what, 'the right one', last, before)
            *before, last = map(verdict, talk(runner, wrong, work))
            assert last in verdicts and set(before) <= {'checked'}, (what, last, before)
        for names, says in WRITTEN:
            first = talk(runner, [f'(given l (sequent {says}))', '(line l)'], work)[-1]
            written = first.removeprefix('(line l ')[:-1]
            again = talk(runner, [f'(given l {written})', '(line l)'], work)[-1]
            assert first.startswith('(line l (sequent ') and first == again, (says, first, again)
            bound = [int(n) for n in re.findall(r'\(binding @(\d+)', written)]
            assert [bound.count(n) for n in names] == [1] * len(names), (says, 'a hypothesis has a name of the line', written)
        for seed in seeds:
            session = Session(seed)
            said = talk(runner, session.commands, work)
            for command, expected, got in zip(session.commands, session.answers, said):
                assert got.startswith(expected), (seed, command, expected, got)
            alone = talk(runner, session.commands, work, CETTA_CHECK='tcalc.shortcuts=reference')
            assert alone == said, (seed, 'each question by itself', next(three for three in zip(session.commands, said, alone) if three[1] != three[2]))
    print(f'{len(CASES)} wrong derivations with lines whose hypotheses are sequents, each beside a right one, and {len(WRITTEN)} lines written and read; '
          f'{len(seeds)} random sessions answer as their lines say')


if __name__ == '__main__':
    main()
