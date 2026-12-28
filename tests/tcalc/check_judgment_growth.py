#!/usr/bin/env python3
"""How the work of a question about judgments grows with its size.

A rule that waits for a judgment goes on when the reply comes. So n premises
cost n replies, and not n times all that was found before. An answer goes to
those who asked for it, and a part of a term is compared with the rules that
can fit it. A reply is passed on at once, however much else the search has
begun. Each family below makes a question of two sizes. The answer has to be
right at both, and the units of work must grow at most like the size, give or
take a half, or stay the same where the size only adds what the question does
not touch. Units of work do not depend on time or load.

A listing without end goes on as well. However many proofs of its first
answers it has, more work finds further answers.

usage: check_judgment_growth.py CETTA WORK [FAMILY ...]"""
import re
import subprocess
import sys
from pathlib import Path

SIZES = 32, 64  # unless a family says otherwise
LINEAR, FLAT = 3.0, 1.5
FAMILIES = {}

HEAD = ''.join(f'(result-sort "{name}" "Name") ' for name in ['a'] + [f'c{i}' for i in range(2 * max(SIZES))]) + '''
(result-sort "Yes" "T")
(result-sort "Ask" "T") (congruence "Ask" 0 "Name")
(result-sort "Got" "T") (congruence "Got" 0 "Name")
(result-sort "Z" "N") (result-sort "S" "N") (congruence "S" 0 "N")
(result-sort "Walk" "T") (congruence "Walk" 0 "N")
(result-sort "Both" "T") (congruence "Both" 0 "Name") (congruence "Both" 1 "N")
(mode distinct (in 0 1) (out) (sorts "Name" "Name"))
(infer Distinct (($a "Name") ($b "Name")) (check (apart $a $b)) --- (distinct $a $b))
(rewrite "Walk on" (at "T" ("Walk" ("S" $n)) ~> ("Yes") (when (step "T" ("Walk" $n) ("Yes")))))
(rewrite "Arrive" (at "T" ("Walk" ("Z")) ~> ("Yes")))
'''


def family(growth, sizes=SIZES, limit=400000000):
    def add(make):
        FAMILIES[make.__name__] = (make, growth, sizes, limit)
        return make
    return add


def nat(n):
    return '("S" ' * n + '("Z")' + ')' * n


def distinct_from(n):
    return ' '.join(f'(relation "distinct" (sorts "Name" "Name") $x ("c{i}"))' for i in range(n))


def shrinking_state(cetta, work):
    """Each step cites one answer. The untouched tail carries no citations."""
    spent = []
    for n in (128, 256):
        path = work / f'shrinking_{n}.tcalc'
        path.write_text(f'''{HEAD}
(step one)
(rewrite "Peel" (at "T" ("Both" $x ("S" $n)) ~> ("Both" $x $n)
  (when {distinct_from(1)})))
("Both" ("a") {nat(n)})''')
        text = subprocess.check_output([cetta, '--lang', 'tcalc', '--profile', 'observe=final;budget=1000000', path],
                                       text=True)
        end = re.search(r'\(explored \(states (\d+)\) \(work (\d+)\) \(finished true\) \(cycle false\)\)', text)
        assert end and int(end[1]) == n + 1 and '(state ("Both" ("a") ("Z")))' in text, text[-300:]
        spent.append(int(end[2]))
    assert spent[1] <= LINEAR * spent[0], spent


@family(LINEAR)
def premises_that_are_judgments(n):
    return f'''(rewrite "Rule" (at "T" ("Ask" $x) ~> ("Yes") (when {distinct_from(n)})))
(successors "T" ("Ask" ("a")))''', ['("Yes")']


@family(FLAT)
def premises_beside_a_long_walk(n):
    return f'''(rewrite "Rule" (at "T" ("Both" $x $n) ~> ("Yes")
  (when (step "T" ("Walk" $n) ("Yes")) {distinct_from(n)})))
(successors "T" ("Both" ("a") {nat(max(SIZES))}))''', ['("Yes")']


@family(LINEAR)
def steps_that_wait_for_the_next(n):
    return f'(successors "T" ("Walk" {nat(n)}))', ['("Yes")']


@family(LINEAR)
def replies_to_one_premise(n):
    known = ' '.join(f'(infer Known{i} --- (known ("c{i}")))' for i in range(n))
    return f'''(mode known (in) (out 0) (sorts "Name")) {known}
(rewrite "Rule" (at "T" ("Ask" $x) ~> ("Got" $y) (when (relation "known" (sorts "Name") $y))))
(successors "T" ("Ask" ("a")))''', [f'("Got" ("c{i}"))' for i in range(n)]


@family(FLAT)
def rules_for_other_terms(n):
    others = ' '.join(f'''(result-sort "H{i}" "T") (congruence "H{i}" 0 "Name")
(rewrite "Other{i}" (at "T" ("H{i}" $x) ~> ("Yes")))''' for i in range(n))
    return f'{others}\n(successors "T" ("Walk" {nat(min(SIZES))}))', ['("Yes")']


@family(FLAT, sizes=(2, 3), limit=1000000)
def replies_beside_endless_spellings(n):
    """Each law undo(do(x)) = x gives a term ever more spellings, and all of them are looked at. The claim needs
    two replies about its own term. The first comes late, when the search has many other terms before it."""
    laws = ' '.join(f'''(result-sort "do{i}" "T") (congruence "do{i}" 0 "T")
(result-sort "undo{i}" "T") (congruence "undo{i}" 0 "T") (context "undo{i}" 0)
(equation "undone{i}" ("undo{i}" ("do{i}" $x)) = $x)''' for i in range(n))
    return f'''{laws}
(result-sort "one" "T") (result-sort "two" "T") (result-sort "mark" "T") (congruence "mark" 0 "T")
(rewrite "Move" (at "T" ("do0" ("one")) ~> ("two")))
(rewrite "Mark" (at "T" $x ~> ("mark" $y)
  (when (relation "moves" (sorts "T" "T") $x $z) (relation "same" (sorts "T" "T") $x $y))))
(mode moves (in 0) (out 1) (sorts "T" "T") (observe ~>))
(mode same (in 0) (out 1) (sorts "T" "T"))
(infer Same (($x "T")) --- (same $x $x))
(prove "T" ("one") ~> ("mark" ("one")))''', 'proved'


def feeding_itself(cetta, path, limit):
    """The different steps of a term that has endlessly many spellings, and that may step to itself if it has a step.
    So each step that is listed brings further proofs of the ones before."""
    path.write_text(f'''(budget {limit})
(result-sort "one" "T") (result-sort "two" "T") (result-sort "do" "T") (congruence "do" 0 "T")
(result-sort "undo" "T") (congruence "undo" 0 "T") (context "undo" 0)
(equation "undone" ("undo" ("do" $x)) = $x)
(rewrite "Move" (at "T" ("do" ("one")) ~> ("two")))
(rewrite "Stay" (at "T" $x ~> $x (when (relation "moves" (sorts "T" "T") $x $y))))
(mode moves (in 0) (out 1) (sorts "T" "T") (observe ~>))
(derive moves ("one"))
''')
    r = subprocess.run([str(cetta), '--lang', 'tcalc', str(path)], capture_output=True, text=True)
    return {first_term(line[len('(answer moves '):]) for line in r.stdout.split('\n') if line.startswith('(answer moves ')}


def ask(cetta, path):
    r = subprocess.run([str(cetta), '--lang', 'tcalc', str(path)], capture_output=True, text=True)
    found = [first_term(line[len('(successor '):]) for line in r.stdout.split('\n') if line.startswith('(successor ')]
    end = re.search(r'\((?:successors|proof) (\w+) \(work (\d+)\)\)', r.stdout)
    if not end:
        raise SystemExit(f'{path.name}: no answer\n{r.stdout[-400:]}{r.stderr[-400:]}')
    return sorted(found) if end[1] == 'complete' else end[1], int(end[2])


def first_term(text):
    depth = 0
    for i, c in enumerate(text):
        depth += (c == '(') - (c == ')')
        if not depth:
            return text[:i + 1]
    return text


def main():
    cetta, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    work.mkdir(parents=True, exist_ok=True)
    wrong = []
    for name, (make, growth, sizes, limit) in FAMILIES.items():
        if sys.argv[3:] and name not in sys.argv[3:]:
            continue
        units = []
        for n in sizes:
            text, expected = make(n)
            expected = sorted(expected) if isinstance(expected, list) else expected
            path = work / f'{name}_{n}.tcalc'
            path.write_text(f'(budget {limit})\n{HEAD}{text}\n')
            found, spent = ask(cetta, path)
            if found != expected:
                wrong.append(f'{name} at {n}: {found}, expected {expected}')
            units.append(spent)
        if units[1] > growth * units[0]:
            wrong.append(f'{name}: {units[0]} units at {sizes[0]}, {units[1]} at {sizes[1]}, '
                         f'{units[1] / units[0]:.1f} times as much where at most {growth} was expected')
    if not sys.argv[3:]:
        shrinking_state(cetta, work)
        few, many = (feeding_itself(cetta, work / f'feeding_itself_{limit}.tcalc', limit) for limit in (10000, 100000))
        if not few or not few <= many or len(many) <= len(few):
            wrong.append(f'feeding_itself: {len(few)} different answers with 10000 units, {len(many)} with 100000')
    if wrong:
        raise SystemExit('\n'.join(wrong))
    print('The work for a question about judgments grows no faster than the question.')


if __name__ == '__main__':
    main()
