#!/usr/bin/env python3
"""Asks the kernel of Dedukti about small random theories whose rules may
contradict each other.

    check_random_systems.py PROGRAM [--systems N] [--sums N] [--seed N] [--keep FOLDER]

Two terms are the same if a term can be reached from both. For small theories
all reachable terms can be computed, and this is done here, with nothing of
the kernel. So a wrong YES and a wrong NO are both found.

The generator keeps its original sampling order. The reference then
considers sums bound to repeated variables, including matches where
the second occurrence has a common reduct with the first.
"""

import argparse
import collections
import itertools
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

# A term is a tuple: a constant ('a',), a variable ('x',), a call ('h', t, u),
# or a sum ('p', part, part, ...) with its parts in order.
A, B, X = ('a',), ('b',), ('x',)
MOST_TERMS, LONGEST_TERM = 1500, 300


class TooMany(Exception):
    pass


Theory = collections.namedtuple('Theory', 'constants function sums')


def total(terms):
    parts = [p for t in terms for p in (t[1:] if t[0] == 'p' else (t,))]
    return ('p', *sorted(parts)) if len(parts) > 1 else parts[0]


def fill(term, value):
    if term == X:
        return value
    if term[0] == 'p':
        return total([fill(t, value) for t in term[1:]])
    return (term[0], *(fill(t, value) for t in term[1:]))


def written(term):
    if term[0] == 'p':
        text = written(term[-1])
        for part in reversed(term[1:-1]):
            text = f'(p {written(part)} {text})'
        return text
    return term[0] if len(term) == 1 else f'({" ".join([term[0], *map(written, term[1:])])})'


def pair_values(left, one, other):
    """What x is if the two patterns fit the two parts, None without x, False if they do not fit."""
    value = None
    for pattern, part in zip(left, (one, other)):
        if pattern == X:
            found = part
        elif pattern[0] == 'g':
            if part[0] != 'g':
                return False
            found = part[1]
        elif pattern == part:
            continue
        else:
            return False
        if value not in (None, found):
            return False
        value = found
    return value


def after_one_step(term, theory):
    if len(term) == 1:
        yield from theory.constants.get(term[0], ())
        return
    if term[0] == 'k':
        for pattern, right in theory.function:
            if pattern == X:
                yield fill(right, term[1])
            elif pattern[0] == 'g':
                if term[1][0] == 'g':
                    yield fill(right, term[1][1])
            elif pattern == term[1]:
                yield right
    parts = term[1:]
    if term[0] == 'p':
        for left, right in theory.sums:
            for i, one in enumerate(parts):
                for j, other in enumerate(parts):
                    value = pair_values(left, one, other) if i != j else False
                    if value is not False:
                        rest = [p for n, p in enumerate(parts) if n not in (i, j)]
                        yield total([right if value is None else fill(right, value), *rest])
    for i, part in enumerate(parts):
        for new in after_one_step(part, theory):
            changed = [*parts[:i], new, *parts[i+1:]]
            yield total(changed) if term[0] == 'p' else (term[0], *changed)


def reachable(term, theory, known):
    if term not in known:
        seen, waiting = {term}, [term]
        while waiting:
            for new in after_one_step(waiting.pop(), theory):
                if new not in seen:
                    seen.add(new)
                    waiting.append(new)
                    if len(seen) > MOST_TERMS or len(written(new)) > LONGEST_TERM:
                        raise TooMany
        known[term] = seen
    return known[term]


def random_term(rng, constants, depth, sums, variable=False, call=False):
    """CONSTANTS says how many of c0, c1, ... may occur."""
    def below():
        return random_term(rng, constants, depth - 1, sums, variable, call)
    kind = rng.random()
    if not depth or kind < .35:
        if variable and rng.random() < .6:
            return X
        return rng.choice([A, B, *((f'c{i}',) for i in range(constants))])
    if sums and kind < .6:
        return total([below() for _ in range(rng.choice([2, 2, 3]))])
    if .7 <= kind < .85:
        return 'h', below(), below()
    return ('k' if call and kind >= .85 else 'g'), below()


def random_theory(rng, sums):
    """The rules lead to earlier constants or to smaller terms, so that every computation ends."""
    count = rng.choice([1, 2, 3])
    constants = {f'c{i}': list(dict.fromkeys(random_term(rng, i, rng.choice([0, 1, 2]), sums)
                                             for _ in range(rng.choice([1, 2, 2, 3])))) for i in range(count)}
    function = []
    for _ in range(rng.choice([1, 2, 3])):
        pattern = rng.choice([X, A, B, ('g', X)])
        right = random_term(rng, count, rng.choice([0, 1, 2]), sums, variable=X in (pattern, pattern[-1]))
        if pattern[0] == 'g' and rng.random() < .4:
            right = rng.choice([('k', X), ('g', ('k', X))])
        function.append((pattern, right))
    pairs = []
    for _ in range(rng.choice([0, 1, 1, 2]) if sums else 0):
        left = rng.choice([(A, B), (A, A), (('g', X), B), (('g', X), X), (X, X)])
        some = left[0] in (X, ('g', X))
        pairs.append((left, X if left[0] == X and rng.random() < .25 else
                      rng.choice([A, B, X if some else A, X if left[0] == X else ('g', B)])))
    return Theory(constants, function, pairs), count


def theory_text(theory, sums):
    def bound(*patterns):
        return '[x]' if any(X in (p, p[-1]) for p in patterns) else '[]'
    lines = ['S : Type. a : S. b : S. g : S -> S. h : S -> S -> S.' + (' defac p [S].' if sums else '')]
    for name, results in theory.constants.items():
        lines.append(' '.join([f'def {name} : S.', *(f'[] {name} --> {written(r)}.' for r in results)]))
    lines.append(' '.join(['def k : S -> S.', *(f'{bound(p)} k {written(p)} --> {written(r)}.' for p, r in theory.function)]))
    lines += [f'{bound(*left)} p {written(left[0])} {written(left[1])} --> {written(right)}.' for left, right in theory.sums]
    return '\n'.join(lines) + '\n'


def questions(rng, theory, count, sums, wanted=40):
    known, asked = {}, []
    for _ in range(wanted):
        try:
            one = random_term(rng, count, rng.choice([1, 2, 3]), sums, call=True)
            ends = reachable(one, theory, known)
            other = random_term(rng, count, rng.choice([1, 2, 3]), sums, call=True)
            if rng.random() < .75:
                # most random terms differ, and so the other one is often taken from those that are the same
                near = [t for t in known if known[t] & ends] if rng.random() < .7 else ends
                other = rng.choice(sorted(near))
            asked.append((one, other, bool(ends & reachable(other, theory, known))))
        except TooMany:
            pass
    return asked


def partitions(parts):
    """Split a bag into two nonempty bags without numbering equal parts."""
    counts = collections.Counter(parts)
    choices = (range(n + 1) for n in counts.values())
    for selected in itertools.product(*choices):
        if 0 < sum(selected) < len(parts):
            left = collections.Counter(dict(zip(counts, selected)))
            yield total(left.elements()), counts - left


def repeated_reducts(theory, pairs):
    """Add the AC instances with repeated variables to the finite reference.

    A binding made at the first occurrence can be a whole sum. For
    the second occurrence a shared reduct suffices. The computation on
    that side can take place inside the surrounding term before firing.
    Enumerate reducts of the saved binding and subtract their parts
    from the other operands, preserving every unused occurrence.
    """
    rules = [(left[0], rhs) for left, rhs in theory.sums if left[1] == X]
    if not rules:
        return pairs

    def bindings(pattern, parts):
        if pattern == X:
            yield from partitions(parts)
        elif pattern == ("g", X):
            for i, part in enumerate(parts):
                if part[0] == "g":
                    yield part[1], collections.Counter(parts[:i] + parts[i + 1:])
        else:
            raise ValueError(f"unhandled repeated pattern {pattern}")

    def extra(term):
        parts = term[1:]
        if term[0] == "p":
            for pattern, rhs in rules:
                for x, available in bindings(pattern, parts):
                    for y in reach(x):
                        used = collections.Counter(y[1:] if y[0] == "p" else (y,))
                        if used <= available:
                            yield total([fill(rhs, x), *(available - used).elements()])
        for i, part in enumerate(parts):
            for reduced in extra(part):
                result = [*parts[:i], reduced, *parts[i + 1:]]
                yield total(result) if term[0] == "p" else (term[0], *result)

    known = {}

    def reach(start):
        if start in known:
            return known[start]
        seen, queue = {start}, [start]
        while queue:
            t = queue.pop()
            for u in itertools.chain(after_one_step(t, theory), extra(t)):
                if u not in seen:
                    if len(seen) == MOST_TERMS or len(written(u)) > LONGEST_TERM:
                        raise ValueError("the extended AC reference did not finish")
                    seen.add(u)
                    queue.append(u)
        known[start] = seen
        return seen

    # A syntactic derivation is still a derivation. Revisit all
    # negatives, keeping the very same question list and seed.
    return [(x, y, positive or bool(reach(x) & reach(y))) for x, y, positive in pairs]


def main():
    options = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    options.add_argument('program')
    options.add_argument('--systems', type=int, default=300, help='how many theories without sums')
    options.add_argument('--sums', type=int, default=60, help='how many with sums')
    options.add_argument('--seed', type=int, default=1)
    options.add_argument('--jobs', type=int, default=4, help='number of parallel checks')
    options.add_argument('--keep', help='a folder for the theories with a wrong answer')
    options = options.parse_args()

    def check(job):
        number, sums = job
        rng = random.Random(f'{options.seed} {number} {sums}')
        theory, count = random_theory(rng, sums)
        asked = repeated_reducts(theory, questions(rng, theory, count, sums))
        if not asked:
            raise ValueError(f'no finite observations for system {number}')
        text = theory_text(theory, sums) + ''.join(f'#CHECK {written(a)} == {written(b)}.\n' for a, b, _ in asked)
        path = os.path.join(folder, f'theory{number}{"sums" if sums else ""}.dk')
        with open(path, 'w', encoding='utf-8') as f:
            f.write(text)
        try:
            run = subprocess.run([os.path.abspath(options.program), '--lang', 'dedukti', path],
                                 stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=300)
            said, end = [line for line in run.stdout.splitlines() if line in ('YES', 'NO')], run.stdout[-200:] + run.stderr[-200:]
        except subprocess.TimeoutExpired:
            return asked, ['nothing in 5 minutes', text]
        if run.returncode or len(said) != len(asked):
            return asked, [f'exit {run.returncode}, {len(said)} answers to {len(asked)} questions: {end.strip()}', text]
        wrong = []
        for (a, b, same), answer in zip(asked, said):
            if same != (answer == 'YES'):
                wrong += [f'{written(a)} == {written(b)}: {answer}, but {"a" if same else "no"} term is reached from both', text]
        return asked, wrong

    jobs = [(i, False) for i in range(options.systems)] + [(i, True) for i in range(options.sums)]
    if not jobs or min(options.systems, options.sums) < 0 or options.jobs < 1:
        raise ValueError('choose nonnegative counts, at least one test and at least one worker')
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(options.jobs) as pool:
        results = list(pool.map(check, jobs))
    wrong = [r[1] for r in results if r[1]]
    for number, (what, text, *_) in enumerate(wrong):
        if number < 5:
            print(f'WRONG: {what}\n{text.split("#CHECK")[0]}')
        if options.keep:
            with open(os.path.join(options.keep, f'wrong{number}.dk'), 'w', encoding='utf-8') as f:
                f.write(text)
    print(f'{"FAIL" if wrong else "PASS"}: {sum(len(r[0]) for r in results)} equations in {len(jobs)} random theories, '
          f'{sum(s for r in results for *_, s in r[0])} hold, '
          f'{sum(len(w) // 2 for w in wrong)} wrong answers')
    return 1 if wrong else 0


if __name__ == '__main__':
    sys.exit(main())
