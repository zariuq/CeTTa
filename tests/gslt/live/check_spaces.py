#!/usr/bin/env python3
"""Random spaces, and what lib/gslt/petta/live.metta answers about them.

    check_spaces.py CETTA [--dialect petta|he] [--seed N] [--spaces N] [--questions N]
    check_spaces.py CETTA --language [--seed N] [--spaces N] [--questions N]

The first form asks for steps and types modulo the equations of a space. The right
answers are worked out here, in another way: equals are replaced by equals in a term,
in both directions, until no new term comes, and rewrites and types are tried on each
of them. Between the questions atoms of every kind come, go and come back.

The second form asks for calls of random programs by the definition of a small
language that says the same as PeTTa. The right answers are those of the space
itself. Between the questions equations and data come and go.

Answers are compared as bags. A difference is printed with the whole space.
"""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
IMPORT = '!(import! &self "%s/lib/gslt/petta/live.metta")' % ROOT


def text(t):
    return t if isinstance(t, str) else '(' + ' '.join(text(x) for x in t) + ')'


def read(source):
    tokens = source.replace('(', ' ( ').replace(')', ' ) ').split()

    def term(i):
        if tokens[i] != '(':
            return tokens[i], i + 1
        items, i = [], i + 1
        while tokens[i] != ')':
            item, i = term(i)
            items.append(item)
        return tuple(items), i + 1
    return term(0)[0]


def strings(printed):
    """The texts in a printed expression of texts."""
    return [s.replace('\\"', '"').replace('\\\\', '\\') for s in re.findall(r'"((?:[^"\\]|\\.)*)"', printed)]


def variable(t):
    return isinstance(t, str) and t.startswith('$')


def variables(t):
    if isinstance(t, str):
        return {t} if variable(t) else set()
    return set().union(*[variables(x) for x in t]) if t else set()


# ---- the theory of a space ----

class TooManyTerms(Exception):
    pass


class Theory:
    """Terms are words and tuples of terms. Equations are pairs of terms without variables."""

    def __init__(self, equations):
        self.pairs = [p for a, b in equations for p in ((a, b), (b, a))]
        self.classes = {}

    def neighbours(self, t, head=False):
        """The terms that one equation makes of t at one place. At a head stands a word."""
        for a, b in self.pairs:
            if t == a and (not head or isinstance(b, str)):
                yield b
        if not isinstance(t, str):
            for i, x in enumerate(t):
                for y in self.neighbours(x, head=(i == 0)):
                    yield t[:i] + (y,) + t[i + 1:]

    def equal(self, t):
        if t not in self.classes:
            seen, todo = {t}, [t]
            while todo:
                for n in self.neighbours(todo.pop()):
                    if n not in seen:
                        if len(seen) > 150:
                            raise TooManyTerms
                        seen.add(n)
                        todo.append(n)
            for x in seen:
                self.classes[x] = frozenset(seen)
        return self.classes[t]

    def name(self, t):
        """One of the terms that are equal to t, the same for all of them."""
        return min(self.equal(t), key=lambda x: (len(text(x)), text(x)))

    def match(self, p, t, found):
        """The values of the variables, by name, with which p is t as it is written."""
        if variable(p):
            value = self.name(t)
            if found.get(p, value) == value:
                yield {**found, p: value}
        elif isinstance(p, str) or isinstance(t, str):
            if p == t:
                yield found
        elif len(p) == len(t):
            yield from self.fields(p, t, 0, found)

    def fields(self, p, t, i, found):
        if i == len(p):
            yield found
            return
        for u in ([t[i]] if i == 0 else self.equal(t[i])):
            for more in self.match(p[i], u, found):
                yield from self.fields(p, t, i + 1, more)

    def matches(self, p, t, found):
        """The same modulo the equations, each once."""
        seen = set()
        for u in self.equal(t):
            for more in self.match(p, u, found):
                key = tuple(sorted(more.items()))
                if key not in seen:
                    seen.add(key)
                    yield more


def put(p, values):
    return values.get(p, p) if isinstance(p, str) else tuple(put(x, values) for x in p)


def steps(term, rewrites, theory):
    return [theory.name(put(right, values)) for left, right in rewrites for values in theory.matches(left, term, {})]


def types(term, assignments, theory, known):
    """One for each way to derive it."""
    key = theory.name(term)
    if key in known:
        return known[key]
    answers = []
    for subject, type_ in assignments:
        if subject in theory.equal(term):
            answers.append(theory.name(type_))
        if isinstance(subject, str) and not isinstance(type_, str) and type_[0] == '->':
            calls = {tuple(theory.name(x) for x in t[1:]) for t in theory.equal(term)
                     if not isinstance(t, str) and t[0] == subject and len(t) == len(type_) - 1}
            for operands in calls:
                found = [{}]
                for wanted, operand in zip(type_[1:-1], operands):
                    given = types(operand, assignments, theory, known)
                    found = [more for values in found for g in given for more in theory.matches(wanted, g, values)]
                answers += [theory.name(put(type_[-1], values)) for values in found]
    known[key] = answers
    return answers


# ---- random spaces ----

class Spaces:
    def __init__(self, rng):
        self.rng = rng

    def term(self, constants, functions, depth, names=()):
        r = self.rng
        if depth == 0 or r.random() < 0.35:
            return r.choice(list(names)) if names and r.random() < 0.5 else r.choice(constants)
        f = r.choice(list(functions))
        return (f,) + tuple(self.term(constants, functions, depth - 1, names) for _ in range(functions[f]))

    def new(self):
        r = self.rng
        constants, functions = ['a', 'b', 'c', 'd'], {'f': 1, 'g': 2, 'h': 2, 'k': 1}
        equations = []
        # equal functions, equal constants, and constants for terms, without a circle
        for i in range(r.randint(0, 2)):
            old = r.choice(list(functions))
            functions['F%d' % i] = functions[old]
            equations.append(('F%d' % i, old))
        for i in range(r.randint(0, 2)):
            equations.append(('C%d' % i, r.choice(constants)))
            constants.append('C%d' % i)
        for i in range(r.randint(0, 2)):
            f = r.choice(list(functions))
            equations.append(('D%d' % i, (f,) + tuple(self.term(constants, functions, 1) for _ in range(functions[f]))))
            constants.append('D%d' % i)
        equations = [e if r.random() < 0.5 else e[::-1] for e in equations]
        rewrites = []
        for _ in range(r.randint(3, 7)):
            f = r.choice(list(functions))
            left = (f,) + tuple(self.term(constants, functions, 1, ('$x', '$y')) for _ in range(functions[f]))
            right = self.term(constants, functions, 2, sorted(variables(left)))
            if r.random() < 0.2:
                left, right = ('$h',) + left[1:], ('seen', '$h')
            rewrites += [(left, right)] * (2 if r.random() < 0.1 else 1)
        rewrites += [(c, self.term(constants, functions, 1)) for c in constants if r.random() < (0.6 if c[0] == 'D' else 0.1)]
        kinds = ['T', 'U', 'V']
        if r.random() < 0.4:
            kinds.append('W')
            equations.append(r.choice([('W', 'T'), ('U', 'W')]))
        assignments = [(c, r.choice(kinds + [('List', r.choice(kinds))])) for c in constants if r.random() < 0.7]
        for f, n in functions.items():
            if r.random() < 0.85:
                if r.random() < 0.3:
                    type_ = ('->',) + tuple(r.choice(['$a', ('List', '$a')]) for _ in range(n)) + (('List', '$a'),)
                else:
                    type_ = ('->',) + tuple(r.choice(kinds) for _ in range(n)) + (r.choice(kinds + [('List', r.choice(kinds))]),)
                assignments.append((f, type_))
        if r.random() < 0.3:
            assignments.append((self.term(constants, functions, 1), r.choice(kinds)))
        return constants, functions, {'=e': equations, '=': rewrites, ':': assignments}

    def question(self, constants, functions, parts, q):
        r = self.rng
        pair = r.choice(parts['=e']) if parts['=e'] else ()
        whole = [m for m in pair if not isinstance(m, str)]
        small = [m for m in pair if m in constants]
        if q % 3 == 0 and whole and small and r.random() < 0.5:
            # the front of a term that has a name, with the name inside
            return whole[0][:1] + tuple(r.choice(small + list(whole[0][1:])) for _ in whole[0][1:])
        if q % 3 == 0 and whole + small:
            return r.choice(whole + small)
        if q % 3 == 1 and parts['=']:
            left = r.choice(parts['='])[0]
            term = put(left, {v: self.term(constants, functions, 1) for v in variables(left) - {'$h'}})
            heads = [f for f, n in functions.items() if not isinstance(term, str) and n == len(term) - 1]
            return put(term, {'$h': r.choice(heads or ['f'])})
        return self.term(constants, functions, 3)


def may_unify(a, b):
    if variable(a) or variable(b):
        return True
    if isinstance(a, str) or isinstance(b, str):
        return a == b
    return len(a) == len(b) and all(may_unify(x, y) for x, y in zip(a, b))


def spaces_file(rng, spaces, questions):
    maker, lines, asked = Spaces(rng), [
        IMPORT, '(: ask (-> Atom Atom Atom %Undefined%))',
        '(: text-of (-> Atom %Undefined%))',
        '(= (text-of $answer) (case $answer (((quote $atom) (repr $atom)) ($other (repr $other)))))',
        '(= (ask $n $space $question) (let $all (collapse (let $answer (live:answers $space page $question) (text-of $answer))) (println! (answer $n $all))))'], []
    for s in range(spaces):
        constants, functions, parts = maker.new()
        lines.append('!(bind! &s%d (new-space))' % s)
        atoms = [(kind, atom) for kind in parts for atom in parts[kind]]
        rng.shuffle(atoms)
        lines += ['!(add-atom &s%d (%s %s %s))' % (s, kind, text(a), text(b)) for kind, (a, b) in atoms]
        gone, theory, known = [], Theory(parts['=e']), {}
        for q in range(questions):
            while q and rng.random() < 0.4:
                if rng.random() < 0.25:
                    lines.append('!(add-atom &s%d (seen %d %s))' % (s, q, text(maker.term(constants, functions, 1))))
                elif gone and rng.random() < 0.6:
                    kind, atom = gone.pop(rng.randrange(len(gone)))
                    parts[kind].append(atom)
                    lines.append('!(add-atom &s%d (%s %s %s))' % (s, kind, text(atom[0]), text(atom[1])))
                else:
                    kind = rng.choice([k for k in parts if parts[k]])
                    atom = rng.choice(parts[kind])
                    # PeTTa takes away every atom that unifies with this one, and has an
                    # error for an equation with a variable at its head.
                    if '$h' not in variables(atom[0]) and sum(may_unify(atom, other) for other in parts[kind]) == 1:
                        parts[kind].remove(atom)
                        gone.append((kind, atom))
                        lines.append('!(remove-atom &s%d (%s %s %s))' % (s, kind, text(atom[0]), text(atom[1])))
                theory, known = Theory(parts['=e']), {}
            term = maker.question(constants, functions, parts, q)
            there = ' '.join('(%s %s %s)' % (k, text(a), text(b)) for k in parts for a, b in parts[k])
            for judgment in ('step', 'type'):
                try:
                    right = steps(term, parts['='], theory) if judgment == 'step' else types(term, parts[':'], theory, known)
                except TooManyTerms:
                    continue
                lines.append('!(ask %d &s%d (%s %s))' % (len(asked), s, judgment, text(term)))
                asked.append(('(%s %s)' % (judgment, text(term)), sorted(map(text, right)), theory, there))
    return lines, asked


def judge_spaces(asked, n, printed):
    question, right, theory, there = asked[n]
    if 'gslt:invalid' in printed:
        return 'refused', '%s\n  %s\n  %s' % (question, printed, there)
    given = sorted(text(theory.name(read(x))) for x in strings(printed))
    return 'the same' if given == right else 'different', '%s\n  right %s\n  given %s\n  %s' % (question, right, given, there)


# ---- random programs ----

class Programs:
    """Function i calls only functions after it, so every call ends."""

    def __init__(self, rng, count):
        self.rng, self.count, self.simple = rng, count, range(2 * count // 3, count)
        self.operands = [1 if i in self.simple else rng.randint(0, 2) for i in range(count)]

    def data(self, names, depth=1):
        r = self.rng
        if names and r.random() < 0.45:
            return r.choice(names)
        if depth == 0 or r.random() < 0.6:
            return r.choice(['a', 'b', 'c', '1', '2', '7'])
        return (r.choice(['Pair', 'Box']),) + tuple(self.data(names, depth - 1) for _ in range(2))

    def body(self, i, names, depth):
        r = self.rng
        later = range(i + 1, self.count)
        simple = [j for j in later if j in self.simple]
        k = r.random()
        if depth == 0 or not later or k < 0.15:
            return self.data(names)
        if k < 0.45:
            j = r.choice(later)
            return ('f%d' % j,) + tuple(self.body(j, names, depth - 1) if r.random() < 0.4 else self.data(names) for _ in range(self.operands[j]))
        if k < 0.6:
            return ('if', ('==', self.data(names, 0), self.data(names, 0)), self.body(i, names, depth - 1), self.body(i, names, depth - 1))
        if k < 0.7:
            return ('let', '$n%d' % depth, self.body(i, names, depth - 1), self.body(i, names + ['$n%d' % depth], depth - 1))
        if k < 0.8 or not simple:
            return ('superpose', (self.data(names), self.data(names)))
        if k < 0.9:
            # a name that the program reads and applies
            return ('match', '&k', ('handler', '$h'), ('$h', self.data(names, 0)))
        if k < 0.95:
            return ('match', '&k', ('row', self.data(names, 0), '$r'), '$r')
        return ('apply', 'f%d' % r.choice(simple), self.data(names, 0))

    def equation(self, i):
        r, names, inputs = self.rng, [], []
        for n in range(self.operands[i]):
            if r.random() < 0.6:
                inputs.append('$x%d' % n)
                names.append('$x%d' % n)
            elif r.random() < 0.7:
                inputs.append(r.choice(['a', '1']))
            else:
                inputs.append(('Pair', '$p%d' % n, '$q%d' % n))
                names += ['$p%d' % n, '$q%d' % n]
        return ('=', ('f%d' % i,) + tuple(inputs), self.body(i, names, 2))


def programs_file(rng, spaces, questions):
    lines, asked = [
        IMPORT, '!(let $d (gslt:definition-of "tests/gslt/petta/Programs.module" "Small" LNil) (live:language small $d))',
        '(: ask (-> Atom Atom %Undefined%))',
        '(= (ask $n $question) (let* (($a (collapse (let $x (live:answers &k small $question) (repr $x)))) ($b (collapse (let $y (metta $question %Undefined% &k) (repr $y))))) (println! (answer $n ($a $b)))))'], []
    for _ in range(spaces):
        maker = Programs(rng, 6)
        there = [('=', ('apply', '$f', '$x'), ('$f', '$x'))]
        there += [maker.equation(i) for i in range(6) for _ in range(rng.randint(1, 2))]
        there += [('handler', 'f%d' % rng.choice(maker.simple)), ('row', 'a', 'found'), ('row', '1', 'f%d' % rng.choice(maker.simple))]
        lines += ['!(bind! &k (new-space))'] + ['!(add-atom &k %s)' % text(a) for a in there]
        gone = []
        for q in range(questions):
            k, new = rng.random() if q else 1, None
            if k < 0.3:
                new = maker.equation(rng.randrange(6))
            elif k < 0.45:
                new = ('handler', 'f%d' % rng.choice(maker.simple))
            elif k < 0.55:
                new = ('seen', str(q))
            elif gone and k < 0.75:
                new = gone.pop()
            elif k < 1:
                old = rng.choice(there)
                if old[0] != '=' and there.count(old) == 1:
                    there.remove(old)
                    gone.append(old)
                    lines.append('!(remove-atom &k %s)' % text(old))
            if new:
                there.append(new)
                lines.append('!(add-atom &k %s)' % text(new))
            i = rng.randrange(6)
            question = ('f%d' % i,) + tuple(maker.data([]) if rng.random() < 0.8 else maker.body(i, [], 1) for _ in range(maker.operands[i]))
            lines.append('!(ask %d %s)' % (len(asked), text(question)))
            asked.append((text(question), ' '.join(map(text, there))))
    return lines, asked


def judge_programs(asked, n, printed):
    question, there = asked[n]
    if 'gslt:invalid' in printed:
        return 'refused', '%s\n  %s\n  %s' % (question, printed, there)
    middle, depth, quoted = None, 0, False
    for i, c in enumerate(printed):
        if c == '"' and printed[i - 1] != '\\':
            quoted = not quoted
        elif not quoted and c in '()':
            depth += 1 if c == '(' else -1
            if c == ')' and depth == 1 and middle is None:
                middle = i + 1
    given, right = sorted(strings(printed[:middle])), sorted(strings(printed[middle:]))
    return 'the same' if given == right else 'different', '%s\n  right %s\n  given %s\n  %s' % (question, right, given, there)


def main():
    options = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    options.add_argument('cetta')
    options.add_argument('--dialect', default='petta', choices=['petta', 'he'])
    options.add_argument('--language', action='store_true')
    options.add_argument('--seed', type=int, default=1)
    options.add_argument('--spaces', type=int, default=4)
    options.add_argument('--questions', type=int, default=12)
    o = options.parse_args()
    make, judge = (programs_file, judge_programs) if o.language else (spaces_file, judge_spaces)
    lines, asked = make(random.Random(o.seed), o.spaces, o.questions)
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, 'spaces.metta')
        with open(path, 'w') as file:
            file.write('\n'.join(lines) + '\n')
        run = subprocess.run([os.path.abspath(o.cetta), '--quiet', '--no-results', '--lang', 'petta' if o.language else o.dialect, '--profile', 'extended', path],
                             cwd=ROOT, capture_output=True, text=True)
    count = {'the same': 0, 'different': 0, 'refused': 0}
    answered = set()
    for line in run.stdout.splitlines():
        found = re.match(r'\(answer (\d+) (.*)\)$', line)
        if found:
            n = int(found.group(1))
            answered.add(n)
            verdict, story = judge(asked, n, found.group(2))
            count[verdict] += 1
            if verdict != 'the same':
                print('%s: %s' % (verdict.upper(), story))
    missing = len(asked) - len(answered)
    print('seed %d: %s' % (o.seed, ', '.join('%d %s' % (n, w) for w, n in count.items()) + ', %d without an answer' % missing))
    if run.returncode or missing:
        print(run.stdout[-300:], run.stderr[-500:])
    return 1 if run.returncode or missing or count['different'] or count['refused'] else 0


sys.exit(main())
