#!/usr/bin/env python3
"""Pairs of random terms of one type, as equations proved by rfl.

Both sides are drawn together. Now and then the second one says the same in
another way, by a redex, eta or a definition, or it gets another term in one
place. That place may be computed away, so a reference decides what holds.

With proofs, the terms also compute with proofs: they recurse over an
accessibility and cast along equations. Two proofs of a proposition are equal,
but only a constructor lets the recursion go on. A reference that computes
first and compares later can miss an equation that holds, so it is also asked
about the same terms with one proof in the place of all, as it is and written
out by constructors.
"""
import argparse
import concurrent.futures
from pathlib import Path
import random
import subprocess
import sys

import head_forms
from head_forms import (A, CONS, LIST, NEST, NIL, PAIR, QUOT, SOME, choose, element, equal, fold, forget, natrec, refl, vector)
from inductive_blocks import (BOOL, NAT, ONE, PROP, TYPE, ZERO, arrow, call, const, every, fun, let, number, numeral, project,
                              reference)

SIZED, TREE = const('Sized'), const('Tree')
TREES = call(const('List', ZERO), TREE)
TYPES = {'Nat': NAT, 'Bool': BOOL, 'A': A, 'Pair': PAIR, 'Nest': NEST, 'Some': SOME, 'Quot': QUOT, 'List': LIST,
         'Sized': SIZED, 'Tree': TREE, 'A -> A': arrow(A, A), 'Nat -> Nat': arrow(NAT, NAT)}
PARAMETERS = {**head_forms.PARAMETERS, 'z': SIZED, 'z2': SIZED, 'r': TREE, 'r2': TREE}
LEAVES = {
    'Nat': ('x', 'y', 'cn', 'on'), 'Bool': ('b', 'cb', 'Bool.true', 'Bool.false'), 'A': ('a', 'a2', 'c', 'c2', 'oa'),
    'Pair': ('p', 'q', 'cp'), 'Nest': ('n', 'n2'), 'Some': ('m', 'm2', 'cs'), 'Quot': ('s', 's2', 'cq'), 'List': ('l', 'l2', 'cl'),
    'Sized': ('z', 'z2', 'cz'), 'Tree': ('r', 'r2', 'ct'),
    'A -> A': ('g', 'cg', 'of', 'keep'), 'Nat -> Nat': ('f', 'cf', 'twice', 'Nat.succ')}
# The functions into each type, with the types of their arguments.
CALLS = {
    'Nat': [('f', 'Nat'), ('h', 'Nat', 'Nat'), ('cf', 'Nat'), ('add', 'Nat', 'Nat'), ('twice', 'Nat'), ('Nat.succ', 'Nat')],
    'Bool': [('isZero', 'Nat')], 'A': [('g', 'A'), ('k', 'A', 'A'), ('cg', 'A'), ('of', 'A'), ('keep', 'A')],
    'Pair': [('Pair.mk', 'Nat', 'A'), ('Pair.mk', 'Nat', 'A'), ('fp', 'A')], 'Nest': [('Nest.mk', 'Pair', 'A')] * 2,
    'A -> A': [('k', 'A')], 'Nat -> Nat': [('h', 'Nat'), ('add', 'Nat')]}
FIELDS = {'Nat': [('Pair', 0), ('Some', 0), ('Sized', 0)], 'A': [('Pair', 1), ('Nest', 1)], 'Pair': [('Nest', 0)]}


# Definitions on definitions. The value of each is its first argument.
IGNORE = ('ignore', 'ignore2', 'ignore3')


def ignoring(name, ty, x, y):
    return call(const(name), ty, x, y)


def library():
    """Also a record whose second field has the first one in its type, trees with a list of trees,
    and functions that ignore an argument."""
    d = head_forms.library()
    own = every(TYPE, lambda t: t, lambda t, _: t, body=lambda t, *_: t)
    d.define('ignore', own, fun(TYPE, lambda t: t, lambda t, _: t, body=lambda t, x, y: x))
    d.define('ignore2', own, fun(TYPE, lambda t: t, lambda t, _: t, body=lambda t, x, y: ignoring('ignore', t, x, y)))
    d.define('ignore3', own, fun(TYPE, lambda t: t, lambda t, _: t, body=lambda t, x, y: ignoring(
        'ignore', t, ignoring('ignore2', t, x, y), ignoring('ignore2', t, y, x))))
    d.family('Sized', TYPE, [('mk', (NAT, vector))])
    d.family('Tree', TYPE, [('node', (A, TREES))])
    d.axiom('cz', SIZED)
    d.axiom('ct', TREE)
    d.axiom('measure', every(NAT, vector, body=lambda *_: NAT))
    return d


def sized(n, v):
    return call(const('Sized.mk'), n, v)


def along(result, nil, step, z):
    """Recursion over the vector of a sized one."""
    n, v = project('Sized', 0, z), project('Sized', 1, z)
    return call(const('Vec.rec', ONE), fun(NAT, vector, body=lambda *_: result), nil,
                fun(NAT, A, lambda n, _: vector(n), result, body=step), n, v)


def node(x, *trees):
    many = call(const('List.nil', ZERO), TREE)
    for tree in reversed(trees):
        many = call(const('List.cons', ZERO), TREE, tree, many)
    return call(const('Tree.node'), x, many)


def climb(result, step, end, both, t):
    """Recursion over a tree, with one value for each tree and one for each list of trees."""
    return call(const('Tree.rec', ONE), fun(TREE, body=lambda _: result), fun(TREES, body=lambda _: result),
                fun(A, TREES, result, body=step), end, fun(TREE, TREES, result, result, body=both), t)


class Pairs:
    """Draw two terms of a type over the same variables."""

    def __init__(self, seed, variables, change):
        self.random, self.variables, self.change = random.Random(seed), variables, change

    def named(self, name):
        return self.variables[name] if name in self.variables else const(name)

    def leaf(self, ty, scope):
        terms = [x for kind, x in scope if kind == ty] * 2 + [self.named(name) for name in LEAVES[ty]]
        if ty == 'Nat':
            terms += [numeral(n) for n in range(3)] + [const('Nat.zero')]
        if ty == 'List':
            terms.append(NIL)
        return self.random.choice(terms)

    def draw(self, ty, depth, scope=()):
        if self.random.random() < self.change:
            return self.alone(ty, depth, scope), self.alone(ty, depth - 1, scope)
        left, right = self.built(ty, depth, scope)
        if self.random.random() < .05:
            left = self.rewritten(ty, left, scope)
        if self.random.random() < .18:
            right = self.rewritten(ty, right, scope)
        return left, right

    def alone(self, ty, depth, scope):
        change, self.change = self.change, 0
        term = self.draw(ty, depth, scope)[0]
        self.change = change
        return term

    def rewritten(self, ty, x, scope):
        """The same term in other words."""
        kind, a = TYPES[ty], self.leaf('A', scope)
        ways = [lambda: call(fun(kind, body=lambda z: z), x), lambda: let(kind, x, lambda z: z),
                lambda: choose(kind, self.leaf(ty, scope), x, const('Bool.true')),
                lambda: natrec(kind, x, lambda _, z: self.leaf(ty, scope), numeral(0)), lambda: forget(kind, x, element(a)),
                lambda: ignoring(self.random.choice(IGNORE), kind, x, self.leaf(ty, scope))]
        if ty in ('A -> A', 'Nat -> Nat'):
            ways += [lambda: fun(kind[2], body=lambda z: call(x, z))] * 4
        if ty in ('Pair', 'Nest'):
            ways += [lambda: call(const(ty + '.mk'), project(ty, 0, x), project(ty, 1, x))] * 4
        if ty == 'Some':
            ways += [lambda: call(const('Some.mk'), project(ty, 0, x), call(const('other'), project(ty, 0, x)))] * 4
        if ty == 'Sized':
            ways += [lambda: sized(project(ty, 0, x), project(ty, 1, x))] * 4
        if ty == 'A':
            ways += [lambda: call(const('keep'), x), lambda: project('Pair', 1, call(const('Pair.mk'), numeral(1), x))]
        if ty == 'Nat':
            ways += [lambda: call(const('add'), x, numeral(0)), lambda: project('Pair', 0, call(const('Pair.mk'), x, a))]
        return self.random.choice(ways)()

    def below(self, binders, ty, depth, scope):
        """Two bodies over the same new variables."""
        seed = self.random.random()

        def body(side):
            def at(*xs):
                inner = type(self)(seed, self.variables, self.change)
                return inner.draw(ty, depth - 1, (*scope, *zip(binders, xs)))[side]
            return at
        return body(0), body(1)

    def built(self, ty, depth, scope):
        if depth <= 0 or self.random.random() < .12:
            return (self.leaf(ty, scope),) * 2
        kind = TYPES[ty]

        def from_parts(build, *parts):
            return tuple(build(*xs) for xs in zip(*(self.draw(part, depth - 1, scope) for part in parts)))

        def binding(build):
            bound = self.random.choice(list(TYPES))
            value, body = self.draw(bound, depth - 1, scope), self.below([bound], ty, depth, scope)
            return tuple(build(TYPES[bound], v, b) for v, b in zip(value, body))

        def recursion(build, over, *binders):
            start, body = self.draw(ty, depth - 1, scope), self.below([*binders, ty], ty, depth, scope)
            return tuple(build(kind, z, b, n) for z, b, n in zip(start, body, self.draw(over, depth - 1, scope)))

        def function(argument, result):
            return tuple(fun(TYPES[argument], body=b) for b in self.below([argument], result, depth, scope))

        ways = [lambda: from_parts(lambda x, y, b: choose(kind, x, y, b), ty, ty, 'Bool'),
                lambda: from_parts(lambda x, s: forget(kind, x, s), ty, 'Quot'),
                lambda: binding(lambda bound, x, body: call(fun(bound, body=body), x)),
                lambda: binding(lambda bound, x, body: let(bound, x, body)),
                lambda: tuple(ignoring(name, kind, x, self.alone(ty, depth - 1, scope))
                              for name, x in zip(self.random.choices(IGNORE, k=2), self.draw(ty, depth - 1, scope))),
                lambda: recursion(natrec, 'Nat', 'Nat'), lambda: recursion(fold, 'List', 'Nat', 'List'),
                lambda: recursion(lambda result, nil, step, z: along(result, nil, lambda n, x, _, value: step(n, x, value), z),
                                  'Sized', 'Nat', 'A')]
        for head, *parts in CALLS.get(ty, ()):
            ways.append(lambda head=head, parts=parts: from_parts(lambda *xs: call(self.named(head), *xs), *parts))
        for record, i in FIELDS.get(ty, ()):
            ways.append(lambda record=record, i=i: from_parts(lambda r: project(record, i, r), record))
        if depth > 1:
            ways.append(lambda: tuple(climb(kind, step, end, both, t) for step, end, both, t in zip(
                self.below(['A', 'Trees', ty], ty, depth - 1, scope), self.draw(ty, depth - 2, scope),
                self.below(['Tree', 'Trees', ty, ty], ty, depth - 1, scope), self.draw('Tree', depth - 1, scope))))
        if ty in ('Nat', 'A'):
            ways.append(lambda: from_parts(call, f'{ty} -> {ty}', ty))
        if ty == 'Nat':
            ways.append(lambda: from_parts(lambda z: call(const('measure'), project('Sized', 0, z), project('Sized', 1, z)), 'Sized'))
        if ty == 'Sized':
            ways += [lambda: from_parts(lambda n: sized(n, call(const('cv'), n)), 'Nat')] * 4
            ways += [lambda: from_parts(lambda n, x: sized(call(const('Nat.succ'), n), call(const('Vec.cons'), n, x, call(const('cv'), n))), 'Nat', 'A'),
                     lambda: from_parts(lambda n, m, x: sized(n, along(vector(n), call(const('cv'), n), lambda *xs: xs[-1], m)), 'Nat', 'Sized', 'A'),
                     lambda: (sized(self.named('x'), self.named('v')),) * 2]
        if ty == 'Tree':
            ways += [lambda: from_parts(node, 'A'), lambda: from_parts(node, 'A', 'Tree'), lambda: from_parts(node, 'A', 'Tree', 'Tree')] * 2
        if ty in ('A -> A', 'Nat -> Nat'):
            ways += [lambda: function(*ty.split(' -> '))] * 5
        if ty == 'Quot':
            ways += [lambda: from_parts(element, 'A')] * 4
        if ty == 'List':
            ways += [lambda: from_parts(lambda x, l: call(CONS, x, l), 'Nat', 'List')] * 3
        if ty == 'Some':
            ways += [lambda: from_parts(lambda x: call(const('Some.mk'), x, refl(ONE, NAT, x)), 'Nat'),
                     lambda: from_parts(lambda x: call(const('Some.mk'), x, call(const('other'), x)), 'Nat')]
        return self.random.choice(ways)()


# A proposition over whose proofs one can compute, with the recursion that waits for a constructor.
ENDS, ENDING = const('Ends'), 'Ends'
PROOFS = dict(
    o=ENDS, o2=ENDS, same=lambda *xs: equal(ONE, NAT, xs[0], xs[0]), same2=lambda *xs: equal(ONE, NAT, call(const('add'), xs[0], number(0)), xs[0]),
    other=lambda *xs: equal(ONE, NAT, xs[0], xs[1]), other2=lambda *xs: equal(ONE, NAT, xs[0], xs[1]))


def descend(result, step, proof, level=ONE):
    return call(const('Ends.rec', level), fun(ENDS, body=lambda _: result), fun(arrow(A, ENDS), arrow(A, result), body=step), proof)


def cast(result, x, left, right, proof):
    motive = fun(NAT, lambda z: equal(ONE, NAT, left, z), body=lambda *_: result)
    return call(const('Eq.rec', ONE, ONE), NAT, left, motive, x, right, proof)


def library_with_proofs():
    d = library()
    d.family('Ends', PROP, [('step', [arrow(A, ENDS)])])
    d.axiom('ends', ENDS)
    d.axiom('join', arrow(A, A, A))
    d.theorem('next', arrow(ENDS, A, ENDS), fun(ENDS, A, body=lambda o, x: descend(ENDS, lambda after, _: call(after, x), o, ZERO)))
    shown = fun(ENDS, body=lambda o: call(const('Ends.step'), call(const('next'), o)))
    d.theorem('shown', arrow(ENDS, ENDS), shown)
    d.define('seen', arrow(ENDS, ENDS), shown)
    d.define('run', arrow(ENDS, A, A), fun(ENDS, body=lambda o: descend(
        arrow(A, A), lambda _, value: fun(A, body=lambda x: call(const('join'), x, call(value, x, x))), o)))
    d.theorem('reflexive', every(NAT, body=lambda x: equal(ONE, NAT, x, x)), fun(NAT, body=lambda x: refl(ONE, NAT, x)))
    return d


class ProofPairs(Pairs):
    """Terms that compute with proofs. With a number of layers, one proof takes the place of all proofs of Ends."""

    layers = None

    def leaf(self, ty, scope):
        values = [x for kind, x in scope if kind == f'A => {ty}']
        if values and self.random.random() < .5:
            return call(self.random.choice(values), super().leaf('A', scope))
        if ty == ENDING:
            return self.random.choice([x for kind, x in scope if kind == ENDING] * 2 + [self.named('o'), self.named('o2'), const('ends')])
        return super().leaf(ty, scope)

    def draw(self, ty, depth, scope=()):
        if ty != ENDING:
            return super().draw(ty, depth, scope)
        # Two proofs agree whatever they are.
        apart = self.random.random() < .4
        pair = (self.proof(depth, scope), self.proof(depth - 1, scope)) if apart else (self.proof(depth, scope),) * 2
        if self.layers is None:
            return pair
        proof = self.named('o')
        for _ in range(self.layers):
            proof = call(const('shown'), proof)
        return proof, proof

    def proof(self, depth, scope):
        if depth <= 0 or self.random.random() < .12:
            return self.leaf(ENDING, scope)
        way = self.random.choice(('shown', 'seen', 'next', 'step', 'step'))
        if way == 'next':
            return call(const(way), self.proof(depth - 1, scope), self.alone('A', depth - 1, scope))
        if way == 'step':
            return call(const('Ends.step'), fun(A, body=self.below(['A'], ENDING, depth, scope)[0]))
        return call(const(way), self.proof(depth - 1, scope))

    def built(self, ty, depth, scope):
        way = self.random.random() if depth > 0 else 1
        if ty == 'A' and way < .1:
            return tuple(call(const('run'), o, x) for o, x in zip(self.draw(ENDING, depth - 1, scope), self.draw('A', depth - 1, scope)))
        if way < .25:
            steps = self.below(['A => Ends', f'A => {ty}'], ty, depth, scope)
            return tuple(descend(TYPES[ty], step, o) for step, o in zip(steps, self.draw(ENDING, depth - 1, scope)))
        if way < .35:
            x, y, added = self.named('x'), self.named('y'), call(const('add'), self.named('x'), number(0))
            trivial = [refl(ONE, NAT, x), call(const('reflexive'), x)]
            left, right, proofs = self.random.choice([
                (x, x, [self.named('same'), *trivial]), (added, x, [self.named('same2'), *trivial]),
                (x, y, [self.named('other'), self.named('other2')])])
            return tuple(cast(TYPES[ty], z, left, right, self.random.choice(proofs)) for z in self.draw(ty, depth - 1, scope))
        return super().built(ty, depth, scope)


ONE_PROOF = [type(f'OneProof{n}', (ProofPairs,), {'layers': n}) for n in range(4)]


def equation(seed, depth, pairs=Pairs):
    choice = random.Random(seed)
    ty, inner, change = choice.choice(list(TYPES)), choice.random(), choice.choice((.02, .06, .12, .25))
    parameters = PARAMETERS if pairs is Pairs else {**PARAMETERS, **PROOFS}

    def sides(xs):
        return pairs(inner, dict(zip(parameters, xs)), change).draw(ty, depth)

    d, context = library() if pairs is Pairs else library_with_proofs(), tuple(parameters.values())
    d.theorem('test', every(*context, body=lambda *xs: equal(ONE, TYPES[ty], *sides(xs))),
              fun(*context, body=lambda *xs: refl(ONE, TYPES[ty], sides(xs)[0])))
    return d.encode()


def judged(seed, i, accepts, proofs=False):
    """A document and the verdict of a reference. None: it holds, but the reference finds that only with equal proofs."""
    name, depth = f'{seed}/{i}', 3 + i % 4
    data = equation(name, depth, ProofPairs if proofs else Pairs)
    good = accepts(data)
    if proofs and not good and any(accepts(equation(name, depth, pairs)) for pairs in ONE_PROOF):
        return data, None
    return data, good


def random_equations(seed, count, accepts, proofs=False):
    """Yield a label, a document and the verdict of a reference, which is asked about each."""
    for i in range(count):
        data, good = judged(seed, i, accepts, proofs)
        if good is not None:
            yield f'random equation {"with proofs " if proofs else ""}{seed}/{i}', data, good


def main():
    parser = argparse.ArgumentParser(description='Compare verdicts on random equations with those of a reference.')
    parser.add_argument('binary', type=Path)
    parser.add_argument('checker', type=Path, help='leanchecker, whose verdict counts')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--count', type=int, default=1000)
    parser.add_argument('--proofs', action='store_true', help='let the terms compute with proofs as well')
    args = parser.parse_args()
    binary, accepts, seen, wrong = args.binary.resolve(strict=True), reference(args.checker), [0, 0], 0

    def verdict(i):
        data, good = judged(args.seed, i, accepts, args.proofs)
        return i, good, subprocess.run([binary, '--lang', 'lean', '--profile', 'open', '-'], input=data, capture_output=True).returncode

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for i, good, code in pool.map(verdict, range(args.count)):
            seen[good is not False] += 1
            if code not in ((0, 1) if good is None else (0,) if good else (1,)):
                wrong += 1
                print(f'WRONG {args.seed}/{i}: {"does not hold" if good is False else "holds"}, exit {code}')
    print(f'{"FAIL" if wrong else "PASS"}: {seen[1]} equations hold and {seen[0]} do not, {wrong} wrong verdicts')
    return bool(wrong)


if __name__ == '__main__':
    sys.exit(main())
