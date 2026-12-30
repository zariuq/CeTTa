"""Every pair of computed terms of one type, as an equation proved by rfl.

A conversion checker stops at two terms whose heads no computation can change.
Here each type has a term for every way to stop: a parameter, its values and
fields, constants without a value, blocked eliminations, constructors, numerals
and functions. Two of them are equal only if EQUAL lists them, so every other
equation is wrong and has to be refused, not left undecided.
"""
import itertools

from inductive_blocks import (BOOL, NAT, ONE, PROP, TYPE, U, ZERO, Library, arrow, call, const, every, fun, number,
                              numeral, project, sort, up)

A, R, PAIR, UNIT, NEST, SOME = map(const, ('A', 'R', 'Pair', 'Unit', 'Nest', 'Some'))
LIST, QUOT = call(const('List', ZERO), NAT), call(const('Quot', ONE), A, R)
SUCC, NIL, CONS = const('Nat.succ'), call(const('List.nil', ZERO), NAT), call(const('List.cons', ZERO), NAT)

# Equations between two forms that hold by computation, eta or irrelevance.
EQUAL = {
    'Nat': [('succ x', 'add x 1'), ('zero', 'numeral 0'), ('two', 'numeral 2'), ('succ two', 'numeral 3')],
    'Bool': [('false', 'isZero (succ x)')],
    'A': [('a', 'keep a'), ('c', 'lift of mk a')],
    'T2': [('cast by e', 'cast by e2')],
    'Unit': [('u', 'u2'), ('u', 'star'), ('u2', 'star')],
    'Pair': [('p', 'mk p.0 p.1')],
    'Some': [('m', 'mk m.0'), ('mk x', 'mk x with another proof')],
    'Nest': [('n', 'mk n.0 n.1'), ('mk p a', 'mk (mk p.0 p.1) a')],
    'Quot': [('mk a', 'mk (keep a)')],
    'A -> A': [('g', 'fun z => g z'), ('fun z => z', 'keep'), ('k a', 'fun z => k a z')],
    'Nat -> Nat': [('succ', 'fun z => succ z')],
    'forall z, P z': [('i', 'fun z => i z'), ('i2', 'fun z => i2 z')],
}


def equal(level, ty, x, y):
    return call(const('Eq', level), ty, x, y)


def refl(level, ty, x):
    return call(const('Eq.refl', level), ty, x)


def vector(n):
    return call(const('Vec'), n)


def natrec(result, zero, step, n, level=ONE):
    return call(const('Nat.rec', level), fun(NAT, body=lambda _: result), zero, fun(NAT, result, body=step), n)


def choose(result, no, yes, b, level=ONE):
    return call(const('Bool.rec', level), fun(BOOL, body=lambda _: result), no, yes, b)


def fold(result, nil, step, l):
    return call(const('List.rec', ONE, ZERO), NAT, fun(LIST, body=lambda _: result), nil,
                fun(NAT, LIST, result, body=step), l)


def forget(result, value, s):
    """A function on the quotient with one value."""
    return call(const('Quot.lift', ONE, ONE), A, R, result, fun(A, body=lambda _: value),
                fun(A, A, lambda x, y: call(R, x, y), body=lambda *_: refl(ONE, result, value)), s)


def cast(source, target, x, e):
    motive = fun(TYPE, lambda z: equal(up(ONE), TYPE, source, z), body=lambda z, _: z)
    return call(const('Eq.rec', ONE, up(ONE)), TYPE, source, motive, x, target, e)


def element(x):
    return call(const('Quot.mk', ONE), A, R, x)


def library():
    d = Library().need('Nat', 'Bool', 'True', 'False', 'And', 'Eq', 'List', 'Quot')
    d.axiom('A', TYPE)
    d.axiom('B', TYPE)
    d.axiom('R', arrow(A, A, PROP))
    d.axiom('P', arrow(A, TYPE))
    d.family('Pair', TYPE, [('mk', (NAT, A))])
    d.family('Unit', TYPE, [('star', ())])
    d.family('Nest', TYPE, [('mk', (PAIR, A))])
    d.family('Some', TYPE, [('mk', (NAT, lambda n: equal(ONE, NAT, n, n)))])
    d.family('Vec', TYPE, [('nil', (), lambda: [number(0)]),
                           ('cons', (NAT, A, lambda n, _: vector(n)), lambda n, *_: [call(SUCC, n)])], indices=(NAT,))
    for name, ty in (('c', A), ('c2', A), ('cn', NAT), ('cf', arrow(NAT, NAT)), ('cb', BOOL), ('cg', arrow(A, A)),
                     ('cp', PAIR), ('fp', arrow(A, PAIR)), ('cq', QUOT), ('cl', LIST), ('cs', SOME),
                     ('ci', every(A, body=lambda z: call(const('P'), z))), ('cv', every(NAT, body=vector)),
                     ('other', every(NAT, body=lambda n: equal(ONE, NAT, n, n)))):
        d.axiom(name, ty)
    d.declare('axiom', 'image', every(sort(U), body=lambda x: arrow(x, A)), levels=['u'], isUnsafe=False)
    holder = sort(('max', ONE, U))
    d.family('Choice', holder, [('left', (lambda x: x,)), ('right', ())], [sort(U)], levels=['u'])
    d.family('Record', holder, [('mk', (lambda x: x, A))], [sort(U)], levels=['u'])
    d.opaque('on', NAT, number(3))
    d.opaque('oa', A, const('c'))
    d.opaque('of', arrow(A, A), fun(A, body=lambda z: z))
    d.define('add', arrow(NAT, NAT, NAT), fun(NAT, NAT, body=lambda x, y: natrec(NAT, x, lambda _, z: call(SUCC, z), y)))
    d.define('twice', arrow(NAT, NAT), fun(NAT, body=lambda x: call(const('add'), x, x)))
    d.define('keep', arrow(A, A), fun(A, body=lambda x: x))
    d.define('isZero', arrow(NAT, BOOL), fun(NAT, body=lambda x: natrec(
        BOOL, const('Bool.true'), lambda *_: const('Bool.false'), x)))
    return d


# The parameters of every equation. A type can depend on the ones before it.
PARAMETERS = dict(
    x=NAT, y=NAT, b=BOOL, f=arrow(NAT, NAT), h=arrow(NAT, NAT, NAT), a=A, a2=A, g=arrow(A, A), k=arrow(A, A, A),
    p=PAIR, q=PAIR, s=QUOT, s2=QUOT, l=LIST, l2=LIST, n=NEST, n2=NEST, m=SOME, m2=SOME, u=UNIT, u2=UNIT, F=PROP, F2=PROP,
    P2=arrow(A, TYPE), T=TYPE, T2=TYPE, t=lambda *xs: xs[24], t2=lambda *xs: xs[25],
    e=lambda *xs: equal(up(ONE), TYPE, xs[24], xs[25]), e2=lambda *xs: equal(up(ONE), TYPE, xs[24], xs[25]),
    v=lambda *xs: vector(xs[0]), v2=lambda *xs: vector(xs[0]), w=lambda *xs: vector(call(SUCC, xs[0])),
    i=every(A, body=lambda z: call(const('P'), z)), i2=every(A, body=lambda z: call(const('P'), z)))


def forms(x, y, b, f, h, a, a2, g, k, p, q, s, s2, l, l2, n, n2, m, m2, u, u2, F, F2, P2, T, T2, t, t2, e, e2, v, v2, w, i, i2):
    """For each type its level and its terms."""
    zero, one, add = number(0), number(1), lambda *xs: call(const('add'), *xs)
    pair, nest, some = (lambda *xs, name=name: call(const(name + '.mk'), *xs) for name in ('Pair', 'Nest', 'Some'))
    first, second = (lambda r, j=j, name='Pair': project(name, j, r) for j in (0, 1))
    cons = lambda head, tail: call(CONS, head, tail)
    P, step, successor = const('P'), lambda _, z: z, lambda z: call(SUCC, z)
    chain = lambda x, a, v: call(const('Vec.cons'), x, a, v)
    return {
        'Nat': (NAT, ONE, {
            'x': x, 'y': y, 'f x': call(f, x), 'f y': call(f, y), 'h x y': call(h, x, y), 'cn': const('cn'),
            'cf x': call(const('cf'), x), 'on': const('on'), 'p.0': first(p), 'cp.0': first(const('cp')),
            'n.0.0': first(first(n, name='Nest')), 'm.0': first(m, name='Some'), '(fp a).0': first(call(const('fp'), a)),
            '(if b).0': first(choose(PAIR, p, q, b)), 'zero': zero, 'two': number(2), 'numeral 0': numeral(0),
            'numeral 2': numeral(2), 'numeral 3': numeral(3), 'succ two': successor(number(2)), 'succ x': successor(x),
            'succ (f x)': successor(call(f, x)), 'add x 1': add(x, one), 'add x y': add(x, y), 'add 1 x': add(one, x),
            'twice x': call(const('twice'), x), 'rec x': natrec(NAT, zero, step, x), 'rec (f x)': natrec(NAT, zero, step, call(f, x)),
            '(rec x) y': call(natrec(arrow(NAT, NAT), f, step, x), y), 'if b': choose(NAT, x, y, b),
            'length l': fold(NAT, zero, lambda _, __, z: successor(z), l), 'lift of s': forget(NAT, x, s)}),
        'Bool': (BOOL, ONE, {
            'b': b, 'cb': const('cb'), 'true': const('Bool.true'), 'false': const('Bool.false'),
            'isZero x': call(const('isZero'), x), 'isZero y': call(const('isZero'), y),
            'isZero (succ x)': call(const('isZero'), successor(x)), 'not b': choose(BOOL, const('Bool.true'), const('Bool.false'), b),
            'lift of s': forget(BOOL, b, s)}),
        'A': (A, ONE, {
            'a': a, 'a2': a2, 'c': const('c'), 'c2': const('c2'), 'oa': const('oa'), 'of a': call(const('of'), a), 'g a': call(g, a),
            'g a2': call(g, a2), 'k a a2': call(k, a, a2), 'k a2 a': call(k, a2, a), 'cg a': call(const('cg'), a),
            'keep a': call(const('keep'), a), 'p.1': second(p), 'q.1': second(q), 'n.0.1': second(first(n, name='Nest')),
            'n.1': second(n, name='Nest'), 'if b': choose(A, a, a2, b), 'rec x': natrec(A, a, lambda _, z: call(g, z), x),
            'lift of s': forget(A, a, s), 'lift of mk a': forget(A, const('c'), element(a))}),
        'T2': (T2, ONE, {'t2': t2, 'cast by e': cast(T, T2, t, e), 'cast by e2': cast(T, T2, t, e2), 'if b': choose(T2, t2, cast(T, T2, t, e), b)}),
        'Unit': (UNIT, ONE, {'u': u, 'u2': u2, 'star': const('Unit.star')}),
        'Pair': (PAIR, ONE, {
            'p': p, 'q': q, 'mk x a': pair(x, a), 'mk y a': pair(y, a), 'mk p.0 p.1': pair(first(p), second(p)),
            'mk p.0 q.1': pair(first(p), second(q)), 'cp': const('cp'), 'fp a': call(const('fp'), a), 'n.0': first(n, name='Nest'),
            'if b': choose(PAIR, p, q, b)}),
        'Some': (SOME, ONE, {
            'm': m, 'm2': m2, 'cs': const('cs'), 'mk x': some(x, refl(ONE, NAT, x)), 'mk x with another proof': some(x, call(const('other'), x)),
            'mk y': some(y, refl(ONE, NAT, y)), 'mk m.0': some(first(m, name='Some'), refl(ONE, NAT, first(m, name='Some')))}),
        'Nest': (NEST, ONE, {
            'n': n, 'n2': n2, 'mk p a': nest(p, a), 'mk q a': nest(q, a), 'mk (mk p.0 p.1) a': nest(pair(first(p), second(p)), a),
            'mk n.0 n.1': nest(first(n, name='Nest'), second(n, name='Nest')), 'mk (mk n2.0.0 n.0.1) n.1': nest(
                pair(first(first(n2, name='Nest')), second(first(n, name='Nest'))), second(n, name='Nest'))}),
        'Quot': (QUOT, ONE, {
            's': s, 's2': s2, 'mk a': element(a), 'mk a2': element(a2), 'mk c': element(const('c')), 'mk (g a)': element(call(g, a)),
            'mk (keep a)': element(call(const('keep'), a)), 'cq': const('cq'), 'if b': choose(QUOT, s, s2, b)}),
        'List': (LIST, ONE, {
            'l': l, 'l2': l2, 'cl': const('cl'), 'nil': NIL, 'x :: l': cons(x, l), 'y :: l': cons(y, l), 'x :: nil': cons(x, NIL),
            'l ++ l2': fold(LIST, l2, lambda j, _, z: cons(j, z), l), 'if b': choose(LIST, l, l2, b)}),
        'Vec': (vector(successor(x)), ONE, {
            'w': w, 'cv': call(const('cv'), successor(x)), 'a :: v': chain(x, a, v), 'a2 :: v': chain(x, a2, v), 'a :: v2': chain(x, a, v2)}),
        'A -> A': (arrow(A, A), ONE, {
            'g': g, 'cg': const('cg'), 'of': const('of'), 'fun z => z': fun(A, body=lambda z: z), 'fun z => a': fun(A, body=lambda _: a),
            'fun z => c': fun(A, body=lambda _: const('c')), 'fun z => g z': fun(A, body=lambda z: call(g, z)),
            'fun z => g (g z)': fun(A, body=lambda z: call(g, call(g, z))), 'k a': call(k, a),
            'fun z => k a z': fun(A, body=lambda z: call(k, a, z)), 'fun z => k z a': fun(A, body=lambda z: call(k, z, a)),
            'keep': const('keep'), 'if b': choose(arrow(A, A), g, const('cg'), b)}),
        'Nat -> Nat': (arrow(NAT, NAT), ONE, {
            'f': f, 'cf': const('cf'), 'succ': SUCC, 'fun z => succ z': fun(NAT, body=successor), 'add x': add(x), 'twice': const('twice'),
            'h x': call(h, x), 'rec': call(const('Nat.rec', ONE), fun(NAT, body=lambda _: NAT), zero, fun(NAT, NAT, body=step)),
            'fun z => zero': fun(NAT, body=lambda _: zero), 'if b': choose(arrow(NAT, NAT), f, const('cf'), b)}),
        'forall z, P z': (every(A, body=lambda z: call(P, z)), ONE, {
            'i': i, 'i2': i2, 'ci': const('ci'), 'fun z => i z': fun(A, body=lambda z: call(i, z)),
            'fun z => i2 z': fun(A, body=lambda z: call(i2, z))}),
        'Type': (TYPE, up(ONE), {
            'T': T, 'T2': T2, 'A': A, 'B': const('B'), 'P a': call(P, a), 'P a2': call(P, a2), 'P2 a': call(P2, a), 'Prop': PROP, 'Nat': NAT,
            'Bool': BOOL, 'Pair': PAIR, 'List': LIST, 'Quot': QUOT, 'Vec x': vector(x), 'Vec y': vector(y), 'A -> A': arrow(A, A),
            'A -> Nat': arrow(A, NAT), 'T -> A': arrow(T, A), 'forall z, P z': every(A, body=lambda z: call(P, z)),
            'if b': choose(TYPE, A, NAT, b, up(ONE)), 'rec x': natrec(TYPE, A, lambda _, z: arrow(A, z), x, up(ONE))}),
        'Prop': (PROP, ONE, {
            'F': F, 'F2': F2, 'True': const('True'), 'False': const('False'), 'F and F2': call(const('And'), F, F2),
            'F2 and F': call(const('And'), F2, F), 'R a a2': call(R, a, a2), 'R a2 a': call(R, a2, a), 'a = a2': equal(ONE, A, a, a2),
            'x = y': equal(ONE, NAT, x, y), 'F -> F2': arrow(F, F2), 'F2 -> F': arrow(F2, F), 'forall z, R z z': every(A, body=lambda z: call(R, z, z)),
            'if b': choose(PROP, F, F2, b)}),
    }


PLACES = 'alone', 'below a function', 'below a binder', 'in a constructor', 'in a structure'


def inside(place, ty, level):
    """The type of a larger term, its level and how to put a term into it."""
    if place == 'below a function':
        return A, ONE, lambda x: call(const('image', level), ty, x)
    if place == 'below a binder':
        return arrow(A, ty), level, lambda x: fun(A, body=lambda _: x)
    if place == 'in a constructor':
        return call(const('Choice', level), ty), ('max', ONE, level), lambda x: call(const('Choice.left', level), ty, x)
    if place == 'in a structure':
        return call(const('Record', level), ty), ('max', ONE, level), lambda x: call(const('Record.mk', level), ty, x, const('c'))
    return ty, level, lambda x: x


def equations(every_place=False):
    """A label, a document and whether it is right. Each equation stands in one place, by turns, or in every one.

    With two types there is also a value of the one where the other is wanted.
    """
    context, turn = tuple(PARAMETERS.values()), 0
    for name, (_, _, terms) in forms(*map(const, PARAMETERS)).items():
        for one, other in itertools.combinations(terms, 2):
            good = (one, other) in EQUAL.get(name, ()) or (other, one) in EQUAL.get(name, ())
            turn += 1
            left, right = (one, other) if turn // len(PLACES) % 2 else (other, one)
            for place in PLACES if every_place else (PLACES[turn % len(PLACES)],):

                def sides(*xs):
                    ty, level, terms = forms(*xs)[name]
                    ty, level, put = inside(place, ty, level)
                    return level, ty, put(terms[left]), put(terms[right])

                d = library()
                d.theorem('test', every(*context, body=lambda *xs: equal(*sides(*xs))),
                          fun(*context, body=lambda *xs: refl(*sides(*xs)[:3])))
                yield f'{left} = {right} in {name}, {place}', d.encode(), good
            if name in ('Type', 'Prop'):

                def types(*xs):
                    terms = forms(*xs)[name][2]
                    return terms[left], terms[right]

                d = library()
                d.define('test', every(*context, body=lambda *xs: arrow(*types(*xs))),
                         fun(*context, body=lambda *xs: fun(types(*xs)[0], body=lambda h: h)))
                yield f'{left} given for {right}', d.encode(), good
