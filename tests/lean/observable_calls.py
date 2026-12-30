"""Direct diagnostics on calls reduced below a binder or a quotient constructor."""

import inductive_blocks as b
from head_forms import choose, equal as eq_type, refl as eq_refl


def reduced_input_controls():
    """Only surviving inputs at a common data type distinguish two calls."""
    a, r = b.const('A'), b.const('R')
    for carrier in ('value', 'class'):
        for reverse in (False, True):
            for changed in (False, True):
                d = b.Library().need('Quot')
                d.axiom('A', b.TYPE)
                d.axiom('R', b.arrow(a, a, b.PROP))
                d.axiom('c', a)
                d.opaque('image', b.arrow(a, a), b.fun(a, body=lambda x: x))
                result = a if carrier == 'value' else b.call(b.const('Quot', b.ONE), a, r)

                def sides(f, x):
                    c = b.const('c')

                    def apply(first, last):
                        v = b.call(b.const('image'), b.call(f, first, last))
                        return v if carrier == 'value' else b.call(b.const('Quot.mk', b.ONE), a, r, v)

                    same = b.call(b.fun(a, body=lambda t: t), c)
                    u, v = apply(c, c), apply(same, x if changed else c)
                    return (v, u) if reverse else (u, v)

                args = (b.arrow(a, a, a), a)
                d.theorem('example', b.every(*args, body=lambda *xs: eq_type(
                    b.ONE, result, *sides(*xs))), b.fun(*args, body=lambda *xs: eq_refl(
                        b.ONE, result, sides(*xs)[0])))
                yield f'after-prefix-{carrier}-{reverse}-{changed}', d.encode(), changed

    fn = b.arrow(b.NAT, b.NAT)
    for changed in (False, True):
        d = b.Library().need('Eq', 'Bool', 'Nat')
        d.define('keep', b.arrow(fn, fn, fn), b.fun(fn, fn, body=lambda x, _: x))
        d.define('again', b.arrow(fn, fn, fn), b.fun(fn, fn, body=lambda x, y: b.call(b.const('keep'), x, y)))

        def sides(f, i, j):
            def at(flag):
                return b.call(f, choose(b.NAT, b.number(0), b.number(1), flag))

            return b.call(b.const('keep'), at(i), at(j)), b.call(b.const('again'), at(j if changed else i), at(i))

        args = (b.arrow(b.NAT, fn), b.BOOL, b.BOOL)
        d.theorem('example', b.every(*args, body=lambda *xs: eq_type(
            b.ONE, fn, *sides(*xs))), b.fun(*args, body=lambda *xs: eq_refl(b.ONE, fn, sides(*xs)[0])))
        yield f'after-erasure-{changed}', d.encode(), changed

    d = b.Library().need('Quot')
    d.axiom('P', b.PROP)
    p = b.const('P')
    d.axiom('R', b.arrow(p, p, b.PROP))
    q = b.call(b.const('Quot', b.ZERO), p, r)

    def mk(h):
        return b.call(b.const('Quot.mk', b.ZERO), p, r, h)

    d.theorem('example', b.every(p, p, body=lambda h, k: eq_type(
        b.ZERO, q, mk(h), mk(k))), b.fun(p, p, body=lambda h, _: eq_refl(b.ZERO, q, mk(h))))
    yield 'proof-representatives', d.encode(), False


def function_observations():
    """Compare at the result of a fresh application, including an erased argument."""
    result = b.arrow(b.NAT, b.NAT)
    for changed in (False, True):
        doc = b.Library().need('Bool', 'Nat', 'Eq')
        doc.axiom('flag', b.BOOL)
        doc.axiom('x', b.NAT)

        def side(flag):
            val = choose(b.NAT, b.const('x'), b.number(0), flag)
            return b.fun(b.NAT, body=lambda _: b.call(b.const('Nat.succ'), val))

        left = b.call(b.fun(b.BOOL, body=side), b.const('Bool.true'))
        right = side(b.const('flag') if changed else b.call(
            b.fun(b.BOOL, body=lambda u: u), b.const('Bool.true')))
        doc.theorem('example', eq_type(b.ONE, result, left, right), eq_refl(b.ONE, result, left))
        yield f'function-data-{changed}', doc.encode(), changed


def recursive_proof_observations():
    """A stuck case can keep both branches, even underneath a projection."""
    proof = b.const('Step')
    for projection in (False, True):
        for changed in (False, True):
            d = b.Library().need('Nat', 'Bool', 'Eq')
            d.family('Step', b.PROP, [('next', [b.arrow(b.NAT, proof)])])
            d.axiom('wait', proof)
            d.axiom('x', b.NAT)
            d.opaque('opaque', b.NAT, b.const('x'))
            result = b.BOOL
            if projection:
                d.family('Flags', b.TYPE, [('mk', [b.NAT, b.BOOL])])
                result = b.const('Flags')

            def sides(flag):
                data = b.call(b.const('Flags.mk'), b.number(0), flag) if projection else flag
                value = b.call(b.const('Step.rec', b.ONE), b.fun(proof, body=lambda _: result),
                               b.fun(b.arrow(b.NAT, proof), b.arrow(b.NAT, result), body=lambda *_: data),
                               b.const('wait'))
                major = b.project('Flags', 1, value) if projection else value
                x, y = b.const('x'), b.const('opaque')
                same = b.call(b.fun(b.NAT, body=lambda z: z), x)
                return (choose(b.NAT, b.number(1), x, major),
                        choose(b.NAT, b.number(1), y if changed else same, major))

            d.theorem('example', b.every(b.BOOL, body=lambda flag: eq_type(
                b.ONE, b.NAT, *sides(flag))), b.fun(b.BOOL, body=lambda flag: eq_refl(
                    b.ONE, b.NAT, sides(flag)[0])))
            yield f'proof-premise-{projection}-{changed}', d.encode(), changed


def proof_presentations():
    """Congruent calls stay equal when just one proof exposes a constructor."""
    step = b.const('Step')
    # Empty makes Step inhabitable without postulating an infinite descent.
    void = b.const('Empty')
    for layer in ('direct', 'method', 'outer', 'field', 'both', 'selector'):
        closed = layer == 'selector'
        for reverse in (False, True):
            # The closed selector must be refused without evaluating a
            # branch whose major premise is an assumed proof.
            for wrong in ((True,) if closed else (False, True)):
                d = b.Library().need('Bool', 'Nat', 'Eq')
                d.family('Empty', b.TYPE, [])
                d.family('Step', b.PROP, [('next', [b.arrow(void, step)])])
                result = b.BOOL
                if layer == 'field':
                    d.family('Flags', b.TYPE, [('mk', [b.NAT, b.BOOL])])
                    result = b.const('Flags')
                if closed:
                    d.axiom('wait', step)
                d.theorem('shown', b.arrow(step, step), b.fun(step, body=lambda h: b.call(
                    b.const('Step.next'), b.fun(void, body=lambda _: h))))
                yes, no = b.const('Bool.true'), b.const('Bool.false')

                def observe(proof):
                    v = b.call(b.const('Flags.mk'), b.number(0), yes) if layer == 'field' else yes
                    call = b.call(b.const('Step.rec', b.ONE), b.fun(step, body=lambda _: result),
                                  b.fun(b.arrow(void, step), b.arrow(void, result), body=lambda *_: v),
                                  proof)
                    if layer == 'field':
                        return b.project('Flags', 1, call)
                    if layer in ('outer', 'both'):
                        return choose(b.BOOL, no, yes, call)
                    return call

                d.define('watch', b.arrow(step, b.BOOL), b.fun(step, body=observe))

                # By proof irrelevance these two calls agree even when
                # only one receiver exposes a constructor.
                def sides(flag, p=None):
                    if p is None:
                        p = b.const('wait')
                    first = b.call(b.const('watch'), b.call(b.const('shown'), p))
                    last = b.call(b.const('watch'), p)
                    if closed:
                        last = choose(b.BOOL, no, yes, last)
                    if layer in ('method', 'both'):
                        first, last = (choose(b.BOOL, no, h, flag) for h in (first, last))
                    if wrong:
                        first = no
                    return (last, first) if reverse else (first, last)

                args = (b.BOOL,) if closed else (b.BOOL, step)
                d.theorem('example', b.every(*args, body=lambda *xs: eq_type(
                    b.ONE, b.BOOL, *sides(*xs))), b.fun(*args, body=lambda *xs: eq_refl(
                        b.ONE, b.BOOL, sides(*xs)[0])))
                yield f'proof-view-{layer}-{reverse}-{wrong}', d.encode(), wrong


def projection_cases():
    """Probe the diagnostic separately before ordinary admission.

    A stuck field can keep an input that a constructed field erases.
    Compare predicates and data classes below the same binders.
    """
    from copy import deepcopy

    nat, fn = b.NAT, b.arrow(b.NAT, b.NAT)

    def box(t):
        return b.call(b.const('Box'), t)

    def pack(t, x):
        return b.call(b.const('Box.mk'), t, x)

    def field(x):
        return b.project('Box', 0, x)

    def test(doc, name, args, ty, sides, changed, level=b.ONE):
        for rev in (False, True):
            branch = deepcopy(doc)

            def pair(*xs):
                p, q = sides(*xs)
                return (q, p) if rev else (p, q)

            branch.theorem('observe', b.every(*args, body=lambda *xs: eq_type(level, ty, *pair(*xs))),
                           b.fun(*args, body=lambda *xs: eq_refl(level, ty, pair(*xs)[0])))
            yield f'{name}-{rev}-{changed}', branch.encode(), changed

    for changed in (False, True):
        d = b.Library().need('Eq', 'Nat')
        d.family('Box', b.TYPE, [('mk', [lambda a: a])], [b.TYPE])
        ctx = (box(fn), box(nat), nat, nat)

        def at_two(f, value, i, j):
            hidden = b.call(b.fun(nat, body=lambda n: n), j if changed else i)
            return b.call(field(f), i), b.call(field(f), hidden)

        def at_one(f, value, i, j):
            u = b.call(field(f), i)
            return u, field(value if changed else pack(nat, u))

        yield from test(d, 'projected-call', ctx, nat, at_two, changed)
        yield from test(d, 'field-or-call', ctx, nat, at_one, changed)

        def reduced(f, value, i, j):
            h = b.fun(nat, body=lambda _: i)
            return b.call(field(pack(fn, h)), j), j if changed else i

        yield from test(d, 'field-erases-input', ctx, nat, reduced, changed)

        d = b.Library().need('Eq', 'Nat')
        d.family('Tagged', b.TYPE, [('mk', [nat])], [nat])
        receiver = b.every(nat, body=lambda i: b.call(b.const('Tagged'), i))

        def by_type(f, i, j):
            target = b.call(b.fun(nat, body=lambda n: n), j if changed else i)
            return b.project('Tagged', 0, b.call(f, i)), b.project('Tagged', 0, b.call(f, target))

        yield from test(d, 'field-of-family', (receiver, nat, nat), nat, by_type, changed)

        def ignore_tag(i, j):
            a = b.call(b.const('Tagged.mk'), i, i)
            c = b.call(b.const('Tagged.mk'), j, j if changed else i)
            return b.project('Tagged', 0, a), b.project('Tagged', 0, c)

        yield from test(d, 'constructed-fields', (nat, nat), nat, ignore_tag, changed)

        d = b.Library().need('Eq', 'Nat')
        pred = b.arrow(nat, b.PROP)
        d.define('predicate', b.arrow(pred, nat, pred),
                 b.fun(pred, nat, nat, body=lambda f, n, _: b.call(f, n)))

        def predicates(f, i, j):
            return b.call(b.const('predicate'), f, i), b.fun(nat, body=lambda _: b.call(f, j if changed else i))

        yield from test(d, 'predicate-input', (pred, nat, nat), pred, predicates, changed)

        d = b.Library().need('Nat', 'Quot')
        relation = b.const('R')
        d.axiom('R', b.arrow(nat, nat, b.PROP))
        cls = b.call(b.const('Quot', b.ONE), nat, relation)

        def make(n):
            return b.call(b.const('Quot.mk', b.ONE), nat, relation, n)

        d.define('hide', b.arrow(nat, cls), b.fun(nat, body=make))

        def by_class(i, j):
            return b.call(b.const('hide'), i), make(j if changed else i)

        yield from test(d, 'data-class', (nat, nat), cls, by_class, changed)

        def classes(q, i, j):
            def lift(a):
                respect = b.fun(nat, nat, lambda x, y: b.call(relation, x, y),
                                body=lambda *_: eq_refl(b.ONE, cls, make(a)))
                return b.call(b.const('Quot.lift', b.ONE, b.ONE), nat, relation, cls,
                              b.fun(nat, body=lambda _: b.call(b.const('hide'), a)), respect, q)

            return lift(i), lift(b.call(b.fun(nat, body=lambda a: a), j if changed else i))

        yield from test(d, 'quotient-valued-methods', (cls, nat, nat), cls, classes, changed)

    d = b.Library().need('Eq', 'Nat')
    d.axiom('P', b.PROP)
    prop = b.const('P')
    d.family('Evidence', b.TYPE, [('mk', [nat])], [prop])
    supply = b.every(prop, body=lambda h: b.call(b.const('Evidence'), h))

    def two_proofs(f, h, k):
        return b.project('Evidence', 0, b.call(f, h)), b.project('Evidence', 0, b.call(f, k))

    yield from test(d, 'proof-indices', (supply, prop, prop), nat, two_proofs, False)


def class_equality_controls():
    """The same proposition has an explicit proof and a wrong reflexivity witness."""
    u = b.U
    quot, mk = b.const('Quot', u), b.const('Quot.mk', u)
    signature = b.every(
        b.sort(u), lambda a: b.arrow(a, a, b.PROP), lambda a, _: a, lambda a, *_: a,
        lambda a, r, x, y: b.call(r, x, y),
        body=lambda a, r, x, y, h: eq_type(u, b.call(quot, a, r), b.call(mk, a, r, x), b.call(mk, a, r, y)))

    def cls(r):
        return b.call(b.const('Quot', b.ONE), b.NAT, r)

    def image(r, x):
        return b.call(b.const('Quot.mk', b.ONE), b.NAT, r, x)

    args = b.arrow(b.NAT, b.NAT, b.PROP), b.NAT, b.NAT, lambda r, x, y: b.call(r, x, y)
    for under in (False, True):
        def lhs(r, x):
            return b.call(b.fun(b.NAT, body=lambda z: image(r, z)), x) if under else image(r, x)

        statement = b.every(*args, body=lambda r, x, y, h: eq_type(b.ONE, cls(r), lhs(r, x), image(r, y)))
        for wrong in (False, True):
            d = b.Library().need('Nat', 'Quot')
            d.declare('axiom', 'Quot.sound', signature, levels=['u'], isUnsafe=False)

            def witness(r, x, y, h):
                if wrong:
                    return eq_refl(b.ONE, cls(r), lhs(r, x))
                return b.call(b.const('Quot.sound', b.ONE), b.NAT, r, x, y, h)

            d.theorem('observe', statement, b.fun(*args, body=witness))
            yield f'classes-with-equal-images-{under}-{wrong}', d.encode(), wrong


def cases():
    yield from reduced_input_controls()
    yield from function_observations()
    yield from recursive_proof_observations()
    yield from proof_presentations()
    yield from projection_cases()
    yield from class_equality_controls()
