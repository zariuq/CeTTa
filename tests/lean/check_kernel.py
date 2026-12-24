"""Check the kernel on complete documents, malformed prefixes and fresh exports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import inductive_blocks as blocks
import inductive_telescope_controls as telescopes
import literal_operations as literals
import nested_inductives as nested
import perf_ladder as workloads
import quotient_controls as quotients


def encode(rows):
    return b''.join(json.dumps(row, separators=(',', ':')).encode() + b'\n' for row in rows)


def declared_records(doc, *, small=None, no_eta=None):
    rows = list(map(json.loads, doc.lines))
    rows[0]['meta']['format']['version'] = '3.2.0'
    for row in rows:
        if 'inductive' not in row:
            continue
        block = row['inductive']
        family, = block['types']
        del family['isReflexive']
        eta = len(family['ctors']) == 1 and not family['numIndices']
        large = small is None or family['name'] != doc.name(small)
        if not large:
            for rec in block['recs']:
                rec['rules'] = []
        family.update(isImpredicative=False, isK=block['recs'][0]['k'],
                      hasProjections=eta, hasEta=eta and (no_eta is None or family['name'] != doc.name(no_eta)),
                      hasLargeElim=large)
    return encode(rows)


def dependent_units():
    """The type of map compares projections of the records under extra binders."""
    point, fiber, record = map(blocks.const, ('Point', 'Fiber', 'Record'))
    doc = blocks.Library().need('Eq')
    doc.family('Point', blocks.TYPE, [('mk', [])])
    doc.family('Fiber', blocks.TYPE, [('mk', [])], [point])

    def mapping(a, obj):
        return blocks.every(a, body=lambda x: blocks.call(fiber, blocks.call(obj, x)))

    doc.family('Record', blocks.TYPE, [('mk', [lambda a: blocks.arrow(a, point), mapping])], [blocks.TYPE])
    eq = blocks.const('Eq', blocks.ONE)
    refl = blocks.const('Eq.refl', blocks.ONE)
    decl = [blocks.TYPE, lambda a: blocks.call(record, a), lambda a, _: blocks.call(record, a)]
    doc.theorem('allEqual',
                blocks.every(*decl, body=lambda a, x, y: blocks.call(eq, blocks.call(record, a), x, y)),
                blocks.fun(*decl, body=lambda a, x, y: blocks.call(refl, blocks.call(record, a), y)))
    return declared_records(doc)


def unit_comparisons():
    """Looking through a field and applying a function can both revisit the parent comparison."""
    for data in (False, True):
        doc = blocks.Library().need('Bool', 'Eq')
        doc.family('Point', blocks.TYPE, [('mk', [blocks.BOOL] if data else [])])
        point = blocks.const('Point')
        function = blocks.arrow(blocks.BOOL, point)
        doc.family('Entry', blocks.TYPE, [('mk', [function])])
        entry = blocks.const('Entry')
        doc.family('Pair', blocks.TYPE, [('mk', [entry, entry])])
        pair = blocks.const('Pair')
        eq, refl = blocks.const('Eq', blocks.ONE), blocks.const('Eq.refl', blocks.ONE)
        doc.theorem('allEqual',
                    blocks.every(pair, pair, body=lambda x, y: blocks.call(eq, pair, x, y)),
                    blocks.fun(pair, pair, body=lambda x, y: blocks.call(refl, pair, y)))
        yield 'nested unit with data' if data else 'nested unit', declared_records(doc), not data


def nested_permissions():
    """Tree.rec_1 has an equation for Wrap.mk, but Wrap may forbid using it."""
    for large in (True, False):
        doc = blocks.Library().need('Bool', 'Eq')
        tree = blocks.const('Tree')
        wrap = blocks.call(blocks.const('Wrap'), tree)
        doc.family('Wrap', blocks.TYPE, [('mk', [lambda a: a])], [blocks.TYPE], large=large)
        doc.family('Tree', blocks.TYPE, [('leaf', []), ('node', [wrap])])

        leaf = blocks.const('Tree.leaf')
        value = blocks.call(blocks.const('Wrap.mk'), tree, leaf)
        base = blocks.const('Bool.true')
        methods = (blocks.fun(tree, body=lambda _: blocks.BOOL),
                   blocks.fun(wrap, body=lambda _: blocks.BOOL), base,
                   blocks.fun(wrap, blocks.BOOL, body=lambda _, ih: ih),
                   blocks.fun(tree, blocks.BOOL, body=lambda _, ih: ih))

        def compute(name, rec, arg):
            result = blocks.call(blocks.const(rec, blocks.ONE), *methods, arg)
            doc.theorem(name, blocks.call(blocks.const('Eq', blocks.ONE), blocks.BOOL, result, base),
                        blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.BOOL, base))

        small = None if large else 'Wrap'
        yield 'nested declarations', declared_records(doc, small=small), True
        compute('direct', 'Tree.rec', leaf)
        yield 'outer equation alone', declared_records(doc, small=small), True
        compute('nested', 'Tree.rec_1', value)
        yield 'nested equation', declared_records(doc, small=small), large


def byte_fields():
    """A literal exposes its payload. Constructor equality additionally needs eta."""
    doc = blocks.Library().need('Nat', 'Eq', 'List')
    const, call = blocks.const, blocks.call
    byte, array, data = const('UInt8'), const('Array', blocks.ZERO), const('ByteArray')
    doc.define('UInt8', blocks.TYPE, blocks.NAT)
    doc.define('UInt8.ofNat', blocks.arrow(blocks.NAT, byte), blocks.fun(blocks.NAT, body=lambda x: x))
    doc.family('Array', blocks.sort(blocks.up(blocks.U)),
               [('mk', [lambda a: call(const('List', blocks.U), a)])],
               [blocks.sort(blocks.up(blocks.U))], levels=['u'])
    doc.family('ByteArray', blocks.TYPE, [('mk', [call(array, byte)])])
    empty = call(const('Array.mk', blocks.ZERO), byte, call(const('List.nil', blocks.ZERO), byte))
    literal = doc._expr(('bytes', ''), {'byteArrayVal': ''})

    def equal(name, type_, x, y):
        level = [doc.level(blocks.ONE)]
        typ = doc.apps(doc.const('Eq', level), doc.term(type_), x, y)
        doc.add_thm(name, typ, doc.apps(doc.const('Eq.refl', level), doc.term(type_), y))

    def data_field(family, term):
        return doc._expr(('data', term), {'proj': {'idx': 0, 'struct': term, 'typeName': doc.name(family)}})

    equal('read', call(array, byte), data_field('ByteArray', literal), doc.term(empty))
    yield 'byte data without eta', declared_records(doc, no_eta='ByteArray'), True

    char, text = const('Char'), const('String')
    doc.define('Char', blocks.TYPE, blocks.NAT)
    doc.define('Char.ofNat', blocks.arrow(blocks.NAT, char), blocks.fun(blocks.NAT, body=lambda x: x))
    doc.family('String', blocks.TYPE, [('mk', [data])])
    chars = call(const('List', blocks.ZERO), char)
    payload = call(const('ByteArray.mk'), empty)
    word = call(const('String.mk'), payload)
    doc.define('String.ofList', blocks.arrow(chars, text), blocks.fun(chars, body=lambda _: word))
    string = doc._expr(('text', ''), {'strVal': ''})
    equal('utf8', data, data_field('String', string), literal)
    for name in ('ByteArray', 'String'):
        yield 'UTF-8 view without ' + name + ' eta', declared_records(doc, no_eta=name), True
    equal('restore', text, string, doc.term(word))
    yield 'text constructor with eta', declared_records(doc), True
    for name in ('ByteArray', 'String'):
        yield 'text constructor without ' + name + ' eta', declared_records(doc, no_eta=name), False

    # Include both an embedded zero and a byte outside ASCII. Preserve
    # every proof reference when changing the last byte of the literal.
    elements = call(const('List.nil', blocks.ZERO), byte)
    for value in (255, 0):
        elements = call(const('List.cons', blocks.ZERO), byte,
                        call(const('UInt8.ofNat'), blocks.numeral(value)), elements)
    expected = call(const('Array.mk', blocks.ZERO), byte, elements)
    nonempty = doc._expr(('bytes', '00ff'), {'byteArrayVal': '00ff'})
    equal('readNonempty', call(array, byte), data_field('ByteArray', nonempty), doc.term(expected))
    correct = declared_records(doc)
    yield 'nonempty byte data', correct, True
    changed = correct.replace(b'"byteArrayVal":"00ff"', b'"byteArrayVal":"00fe"')
    if changed == correct:
        raise ValueError('missing byte payload')
    yield 'changed byte data', changed, False


def quotient_package(doc, data):
    """The primitive supplies its constructors and eliminators together."""
    b = blocks
    u = b.U
    relation = [b.sort(u), lambda a: b.arrow(a, a, b.PROP)]
    level = ('max', b.ONE, u) if data else u
    ty = b.every(*relation, body=lambda *_: b.sort(level))
    doc.declare('quot', 'Quot', ty, levels=['u'], kind='type')
    quot, mk, eq = b.const('Quot', u), b.const('Quot.mk', u), b.const('Eq', b.V)
    ctor = b.every(*relation, lambda a, _: a, body=lambda a, r, _: b.call(quot, a, r))
    doc.declare('quot', 'Quot.mk', ctor, levels=['u'], kind='ctor')
    lift = b.every(
        *relation, b.sort(b.V), lambda a, r, t: b.arrow(a, t),
        lambda a, r, t, f: b.every(a, a, body=lambda x, y: b.arrow(
            b.call(r, x, y), b.call(eq, t, b.call(f, x), b.call(f, y)))),
        lambda a, r, *_: b.call(quot, a, r), body=lambda a, r, t, *_: t)
    doc.declare('quot', 'Quot.lift', lift, levels=['u', 'v'], kind='lift')
    ind = b.every(
        *relation, lambda a, r: b.arrow(b.call(quot, a, r), b.PROP),
        lambda a, r, pred: b.every(a, body=lambda x: b.call(pred, b.call(mk, a, r, x))),
        lambda a, r, *_: b.call(quot, a, r), body=lambda _a, _r, pred, _step, q: b.call(pred, q))
    doc.declare('quot', 'Quot.ind', ind, levels=['u'], kind='ind')


def computed_units():
    """The codomain becomes a point only after opening a product."""
    b = blocks
    point, true = b.const('Point'), b.const('True')
    eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
    for carrier, data in [('lift', False), ('wrapped', False), ('let', False),
                          ('lift', True), ('wrapped', True), ('let', True)]:
        doc = b.Library().need('Nat', 'True', 'Eq')
        doc.family('Point', b.TYPE, [('mk', [b.NAT] if data else [])])
        if carrier == 'let':
            def identity(t):
                ty = b.arrow(b.NAT, t)
                return b.fun(ty, ty, body=lambda x, y: b.call(
                    b.fun(b.call(eq, ty, x, y), body=lambda _: b.const('True.intro')),
                    b.call(refl, ty, x)))

            statement = b.let(b.TYPE, point, lambda t: b.arrow(b.arrow(b.NAT, t), b.arrow(b.NAT, t), true))
            proof = b.let(b.TYPE, point, identity)
            doc.theorem('twoMaps', statement, proof)
        else:
            quotient_package(doc, True)
            rel = b.fun(b.NAT, b.NAT, body=lambda *_: true)
            lift = b.const('Quot.lift', b.ONE, b.up(b.ONE))
            mk = b.const('Quot.mk', b.ONE)
            constant = b.fun(b.NAT, body=lambda _: point)
            respect = b.fun(b.NAT, b.NAT, true, body=lambda *_:
                            b.call(b.const('Eq.refl', b.up(b.ONE)), b.TYPE, point))
            ty = b.every(b.NAT, body=lambda x: b.call(lift, b.NAT, rel, b.TYPE, constant,
                                                     respect, b.call(mk, b.NAT, rel, x)))
            if carrier == 'wrapped':
                doc.family('Container', b.TYPE, [('mk', [ty])])
                ty = b.const('Container')
            doc.theorem('twoMaps', b.every(ty, ty, body=lambda x, y: b.call(eq, ty, x, y)),
                        b.fun(ty, ty, body=lambda x, _: b.call(refl, ty, x)))
        label = f'codomain from {carrier}'
        yield label + (' with data' if data else ''), declared_records(doc), not data
        if carrier == 'lift' and not data:
            rows = list(map(json.loads, declared_records(doc).splitlines()))
            family = next(row['inductive'] for row in rows
                          if 'inductive' in row and row['inductive']['types'][0]['name'] == doc.name('Point'))
            family['types'][0]['isK'] = True
            family['recs'][0]['k'] = True
            yield label + ' with illegal K', encode(rows), False
        if not data:
            yield label + ' without eta', declared_records(doc, no_eta='Point'), False
            if carrier == 'wrapped':
                yield label + ' without outer eta', declared_records(doc, no_eta='Container'), False


def open_classes():
    """A theorem may expose a class at every input without forcing that input."""
    b = blocks
    doc = b.Library().need('Nat', 'True', 'Eq')
    quotient_package(doc, False)
    true, intro = b.const('True'), b.const('True.intro')
    rel = b.fun(true, true, body=lambda *_: true)
    cls = b.call(b.const('Quot', b.ZERO), true, rel)
    value = b.call(b.const('Quot.mk', b.ZERO), true, rel, intro)
    doc.theorem('classAt', b.arrow(true, cls), b.fun(true, body=lambda _: value))
    zero = b.const('Nat.zero')
    eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
    constant = b.fun(true, body=lambda _: zero)
    respect = b.fun(true, true, true, body=lambda *_: b.call(refl, b.NAT, zero))

    def lifted(q):
        return b.call(b.const('Quot.lift', b.ZERO, b.ONE), true, rel, b.NAT, constant, respect, q)

    def test(name, argument, result, domain=true):
        doc.theorem(name, b.every(domain, body=lambda x: b.call(eq, b.NAT, lifted(argument(x)), result)),
                    b.fun(domain, body=lambda _: b.call(refl, b.NAT, result)))

    test('openClass', lambda x: b.call(b.const('classAt'), x), zero)
    yield 'open class', doc.encode(), True
    # Reuse a checked head through application, local binding and
    # a partial constructor. The payload itself need not be inspected.
    doc.theorem('calling', b.arrow(true, cls),
                b.fun(true, body=lambda x: b.call(b.const('classAt'), x)))
    doc.theorem('functionClass', b.arrow(true, cls), b.call(b.const('Quot.mk', b.ZERO), true, rel))
    doc.theorem('localClass', b.arrow(true, cls), b.fun(true, body=lambda _:
                b.let(true, intro, lambda h: b.call(b.const('Quot.mk', b.ZERO), true, rel, h))))
    for fun in ('calling', 'functionClass', 'localClass'):
        test('lifted' + fun, lambda x: b.call(b.const(fun), x), zero)
    for version in ('4.36.0', '4.37.1'):
        rows = list(map(json.loads, doc.lines))
        rows[0]['meta']['lean'] = {'version': version}
        yield 'open class heads at ' + version, encode(rows), True
    test('wrongClass', lambda x: b.call(b.const('classAt'), x), b.call(b.const('Nat.succ'), zero))
    yield 'changed class result', doc.encode(), False


def sound_statements():
    """Policy is checked on an already formed statement."""
    b = blocks
    for changed in ['none', 'level', 'endpoint']:
        doc = b.Library().need('Eq')
        quotient_package(doc, True)
        u = b.U
        level = u if changed == 'level' else ('max', b.ONE, u)
        eq, quot, mk = b.const('Eq', level), b.const('Quot', u), b.const('Quot.mk', u)
        args = [b.sort(u), lambda a: b.arrow(a, a, b.PROP), lambda a, _: a,
                lambda a, *_: a, lambda _, r, x, y: b.call(r, x, y)]
        statement = b.every(*args, body=lambda a, r, x, y, _: b.call(
            eq, b.call(quot, a, r), b.call(mk, a, r, x),
            b.call(mk, a, r, x if changed == 'endpoint' else y)))
        doc.declare('axiom', 'Quot.sound', statement, levels=['u'], isUnsafe=False)
        yield changed, declared_records(doc)


def observation_instances():
    """The same numeric computation at a data level and a proof level."""
    b = blocks
    doc = b.Library().need('Nat')
    doc.family('Marker', b.sort(b.V), [('mk', [])], levels=['v'])
    ty = b.const('Marker', b.V)
    doc.define('wrapped', ty, b.const('Marker.mk', b.V), ['v'])
    value = b.call(b.const('Marker.rec', b.ONE, b.V),
                   b.fun(ty, body=lambda _: b.NAT), b.numeral(17), b.const('wrapped', b.V))
    doc.define('answer', b.NAT, value, ['v'])
    for release in ('4.36.0', '4.37.1', '4.38.0-rc1'):
        lines = declared_records(doc).splitlines() if release == '4.38.0-rc1' else doc.lines
        rows = list(map(json.loads, lines))
        rows[0]['meta']['lean'] = {'version': release}
        yield encode(rows)


def release_cases(*, derivable=False):
    """Distinguish release observations from the existence of an explicit derivation."""
    b = blocks
    eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
    zero = b.const('Nat.zero')

    def at(label, doc, old, newer, proved=True):
        header, *body = map(json.loads, doc.lines)
        for tag, good in [('4.36.0', old), ('4.37.0', newer), ('4.37.1', newer)]:
            header['meta']['lean'] = {'version': tag}
            yield label + ' at ' + tag, encode([header, *body]), proved if derivable else good

    # The constructor field is forced by the index. It can be recovered
    # directly, but starting in 4.37 the major is no longer evaluated.
    for form in ('direct', 'definition', 'theorem', 'opaque', 'beta', 'let', 'literal', 'literal-direct'):
        doc = b.Library().need('Nat', 'Eq')
        doc.family('PointAt', b.PROP, [('at', [b.NAT], lambda i: [i])], indices=[b.NAT])
        family = b.const('PointAt')
        prop = b.call(family, zero)
        proof = b.call(b.const('PointAt.at'), zero)
        if form == 'literal':
            doc.define('alias', prop, proof)
            proof = b.const('alias')
        elif form in ('definition', 'theorem', 'opaque'):
            put = {'definition': doc.define, 'theorem': doc.theorem, 'opaque': doc.opaque}[form]
            put('stored', prop, proof)
            proof = b.const('stored')
        elif form == 'beta':
            proof = b.call(b.fun(prop, body=lambda x: x), proof)
        elif form == 'let':
            proof = b.let(prop, proof, lambda x: x)
        motive = b.fun(b.NAT, lambda i: b.call(family, i), body=lambda *_: b.NAT)
        value = b.call(b.const('PointAt.rec', b.ONE), motive, b.fun(b.NAT, body=lambda i: i), zero, proof)
        # A literal invites the fast numeric observer. It must not
        # compute a proof that the typed recursor would leave alone.
        result = b.numeral(0) if form.startswith('literal') else zero
        doc.theorem('observe', b.call(eq, b.NAT, value, result), b.call(refl, b.NAT, result))
        yield from at('indexed proof ' + form, doc, form != 'opaque', form in ('direct', 'literal-direct'))

    # A proof of And can be rebuilt from its projections in a large recursor.
    doc = b.Library().need('Nat', 'Eq', 'True', 'And')
    true = b.const('True')
    both = b.call(b.const('And'), true, true)
    motive = b.fun(both, body=lambda _: b.NAT)
    minor = b.fun(true, true, body=lambda *_: zero)
    value = b.call(b.const('And.rec', b.ONE), true, true, motive, minor)
    doc.theorem('neutral', b.every(both, body=lambda h: b.call(eq, b.NAT, b.call(value, h), zero)),
                b.fun(both, body=lambda _: b.call(refl, b.NAT, zero)))
    yield from at('neutral proof of a record', doc, False, True)

    # Constructor eta reaches a function in 4.37. General uniqueness
    # of functions into a point is a separate, later extension.
    for second in ('Point', 'Nat'):
        doc = b.Library().need('Nat', 'Eq')
        doc.family('Point', b.TYPE, [('unit', [])])
        point = b.const('Point')
        doc.family('Pair', b.TYPE, [('mk', [point, b.const(second)])])
        ty = b.arrow(b.const(second), b.const('Pair'))
        partial = b.call(b.const('Pair.mk'), b.const('Point.unit'))
        doc.theorem('partialPair', b.every(ty, body=lambda f: b.call(eq, ty, f, partial)),
                    b.fun(ty, body=lambda f: b.call(refl, ty, f)))
        yield from at('partial constructor with ' + second, doc, False, second == 'Point', second == 'Point')


def exchange_cases():
    """Compare local evidence and fresh checking with only the header changed."""
    cases = {}
    for label, data, accepted in release_cases():
        name, version = label.rsplit(' at ', 1)
        cases.setdefault(name, {})[version] = data, accepted
    for name, instances in cases.items():
        historical, old = instances['4.36.0']
        for version in ('4.37.0', '4.37.1'):
            later, new = instances[version]
            if new == old:
                continue
            source, target = (historical, later) if old else (later, historical)
            if source.split(b'\n', 1)[1] != target.split(b'\n', 1)[1]:
                raise AssertionError((name, version, 'changed declaration records'))
            prefix, theorem, tail = target.rsplit(b'\n', 2)
            if tail or 'thm' not in json.loads(theorem):
                raise AssertionError((name, version, 'missing final theorem'))
            yield name == 'indexed proof literal', (source, target, prefix + b'\n')


def proof_payloads(*, derivable=False):
    """A constructor licence is local to the observation. It says
    nothing about what the payload itself will compute to."""
    b = blocks
    zero = b.const('Nat.zero')
    eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
    for form in ('argument', 'ignored', 'hidden', 'defined', 'witness', 'alias'):
        doc = b.Library().need('True', 'Nat', 'Eq')
        quotient_package(doc, False)
        doc.family('PointAt', b.PROP, [('intro', [b.NAT], lambda i: [i])], indices=[b.NAT])
        family = b.const('PointAt')
        p = b.call(family, zero)
        intro = b.call(b.const('PointAt.intro'), zero)
        true = b.const('True')
        relation = b.fun(p, p, body=lambda *_: true)
        cls = b.call(b.const('Quot', b.ZERO), p, relation)
        put = b.call(b.const('Quot.mk', b.ZERO), p, relation)
        motive = b.fun(b.NAT, lambda i: b.call(family, i), body=lambda *_: b.NAT)
        step = b.fun(b.NAT, body=lambda n: n)
        read = b.call(b.const('PointAt.rec', b.ONE), motive, step, zero)
        respects = b.fun(p, p, true, body=lambda x, *_: b.call(refl, b.NAT, b.call(read, x)))
        lift = b.call(b.const('Quot.lift', b.ZERO, b.ONE), p, relation, b.NAT, read, respects)
        if form == 'hidden':
            doc.opaque('input', p, intro)
        if form == 'defined':
            doc.define('input', p, intro)
        if form == 'witness':
            doc.theorem('input', p, intro)
        ignores = form in ('ignored', 'alias')
        doc.theorem('classified', b.arrow(p, cls),
                    b.fun(p, body=lambda h: b.call(put, intro if ignores else h)))

        def lhs(h):
            argument = b.const('input') if form in ('hidden', 'defined', 'witness') else h
            name = 'alternate' if form == 'alias' else 'classified'
            return b.call(lift, b.call(b.const(name), argument))

        doc.theorem('observation', b.every(p, body=lambda h: b.call(eq, b.NAT, lhs(h), zero)),
                    b.fun(p, body=lambda _: b.call(refl, b.NAT, zero)))
        rows = list(map(json.loads, doc.lines))
        if form == 'alias':
            alias, = (r['str'] for r in rows if r.get('str', {}).get('str') == 'alternate')
            alias['str'] = 'classified'
        for release in ('4.36.0', '4.37.1'):
            rows[0]['meta']['lean'] = {'version': release}
            # Every payload in this family has type PointAt zero.
            # The index determines the field even for a neutral proof.
            good = derivable or ignores or release == '4.36.0' and form in ('defined', 'witness')
            data = encode(rows)
            if form == 'alias':
                data = data.replace(b'"classified"', b'"classifi\\u0065d"', 1)
            yield 'proof payload ' + form + ' at ' + release, data, good


def metadata_indices():
    """Only records after the header allocate entries in the expression table."""
    a = dict(levelParams=[], type=1, isUnsafe=False)
    rows = [
        {"meta": {"format": {"version": "3.1.0"}, "extra": {"ie": 0}}},
        {"in": 1, "str": {"pre": 0, "str": "A"}},
        {"in": 2, "str": {"pre": 0, "str": "B"}},
        {"ie": 1, "sort": 0},
        {"axiom": dict(a, name=1)},
        {"axiom": dict(a, name=2)},
    ]
    yield 'opaque expression index in header', encode(rows), True
    rows[-1]["axiom"]["type"] = 0
    yield 'metadata cannot define an expression', encode(rows), False


def indexed_fields():
    """Recover two fields in reverse order under a universe parameter."""
    b = blocks
    for release in ('4.36.0', '4.37.1'):
        for index in (0, 1):
            for wrong in (False, True):
                doc = b.Library().need('Nat', 'Eq')
                doc.family('Reversed', b.PROP, [('pair', [b.NAT, b.NAT], lambda _, x, y: [y, x])],
                           params=[b.sort(b.up(b.V))], indices=[b.NAT, b.NAT], levels=['v'])
                family = b.call(b.const('Reversed', b.ZERO), b.NAT)
                a, c = b.numeral(2), b.numeral(5)
                prop = b.call(family, a, c)
                motive = b.fun(b.NAT, b.NAT, lambda x, y: b.call(family, x, y),
                               body=lambda *_: b.NAT)
                minor = b.fun(b.NAT, b.NAT, body=lambda x, y: (x, y)[index])
                read = b.call(b.const('Reversed.rec', b.ONE, b.ZERO), b.NAT, motive, minor, a, c)
                result = (c, a)[1-index if wrong else index]
                doc.theorem('observe',
                            b.every(prop, body=lambda h: b.call(b.const('Eq', b.ONE), b.NAT,
                                                                b.call(read, h), result)),
                            b.fun(prop, body=lambda _: b.call(b.const('Eq.refl', b.ONE), b.NAT, result)))
                rows = list(map(json.loads, doc.lines))
                rows[0]['meta']['lean'] = {'version': release}
                yield f'index {index} at {release}, wrong={wrong}', encode(rows), not wrong


def version_cases(*, derivable=False):
    """The declaration selects its eliminator, and its fields must justify the selection."""
    yield from unit_comparisons()
    yield from computed_units()
    yield from release_cases(derivable=derivable)
    yield from proof_payloads(derivable=derivable)
    yield from open_classes()
    yield from nested_permissions()
    yield from byte_fields()
    yield 'dependent unit fields', dependent_units(), True
    for large in (True, False):
        doc = blocks.Document()
        doc.family('N', blocks.TYPE, [('zero', []), ('succ', [blocks.const('N')])], large=large)
        rows = list(map(json.loads, doc.lines))
        block = rows[-1]['inductive']
        family, = block['types']
        rec, = block['recs']
        del family['isReflexive']
        family.update(isImpredicative=False, isK=False, hasEta=False,
                      hasProjections=False, hasLargeElim=large)
        if not large:
            with_rules = encode(rows)
            rec['rules'] = []
            yield 'small elimination with computation', with_rules, False
        yield 'transitional features', encode(rows), True
        rows[0]['meta']['format']['version'] = '3.2.0'
        yield 'declared elimination', encode(rows), True
        for key in ('hasLargeElim', 'isK', 'isImpredicative', 'hasEta', 'hasProjections'):
            family[key] = not family[key]
            yield 'changed ' + key, encode(rows), False
            family[key] = not family[key]
        family['isReflexive'] = False
        yield 'conflicting feature encodings', encode(rows), False
    doc = blocks.Document()
    doc.family('Wrap', blocks.sort(blocks.U), [('mk', [lambda a: a])],
               [blocks.sort(blocks.U)], levels=['u'], large=True)
    rows = list(map(json.loads, doc.lines))
    yield 'polymorphic record without declared features', encode(rows), False
    rows[0]['meta']['format']['version'] = '3.2.0'
    yield 'missing features', encode(rows), False
    family, = rows[-1]['inductive']['types']
    del family['isReflexive']
    family.update(isImpredicative=False, isK=False, hasEta=True,
                  hasProjections=True, hasLargeElim=True)
    yield 'polymorphic record with eta and projections', encode(rows), True
    family['hasEta'] = False
    yield 'polymorphic record without eta', encode(rows), False

    # A legacy document can select the new format by its first family
    # only before the first declaration has been admitted.
    doc = blocks.Document()
    doc.add_def('P', doc.sort(doc.lsucc(0)), doc.sort(0))
    doc.family('U', blocks.TYPE, [('mk', [])], large=True)
    rows = list(map(json.loads, doc.lines))
    family, = rows[-1]['inductive']['types']
    del family['isReflexive']
    family.update(isImpredicative=False, isK=False, hasEta=True,
                  hasProjections=True, hasLargeElim=True)
    yield 'late switch of logic', encode(rows), False
    rows[0]['meta']['format']['version'] = '3.2.0'
    yield 'consistent logic', encode(rows), True
    for value, valid in (('00ff', True), ('', True), ('a0c', False), ('z1', False), ('\0b', False)):
        yield 'byte literal encoding', encode([*rows, dict(ie=doc.next_e, byteArrayVal=value)]), valid


def conversion_cases():
    """One use each of proof irrelevance, eta and beta, and the same use where it does not hold."""
    b = blocks
    for sort, good in (b.PROP, True), (b.TYPE, False):
        d = b.Document()
        d.axiom('P', sort)
        d.axiom('a', b.const('P'))
        d.axiom('b', b.const('P'))
        d.axiom('F', b.arrow(b.const('P'), b.TYPE))
        d.axiom('x', b.call(b.const('F'), b.const('a')))
        d.define('other', b.call(b.const('F'), b.const('b')), b.const('x'))
        yield 'another inhabitant of ' + ('a proposition' if good else 'a type'), d, good
    for good in True, False:
        d = b.Document()
        ty = b.arrow(b.TYPE, b.TYPE)
        types = ty, ty, b.arrow(ty, b.TYPE), lambda f, g, G: b.call(G, f)
        d.define('expanded', b.every(*types, body=lambda f, g, G, x: b.call(
                     G, b.fun(b.TYPE, body=lambda y: b.call(f if good else g, y)))),
                 b.fun(*types, body=lambda f, g, G, x: x))
        yield ('a function' if good else 'another function') + ' expanded for f', d, good
    for name, good in ('A', True), ('B', False):
        d = b.Document()
        d.axiom('A', b.TYPE)
        d.axiom('B', b.TYPE)
        d.axiom('x', b.const('A'))
        d.define('applied', b.call(b.fun(b.TYPE, body=lambda x: x), b.const(name)), b.const('x'))
        yield f'the identity at {name} for A', d, good


def diagnosis_cases():
    """Distinguish a required mismatch from a discarded comparison."""
    for keep in (False, True):
        b = workloads.NDJSONBuilder()
        prop, typ = b.sort(0), b.sort(b.lsucc(0))
        b.add_def('F', b.pi('A', typ, typ), b.lam('A', typ, b.bvar(0) if keep else prop))
        b.add_def('P', b.app(b.const('F'), prop), b.pi('a', prop, b.bvar(0)))
        b.add_def('Q', b.app(b.const('F'), b.pi('a', prop, prop)), b.const('P'))
        yield 'dependent result' if keep else 'discarded argument', b.encode(), (
            'rejected' if keep else 'accepted'), 'function type' if keep else 'checked'
    for level in (0, 1):
        b = workloads.NDJSONBuilder()
        b.add_eq()
        u = b.lsucc(0) if level else 0
        x, y, a = b.bvar(1), b.bvar(0), b.bvar(2)
        claim = b.apps(b.const('Eq', [u]), a, x, y)
        witness = b.apps(b.const('Eq.refl', [u]), a, x)
        b.add_thm('test', b.pi('A', b.sort(u), b.pi('x', y, b.pi('y', x, claim))),
                  b.lam('A', b.sort(u), b.lam('x', y, b.lam('y', x, witness))))
        yield 'proof or data', b.encode(), ('rejected' if level else 'accepted'), (
            'different local variables' if level else 'checked')
    b = workloads.NDJSONBuilder()
    b.add_def('large', b.sort(0), b.sort(b.lsucc(0)))
    yield 'universe', b.encode(), 'rejected', 'different universes'
    # A numeral can stand opposite a constructor.
    for spelled, number in ((2, 2), (2, 3), (2, 1), (0, 1), (3, 0)):
        b = workloads.NDJSONBuilder()
        b.add_eq()
        b.add_nat_like('Nat')
        nat, term = b.const('Nat'), b.const('Nat.zero')
        for _ in range(spelled):
            term = b.app(b.const('Nat.succ'), term)
        b.add_def('spelled', nat, term)
        u, value = b.lsucc(0), b.nat_val(number)
        b.add_thm('test', b.apps(b.const('Eq', [u]), nat, b.const('spelled'), value),
                  b.apps(b.const('Eq.refl', [u]), nat, value))
        yield f'{number} for {spelled} successors', b.encode(), ('accepted' if number == spelled else 'rejected'), (
            'checked' if number == spelled else 'different natural numbers')
    b = workloads.NDJSONBuilder()
    b.add_def('unlicensed', b.sort(0), b.nat_val(1))
    yield 'missing numeral expansion', b.encode(), 'declined', 'value typing'
    b = workloads.NDJSONBuilder()
    b.add_def('P', b.sort(b.lsucc(0)), b.sort(0))
    for flag in ('unsafe', 'partial', 'future'):
        yield flag, b.encode().replace(b'"safe"', json.dumps(flag).encode()), 'declined', (
            'unknown definition safety' if flag == 'future' else 'unsafe or partial declaration')
    # Such a declaration is no part of the logic. One that uses it is wrong,
    # and a mistake after it is still found.
    for flag, later, verdict, reason in (
            ('unsafe', 'use', 'rejected', 'constant not in the admitted prefix'),
            ('partial', 'use', 'rejected', 'constant not in the admitted prefix'),
            ('unsafe', 'mistake', 'rejected', 'different universes'),
            ('partial', 'other', 'declined', 'unsafe or partial declaration')):
        b = workloads.NDJSONBuilder()
        b.add_def('P', b.sort(b.lsucc(0)), b.sort(0))
        b.lines[-1] = b.lines[-1].replace('"safe"', json.dumps(flag))
        if later == 'mistake': b.add_def('Q', b.sort(0), b.sort(b.lsucc(0)))
        else: b.add_def('Q', b.sort(b.lsucc(0)), b.const('P') if later == 'use' else b.sort(0))
        yield flag + ', then ' + later, b.encode(), verdict, reason
    # Two chains f 0 (f 0 ... n) of any function f, with different numbers at their ends.
    for depth, partial in (1, True), (3, False), (3, True):
        b = Counting()

        def chain(f, x):
            for _ in range(depth):
                x = b.call(f, b.zero, x) if partial else b.call(f, x)
            return x

        b.claim((b.binary if partial else b.unary,), b.nat, lambda f: chain(f, b.zero), lambda f: chain(f, b.lit(1)))
        yield f'the ends of two chains of {depth} calls', b.encode(), 'rejected', 'different natural numbers'


def literal_type_cases():
    """A literal needs Lean's own type of its name. A document can declare another one."""
    nat, zero, succ = blocks.NAT, ('zero', []), ('succ', [blocks.NAT])
    string, chars = blocks.const('String'), blocks.call(blocks.const('List', blocks.ZERO), blocks.const('Char'))
    false = blocks.every(blocks.PROP, body=lambda p: p)
    other = 'literal type declared otherwise than in Lean'

    def number(verdict, reason, declare, ty=nat):
        doc = blocks.Library()
        declare(doc)
        doc.define('five', ty, blocks.numeral(5))
        return doc.encode(), verdict, reason

    def family(*constructors, kind=blocks.TYPE, **options):
        return lambda doc: doc.family('Nat', kind, constructors, **options)

    def text(verdict, reason, declare):
        doc = blocks.Library().need('Nat', 'List')
        doc.axiom('Char', blocks.TYPE)
        declare(doc)
        doc.define('abc', string, ('str', 'abc'))
        return doc.encode(), verdict, reason

    def structure(*constructors, kind=blocks.TYPE):
        return lambda doc: doc.family('String', kind, constructors)

    def absurd(name, literal):
        """A value of a type without constructors proves everything."""
        doc = blocks.Document()
        doc.family(name, blocks.TYPE, [])
        doc.theorem('contradiction', false, blocks.call(
            blocks.const(name + '.rec', blocks.ZERO), blocks.fun(blocks.const(name), body=lambda _: false), literal))
        return doc.encode(), 'rejected', other

    yield 'the numbers of Lean', *number('accepted', 'checked', family(zero, succ))
    yield 'an axiom for the numbers', *number('rejected', other, lambda doc: doc.axiom('Nat', blocks.TYPE))
    yield 'a definition for the numbers', *number('rejected', other, lambda doc: doc.define('Nat', blocks.TYPE, blocks.PROP))
    yield 'numbers as proofs', *number('rejected', other, family(zero, succ, kind=blocks.PROP))
    yield 'numbers without a successor', *number('rejected', other, family(zero))
    yield 'the successor first', *number('rejected', other, family(succ, zero))
    yield 'numbers in each universe', *number('rejected', other, lambda doc: doc.family(
        'Nat', blocks.sort(blocks.up(blocks.U)), [zero, ('succ', [blocks.const('Nat', blocks.U)])], levels=['u']),
        blocks.const('Nat', blocks.ZERO))
    yield 'other names of the constructors', *number('rejected', other, family(('null', []), ('next', [nat])))
    yield 'numbers without constructors', *absurd('Nat', blocks.numeral(0))
    yield 'strings without constructors', *absurd('String', ('str', 'x'))
    yield 'one string', *text('rejected', other, structure(('empty', [])))
    yield 'two kinds of strings', *text('rejected', other, structure(('mk', [chars]), ('other', [chars])))
    yield 'strings as proofs', *text('rejected', other, structure(('mk', [chars]), kind=blocks.PROP))
    # Neither document gives the literal a reading, but both can belong to a correct one:
    # an earlier Lean had this constructor, and an axiom stands for any type.
    yield 'strings by their characters', *text('declined', 'value typing', structure(('mk', [chars])))
    yield 'an axiom for the strings', *text('declined', 'value typing', lambda doc: doc.axiom('String', blocks.TYPE))


def shared_difference(depth):
    """Two terms g t t that differ at every leaf, each written with one record a level."""
    b = Counting()
    b._emit({'axiom': dict(name=b.name('c'), type=b.nat(0), levelParams=[], isUnsafe=False)})

    def tower(g, x):
        def build(at):
            fn, t = g(at), x(at)
            for _ in range(depth):
                t = b.apps(fn, t, t)
            return t
        return build

    b.claim((b.binary, b.nat), b.nat, tower, lambda g, _: tower(g, b.ref('c')))
    return b.encode()


def equality_cases():
    """Keep the quotient statement fixed while varying the equality declaration."""
    for kind in ('empty', 'by name', 'by definition', 'renamed constructor'):
        b = workloads.NDJSONBuilder()
        b.add_eq()
        block = json.loads(b.lines.pop())['inductive']
        u, v = b.lparam('u_1'), b.lparam('u')
        x, y, z, w = map(b.bvar, range(4))
        if kind == 'by name':
            for entry in block['types'] + block['ctors']:
                b._emit({'axiom': {key: entry[key] for key in ('name', 'levelParams', 'type', 'isUnsafe')}})
        elif kind == 'by definition':
            # Eq has the expected type, but Eq a a reduces to ∀ p : Prop, p.
            bottom = b.pi('p', b.sort(0), x)
            body = b.lam('α', b.sort(u), b.lam('a', x, b.lam('b', y, bottom)), 'implicit')
            b._emit({'def': dict(name=b.name('Eq'), all=[b.name('Eq')], levelParams=[b.name('u_1')],
                                 safety='safe', hints={'regular': 1}, type=block['types'][0]['type'],
                                 value=body)})
        else:
            if kind == 'empty':
                # The eliminator of an empty family has no minor premise.
                eq = b.const('Eq', [u])
                motive = b.pi('b', y, b.pi('t', b.apps(eq, z, y, x), b.sort(v)))
                body = b.pi('b', z, b.pi('t', b.apps(eq, w, z, x), b.apps(z, y, x)), 'implicit')
                rec = b.pi('α', b.sort(u), b.pi('a', x, b.pi('motive', motive, body), 'implicit'), 'implicit')
                block['types'][0]['ctors'] = []
                block['ctors'] = []
                block['recs'][0].update(k=False, numMinors=0, rules=[], type=rec)
            b._emit({'inductive': block})
        prefix = len(b.lines)
        relation = b.pi('a', x, b.pi('b', y, b.sort(0)))
        quotient = b.pi('α', b.sort(v), b.pi('r', relation, b.sort(v)), 'implicit')
        b._emit({'quot': dict(name=b.name('Quot'), kind='type', levelParams=[b.name('u')], type=quotient)})
        rows = [json.loads(line) for line in b.lines]
        if kind == 'renamed constructor':
            next(r for r in rows if r.get('in') == b.name('Eq.refl'))['str']['str'] = 'diagonal'
        yield kind, encode(rows[:prefix]), encode(rows), kind == 'renamed constructor'


def scaling_cases(arena):
    """Keep the operations, vary their common radix and test both directions."""
    data = (arena / 'good/bugs/nat-shift-huge.ndjson').read_bytes()
    rows = [json.loads(row) for row in data.splitlines()]
    names = {r['str']['str']: r['in'] for r in rows if 'str' in r}
    exprs = {r['ie']: r for r in rows if 'ie' in r}
    factor, = [r for r in rows if r.get('natVal') == '2']
    arg, = [r['ie'] for r in rows if r.get('natVal') == '42']
    targets = [names['natShiftRightHuge'], names['natShiftLeftZeroHuge']]
    for i, row in enumerate(rows):
        thm = row.get('thm')
        if not thm or thm['name'] not in targets:
            continue
        left = thm['name'] == targets[1]
        # Reuse the exported Eq and Eq.refl at Nat, replacing just the
        # final application and claim. The other test is independent.
        prefix = [r for r in rows[:i] if r.get('thm', {}).get('name') not in targets]
        equality = exprs[exprs[thm['type']]['app']['fn']]['app']['fn']
        refl = exprs[thm['value']]['app']['fn']
        op = next(r['ie'] for r in prefix if r.get('const', {}).get('name') == names[
            'shiftLeft' if left else 'shiftRight'])
        start = max(r['ie'] for r in prefix if 'ie' in r) + 1
        for radix in (0, 1, 2, 3):
            factor['natVal'] = str(radix)
            want = 42 * radix**2 if left else 42 // radix**2 if radix else 0
            binary = 42 * 4 if left else 42 // 4
            for value in (want, binary if binary != want else want + 1):
                tail = [{'natVal': '2'}, {'natVal': str(value)}]

                def app(f, x):
                    tail.append({'app': {'fn': f, 'arg': x}})
                    return start + len(tail) - 1

                lhs = app(app(op, arg), start)
                claim = dict(thm, type=app(app(equality, lhs), start + 1), value=app(refl, lhs))
                packet = [dict(e, ie=start + j) for j, e in enumerate(tail)]
                yield f'scale {left=} {radix=} {value=}', encode(prefix + packet + [{'thm': claim}]), value == want
        factor['natVal'] = '2'


class Terms(workloads.NDJSONBuilder):
    """An export written with Python functions for binders.

    A term is a function from the number of enclosing binders to the index
    of its expression."""

    def ref(self, name, *levels):
        return lambda d: self.const(name, levels)

    def lit(self, n):
        return lambda d: self.nat_val(n)

    def call(self, f, *xs):
        return lambda d: self.apps(f(d), *[x(d) for x in xs])

    def field(self, record, i, x):
        return lambda d: self._expr(('proj', record, i, x(d)), {
            'proj': {'idx': i, 'struct': x(d), 'typeName': self.name(record)}})

    def bind(self, make, types, body):
        def build(d, i, bound):
            if i == len(types):
                return body(*bound)(d)
            return make('x', types[i](d), build(d + 1, i + 1, bound + [lambda e: self.bvar(e - d - 1)]))
        return lambda d: build(d, 0, [])

    def fun(self, *types, body):
        return self.bind(self.lam, types, body)

    def every(self, *types, body):
        return self.bind(self.pi, types, body)

    def arrow(self, *types):
        return self.every(*types[:-1], body=lambda *_: types[-1])

    def define(self, name, ty, value, height=1):
        """A definition. Height None makes it an abbreviation."""
        n, ty, value = self.name(name), ty(0), value(0)
        self._emit({'def': dict(all=[n], hints='abbrev' if height is None else {'regular': height},
                                levelParams=[], name=n, safety='safe', type=ty, value=value)})
        return self.ref(name)

    def claim(self, variables, ty, left, right):
        """State an equation and prove it by reflexivity."""
        one = self.lsucc(0)
        eq, refl = self.ref('Eq', one), self.ref('Eq.refl', one)
        self.add_thm('claim', self.every(*variables, body=lambda *v: self.call(eq, ty, left(*v), right(*v)))(0),
                     self.fun(*variables, body=lambda *v: self.call(refl, ty, left(*v)))(0))

    def record(self, name, *fields):
        """A structure over a type parameter, of which each field's type is a function."""
        u, typ = self.lparam('u'), self.sort(self.lsucc(0))
        family, make, kind = self.ref(name), self.ref(name + '.mk'), lambda d: typ

        def given(a):
            return [f(a) for f in fields]

        def motive(a):
            return self.arrow(self.call(family, a), lambda d: self.sort(u))

        def minor(a, m):
            return self.every(*given(a), body=lambda *xs: self.call(m, self.call(make, a, *xs)))

        ctor = self.every(kind, body=lambda a: self.arrow(*given(a), self.call(family, a)))
        rec = self.every(kind, body=lambda a: self.every(motive(a), body=lambda m: self.every(
            minor(a, m), self.call(family, a), body=lambda _, t: self.call(m, t))))
        rule = self.fun(kind, body=lambda a: self.fun(motive(a), body=lambda m: self.fun(
            minor(a, m), *given(a), body=lambda f, *xs: self.call(f, *xs))))
        n, mk, r, size = self.name(name), self.name(name + '.mk'), self.name(name + '.rec'), len(fields)
        self._emit({'inductive': {
            'types': [dict(all=[n], ctors=[mk], isRec=False, isReflexive=False, isUnsafe=False, levelParams=[], name=n,
                           numIndices=0, numNested=0, numParams=1, type=self.arrow(kind, kind)(0))],
            'ctors': [dict(cidx=0, induct=n, isUnsafe=False, levelParams=[], name=mk, numFields=size, numParams=1,
                           type=ctor(0))],
            'recs': [dict(all=[n], isUnsafe=False, k=False, levelParams=[self.name('u')], name=r, numIndices=0,
                          numMinors=1, numMotives=1, numParams=1, type=rec(0),
                          rules=[dict(ctor=mk, nfields=size, rhs=rule(0))])]}})


class Counting(Terms):
    """Numbers, and a function that takes n steps to compute n."""

    def __init__(self):
        super().__init__()
        self.add_eq()
        self.add_true()
        self.add_nat_like('Nat')
        one = self.lsucc(0)
        self.nat, self.zero, self.succ = nat, zero, succ = [self.ref(x) for x in ('Nat', 'Nat.zero', 'Nat.succ')]
        self.rec, self.kind = self.ref('Nat.rec', one), lambda d: self.sort(one)
        self.unary, self.binary = self.arrow(nat, nat), self.arrow(nat, nat, nat)
        # loop n a calls itself n times and returns n + a.
        self.loop = self.define('loop', self.binary, self.fun(nat, body=lambda n: self.recur(
            self.unary, self.fun(nat, body=lambda a: a),
            lambda _, again: self.fun(nat, body=lambda a: self.call(again, self.call(succ, a))), n)))
        self.count = self.define('count', self.unary, self.fun(nat, body=lambda n: self.call(self.loop, n, zero)), 2)
        self.second = self.define('second', self.binary, self.fun(nat, nat, body=lambda _, x: x))
        self.same = self.define('same', self.unary, self.fun(nat, body=lambda x: x), 9)

    def recur(self, ty, zero, step, n):
        return self.call(self.rec, self.fun(self.nat, body=lambda _: ty), zero, self.fun(self.nat, ty, body=step), n)

    def to(self, n):
        return self.call(self.count, self.lit(n))

    def operations(self):
        """An operation on numbers, and the same pointwise on functions."""
        self.record('Op', lambda a: self.arrow(a, a, a))
        family, make = self.ref('Op'), self.ref('Op.mk')
        op = self.define('Op.op', self.every(self.kind, body=lambda a: self.arrow(self.call(family, a), a, a, a)),
                         self.fun(self.kind, body=lambda a: self.fun(
                             self.call(family, a), body=lambda i: self.field('Op', 0, i))), None)
        numbers = self.define('numbers', self.call(family, self.nat), self.call(make, self.nat, self.loop), 2)
        pointwise = self.define('pointwise', self.arrow(self.call(family, self.nat), self.call(family, self.unary)),
                                self.fun(self.call(family, self.nat), body=lambda i: self.call(
                                    make, self.unary, self.fun(self.unary, self.unary, self.nat, body=lambda f, g, x:
                                                               self.call(op, self.nat, i, self.call(f, x), self.call(g, x))))))
        return op, numbers, pointwise

    def packs(self):
        """A record with two numbers and a function, and one that is ready only after n steps."""
        self.record('Pack', lambda a: a, lambda a: a, lambda a: self.arrow(a, a))
        family = self.call(self.ref('Pack'), self.nat)
        pack = self.define('pack', self.arrow(self.nat, family), self.fun(self.nat, body=lambda n: self.call(
            self.ref('Pack.mk'), self.nat, n, self.lit(7), self.fun(self.nat, body=lambda a: a))))
        wait = self.define('wait', self.arrow(self.nat, family), self.fun(self.nat, body=lambda n: self.recur(
            family, self.call(pack, self.lit(0)), lambda _, rest: rest, n)), 2)
        return family, pack, wait


def names(b, n, good):
    """Three names for one number, each one unfolding from the next."""
    x = b.define('x', b.nat, b.to(n), 3)
    z = b.define('z', b.nat, b.define('y', b.nat, x, 4), 5)
    other = b.define('other', b.nat, b.to(n + 1), 3)
    b.claim((), b.nat, lambda: z, lambda: x if good else other)


def name_and_call(b, n, good):
    y = b.define('y', b.nat, b.define('x', b.nat, b.to(n), 3), 4)
    b.claim((), b.nat, lambda: y, lambda: b.to(n if good else n + 1))


def ignored_input(b, n, good):
    """f 5 and f 6 are the same number, and nobody asks which."""
    f = b.define('f', b.unary, b.fun(b.nat, body=lambda x: b.call(
        b.count, b.call(b.second, *([x, b.lit(n)] if good else [b.lit(n), x])))), 3)
    b.claim((), b.nat, lambda: b.call(f, b.lit(5)), lambda: b.call(f, b.lit(6)))


def costly_argument(b, n, good):
    """The last argument tells two calls apart, and the function may ignore both."""
    f = b.define('f', b.binary, b.fun(b.nat, b.nat, body=lambda _, x: b.call(
        b.second, *([x, b.lit(4)] if good else [b.lit(4), x]))), 3)
    b.claim((), b.nat, lambda: b.call(f, b.to(n), b.lit(1)), lambda: b.call(f, b.to(n + 1), b.lit(2)))


def function_argument(b, n, good):
    """A recursion of which an argument differs only inside a function."""
    every = b.define('every', b.arrow(b.binary, b.nat, b.unary, b.nat), b.fun(
        b.binary, b.nat, b.unary, body=lambda op, n, p: b.recur(
            b.nat, b.zero, lambda k, rest: b.call(op, b.call(p, k), rest), n)))
    b.claim((b.binary, b.unary), b.nat,
            lambda op, p: b.call(every, op, b.lit(n), b.fun(b.nat, body=lambda k: b.call(p, k))),
            lambda op, p: b.call(every, op, b.lit(n), b.fun(b.nat, body=lambda k: b.call(p, b.call(b.same, k)) if good else k)))


def unused_recursion(b, n, good):
    """Both sides take the successor branch, which ignores the recursive call."""
    pred = b.define('pred', b.binary, b.fun(b.nat, b.nat, body=lambda z, n: b.recur(b.nat, z, lambda k, _: k, n)))
    size = b.lit(n if good else 0)
    b.claim((), b.nat, lambda: b.call(pred, b.lit(0), size), lambda: b.call(pred, b.lit(1), size))


def abbreviation(b, n, good):
    """One projection function, at a type of functions and at their values."""
    op, numbers, pointwise = b.operations()
    far = b.define('far', b.unary, b.fun(b.nat, body=lambda x: b.call(b.loop, b.lit(n), x)), 2)
    b.claim((b.nat,), b.nat, lambda x: b.call(op, b.unary, b.call(pointwise, numbers), far, b.same, x),
            lambda x: b.call(op, b.nat, numbers, b.call(far, x), b.call(b.same if good else far, x)))


def selected_function(b, n, good):
    """The two records differ in a field that nobody selects."""
    _, pack, _ = b.packs()
    b.claim((), b.nat, lambda: b.call(b.field('Pack', 2, b.call(pack, b.to(n))), b.lit(3)),
            lambda: b.call(b.field('Pack', 2, b.call(pack, b.to(n + 1))), b.lit(3 if good else 4)))


def named_record(b, n, good):
    """Unfolding one name makes the two receivers equal."""
    family, _, wait = b.packs()
    ready = b.call(wait, b.lit(min(n, 200)))
    big = b.define('big', family, ready, 3)
    b.claim((b.nat,), b.nat, lambda x: b.call(b.field('Pack', 2, big), x),
            lambda x: b.call(b.field('Pack', 2, ready), x if good else b.lit(1)))


def nested_record(b, n, good):
    """The receivers are fields of records themselves."""
    family, pack, _ = b.packs()
    b.record('Box', lambda a: a)
    outer = b.call(b.ref('Box'), family)
    box = b.define('box', b.arrow(b.nat, outer), b.fun(b.nat, body=lambda n: b.recur(
        outer, b.call(b.ref('Box.mk'), family, b.call(pack, b.lit(4))), lambda _, rest: rest, n)), 2)
    more = b.define('more', b.arrow(b.nat, outer), b.fun(b.nat, body=lambda n: b.call(box, n)), 3)
    b.claim((), b.nat, lambda: b.field('Pack', 0, b.field('Box', 0, b.call(more, b.lit(n)))),
            lambda: b.field('Pack', 0, b.field('Box', 0, b.call(box, b.lit(n)))) if good else b.lit(5))


def two_proofs(b, n, good):
    """Two proofs of one proposition agree whatever they mention. Two numbers do not."""
    ty, fact = (b.ref('True') if good else b.nat), b.ref('fact')
    if good:
        b.add_thm('fact', b.arrow(b.nat, ty)(0), b.fun(b.nat, body=lambda _: b.ref('True.intro'))(0))
    else:
        b.define('fact', b.unary, b.fun(b.nat, body=lambda x: x))
    b.claim((b.arrow(ty, b.nat),), b.nat, lambda f: b.call(f, b.call(fact, b.to(n))),
            lambda f: b.call(f, b.call(fact, b.to(n + 1))))


def sums(b, n, good):
    add = b.define('Nat.add', b.binary, b.fun(b.nat, b.nat, body=lambda x, y: b.recur(
        b.nat, x, lambda _, z: b.call(b.succ, z), y)))
    b.claim((b.nat,), b.nat, lambda x: b.call(add, x, b.call(b.same, b.to(n))),
            lambda x: b.call(add, b.call(b.same, x), b.to(n if good else n + 1)))


def nesting(b, n, good):
    """Terms nested as deeply as a number says."""
    depth = b.lit(min(n, 10000))
    wrap = b.define('wrap', b.arrow(b.binary, b.nat, b.nat, b.nat), b.fun(
        b.binary, b.nat, b.nat, body=lambda op, x, n: b.recur(b.nat, x, lambda _, rest: b.call(op, rest, b.lit(0)), n)))
    b.claim((b.binary, b.nat), b.nat, lambda op, x: b.call(wrap, op, x, depth),
            lambda op, x: b.call(wrap, op, b.call(b.same, x) if good else b.lit(0), depth))


COMPARISONS = (names, name_and_call, ignored_input, costly_argument, function_argument, unused_recursion, abbreviation,
               selected_function, named_record, nested_record, two_proofs, sums, nesting)


def comparison_cases(large):
    """Equations with a short proof beside a computation that takes n steps.

    With a large n a checker has to find the short proof. At a small size
    either way ends, and then the twin of each equation must be refuted."""
    for body in COMPARISONS:
        for good in (True, False):
            b = Counting()
            body(b, large if good else 3, good)
            yield body.__name__.replace('_', ' '), b.encode(), good


def advice(data):
    """Rewrite the reducibility hints, which advise on the order of unfolding."""
    rows = [json.loads(row) for row in data.splitlines()]
    hints = [row['def'] for row in rows if 'def' in row]
    for label, hint in (('abbreviations', lambda i: 'abbrev'), ('opaque', lambda i: 'opaque'),
                        ('one height', lambda i: {'regular': 1}), ('reversed', lambda i: {'regular': len(hints) - i}),
                        ('greatest heights', lambda i: {'regular': 2**32 - 1 - i}),
                        ('heights beyond 32 bits', lambda i: {'regular': 2**32 + i}),
                        ('heights of a hundred digits', lambda i: {'regular': 10**99 + i})):
        for i, d in enumerate(hints):
            d['hints'] = hint(i)
        yield label, encode(rows)


def misread_heights(data):
    """The height of a definition is a natural number of any size, and nothing else."""
    rows = [json.loads(row) for row in data.splitlines()]
    first = next(row['def'] for row in rows if 'def' in row)
    for height in (-1, -2**64, 1.5, '7', None, True, [7]):
        first['hints'] = {'regular': height}
        yield f'height {height!r}', encode(rows)
    first['hints'] = {}
    yield 'no height', encode(rows)


def spellings(data):
    """The same records with other spaces, another order of fields and escaped names."""
    rows = [json.loads(row) for row in data.splitlines()]
    yield 'spaces', b''.join(json.dumps(row).encode() + b'\n' for row in rows)
    yield 'tabs', b''.join(json.dumps(row, separators=('\t,\t', '\t:\t')).encode() + b'\t\n' for row in rows)
    yield 'returns', b''.join(json.dumps(row, separators=(',\r', '\r:\r')).encode() + b'\r\n' for row in rows)
    yield 'negative zero', b''.join(re.sub(rb':0([,}])', rb':-0\1', json.dumps(row, separators=(',', ':')).encode()) + b'\n' for row in rows)

    def turn(x):
        return {k: turn(v) for k, v in reversed(x.items())} if isinstance(x, dict) else (
            [turn(v) for v in x] if isinstance(x, list) else x)

    yield 'order', encode(map(turn, rows))
    for key in (b'"fn"', b'"ie"', b'"body"'):
        yield 'escaped ' + key.decode(), data.replace(key, b'"\\u%04x' % key[1] + key[2:])


def many_proofs(theorems, steps):
    """Theorems with long proofs that no later record mentions."""
    b = Counting()
    truth = b.ref('True')
    b.add_thm('step', b.arrow(b.nat, truth, truth)(0), b.fun(b.nat, truth, body=lambda _, h: h)(0))
    step = b.const('step')
    for i in range(theorems):
        proof = b.const('True.intro')
        for j in range(steps):
            proof = b.apps(step, b.nat_val(steps * i + j), proof)
        b.add_thm(f't{i}', b.const('True'), proof)
    return b.encode()


def constant_cases():
    """An axiom and an opaque constant have no value, a theorem is a proposition, and level parameters are declared."""
    number, equal = blocks.number, blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT)
    refl = blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, number(3))
    for kind in ('define', 'opaque', 'axiom'):
        d = blocks.Library().need('Nat', 'Eq')
        getattr(d, kind)('three', blocks.NAT, *([number(3)] if kind != 'axiom' else []))
        d.theorem('value', blocks.call(equal, blocks.const('three'), number(3)), refl)
        yield f'the value of a constant ({kind})', d.encode(), kind == 'define'
    for good in (True, False):
        d = blocks.Library().need('Nat')
        (d.define if good else d.theorem)('three', blocks.NAT, number(3))
        yield 'a theorem outside Prop' if not good else 'a definition of data', d.encode(), good
    for label, levels, good in ('a', ['u'], True), ('an undeclared', [], False), ('a repeated', ['u', 'u'], False):
        d = blocks.Library()
        d.define('Every', blocks.sort(blocks.up(blocks.U)), blocks.sort(blocks.U), levels)
        yield f'a definition at {label} level', d.encode(), good
        d = blocks.Library()
        d.family('T', blocks.sort(blocks.up(blocks.U)), [('mk', [])], levels=levels)
        yield f'a type at {label} level', d.encode(), good


def name_cases():
    """A constant or a level parameter is known by its whole name, and not by one that looks like it.

    The verdict is None for names that Lean has and a kernel need not represent."""
    def document(first, second, levels):
        rows, at = [json.loads(workloads.META)], []
        for name in first, second, ('user',):
            last = 0
            for part in name:
                kind, key = ('str', 'str') if isinstance(part, str) else ('num', 'i')
                rows.append({'in': len(rows), kind: {'pre': last, key: part}})
                last = len(rows) - 1
            at.append(last)

        def define(name, ty, value, params=()):
            rows.append({'def': dict(name=name, levelParams=list(params), type=ty, value=value, all=[name],
                                     safety='safe', hints={'regular': 1})})

        if levels:
            rows.extend([{'il': 1, 'param': at[1]}, {'il': 2, 'succ': 1}, {'ie': 0, 'sort': 1}, {'ie': 1, 'sort': 2}])
            define(at[2], 1, 0, [at[0]])
        else:
            rows.extend([{'il': 1, 'succ': 0}, {'ie': 0, 'sort': 0}, {'ie': 1, 'sort': 1}])
            define(at[0], 1, 0)
            rows.append({'ie': 2, 'const': {'name': at[1], 'us': []}})
            define(at[2], 1, 2)
        return encode(rows)

    alike = [(('a', 'b'), ('a.b',)), (('a', 1), ('a', '1')), (('a',), ('\N{LEFT-POINTING DOUBLE ANGLE QUOTATION MARK}a'
             '\N{RIGHT-POINTING DOUBLE ANGLE QUOTATION MARK}',)), (('a',), ('a', '')), ((1,), (2,)), (('a',), ('A',)),
             (('\u00e9',), ('e\u0301',)), (('a',), ('a\0b',)), ((0,), ()), ((1,), (2**64 + 1,)), ((-2**63 % 2**64,), (2**63 - 1,))]
    plain = {name for pair in alike for name in pair} - {(), ('a\0b',), (2**64 + 1,), (2**63,)}
    for levels in False, True:
        what = 'level' if levels else 'constant'
        for one, other in alike:
            for name, use in (one, other), (other, one):
                yield f'{what} {use} for {name}', document(name, use, levels), False
        for name in sorted({name for pair in alike for name in pair}, key=str):
            yield f'{what} {name}', document(name, name, levels), True if name in plain else None


def changed_shift():
    """This Nat.shiftLeft multiplies by three at each step. Its definition decides its values, and not its name.

    The value 3 comes from a law about every number. With the value 2 as well, everything would follow."""
    nat, call, const, fun, arrow = blocks.NAT, blocks.call, blocks.const, blocks.fun, blocks.arrow
    binary, unary, lit = arrow(nat, nat, nat), arrow(nat, nat), blocks.numeral

    def recursion(ty, zero, step, n):
        return call(const('Nat.rec', blocks.ONE), fun(nat, body=lambda _: ty), zero, fun(nat, ty, body=step), n)

    def shift(x):
        return call(const('Nat.shiftLeft'), x, lit(1))

    def triple(x):
        return call(const('Nat.mul'), lit(3), x)

    def equal(x, y):
        return call(const('Eq', blocks.ONE), nat, x, y)

    def same(x):
        return call(const('Eq.refl', blocks.ONE), nat, x)

    def even(n):
        return recursion(blocks.PROP, blocks.TRUE, lambda _, p: arrow(p, blocks.FALSE), n)

    def carry(claim, proof, n):
        """What holds of the shift holds of its value n."""
        return call(const('Eq.rec', blocks.ZERO, blocks.ONE), nat, once, fun(
            nat, lambda y: equal(once, y), body=lambda y, _: claim(y)), proof, lit(n), const(f'value{n}'))

    once = shift(lit(1))
    for values in (3,), (2,), (3, 2):
        d = blocks.Library().need('Nat', 'Eq', 'True', 'False')
        d.define('Nat.add', binary, fun(nat, nat, body=lambda x, y: recursion(
            nat, x, lambda _, z: call(const('Nat.succ'), z), y)))
        d.define('Nat.mul', binary, fun(nat, nat, body=lambda x, y: recursion(
            nat, const('Nat.zero'), lambda _, z: call(const('Nat.add'), z, x), y)))
        d.define('Nat.shiftLeft', binary, fun(nat, nat, body=lambda x, y: call(recursion(
            unary, fun(nat, body=lambda x: x), lambda _, again: fun(nat, body=lambda x: call(again, triple(x))), y), x)))
        d.theorem('law', blocks.every(nat, body=lambda x: equal(shift(x), triple(x))), fun(nat, body=lambda x: same(shift(x))))
        for n in values:
            d.theorem(f'value{n}', equal(once, lit(n)), call(const('law'), lit(1)) if n == 3 else same(lit(n)))
        if len(values) > 1:
            two = fun(arrow(blocks.TRUE, blocks.FALSE), body=lambda f: call(f, const('True.intro')))
            back = carry(lambda y: arrow(even(y), even(once)), fun(even(once), body=lambda h: h), 2)
            d.theorem('contradiction', blocks.FALSE, call(carry(even, call(back, two), 3), two))
        yield f'a shift by a factor of three has the values {values}', d.encode(), values == (3,)


def large_types(n):
    """The type of an argument has n parts that a substitution makes. Only a number beside them can differ."""
    for place in 'argument', 'domain':
        for good in True, False:
            b = Counting()
            nat, kind = b.nat, b.kind
            link = b.define('link', b.arrow(kind, kind, kind), b.fun(kind, kind, body=lambda a, c: b.arrow(a, c)))

            def parts(a):
                def build(depth):
                    step, whole = b.call(link, a)(depth), nat(depth)
                    for _ in range(n):
                        whole = b.app(step, whole)
                    return whole
                return build

            def given(p, a, x):
                return b.call(p, a, x, parts(a)) if place == 'argument' else b.arrow(parts(a), b.call(p, a, x))

            family = b.arrow(kind, nat, *([kind] if place == 'argument' else []), kind)
            takes = b.define('takes', b.arrow(family, kind, kind), b.fun(family, kind, body=lambda p, a: b.every(
                nat, body=lambda x: b.arrow(given(p, a, x), nat))))

            def use(bind, body):
                return bind(family, body=lambda p: bind(b.call(takes, p, nat), given(p, nat, b.zero), body=body))

            b.define('use', use(b.every, lambda *_: nat), use(b.fun, lambda f, x: b.call(
                f, b.zero if good else b.call(b.succ, b.zero), x)), 2)
            yield f'{n} parts in the {place} of a type whose number ' + ('agrees' if good else 'differs'), b.encode(), good


def forged_axioms():
    """The three standard axioms by name, each claiming everything."""
    for name in ('propext', 'Classical.choice', 'Quot.sound', 'other'):
        d = blocks.Library()
        d.axiom(name, blocks.every(blocks.PROP, body=lambda p: p))
        yield 'axiom ' + name, d.encode()


def proofs(project, work, tools):
    """Recursion on proofs, assumed or hidden by a theorem, and statements that are wrong.

    The verdict is None for a statement that holds and may be too much to ask."""
    compile_module('Proofs', project, work, tools)
    good = ('sameRecursion', 'assumedPair', 'assumedWitness', 'assumedEquation', 'assumedAccess', 'shownAccess',
            'movedValue', 'hiddenRecord', 'hiddenProof', 'countKnown', 'countSame', 'classValue', 'sameClass')
    wrong = ('countOther', 'countHidden', 'otherFunction', 'witness', 'data', 'swapped', 'unrelated', 'classOther', 'assumedClass')
    hard = 'countBehind', 'countBeside'
    for names in (*((name,) for name in (*good, *hard, *('Wrong.' + w for w in wrong))), ('countBeside', 'Wrong.countOther')):
        yield ', '.join(names), subprocess.check_output([tools / 'leanexport', 'Proofs', '--', *('Proofs.' + n for n in names)],
                                                        cwd=project, env=dict(os.environ, LEAN_PATH=str(work))), (
            None if names[-1] in hard else names[-1] in good)


def numerals(project, work, tools):
    roots = ('Operation.' + name for name in literals.OPERATIONS)
    yield from literals.numeral_cases(evaluation_export(project, work, tools, *roots))


def compile_module(name, project, work, tools):
    source = Path(__file__).with_name(name + '.lean').resolve()
    subprocess.run([tools / 'lean', '-R', source.parent, '-o', work / (name + '.olean'), source],
                   cwd=project, check=True)


def standard_basis(project, tools):
    """The standard policy checks the named Prelude families as well as the axiom types."""
    data = subprocess.check_output([tools / 'leanexport', 'Init.Core', '--',
                                    'propext', 'Classical.choice', 'Quot.sound'], cwd=project)
    yield 'standard basis', data, True
    rows = [json.loads(row) for row in data.splitlines()]
    names = {r['str']['str']: r['in'] for r in rows if 'str' in r and r['str']['pre'] == 0}
    for family in ('Iff', 'Nonempty'):
        intro, = [r['str'] for r in rows if r.get('str') == {'pre': names[family], 'str': 'intro'}]
        intro['str'] = 'another'
        yield family + ' with another constructor', encode(rows), False
        intro['str'] = 'intro'
    # An axiom known by its name, with the statement of some other constant.
    label = {0: ''}
    for r in rows:
        if 'str' in r:
            label[r['in']] = f"{label.get(r['str']['pre'], '?')}.{r['str']['str']}"
    records = {label.get(d['name']): d for r in rows for d in (r.get('axiom'), *r.get('inductive', {}).get('ctors', [])) if d}
    for name, other in (('.propext', '.Iff.intro'), ('.Classical.choice', '.Nonempty.intro'), ('.Quot.sound', '.Eq.refl')):
        axiom = records[name]
        saved = dict(axiom)
        axiom.update({key: records[other][key] for key in ('type', 'levelParams')})
        yield f'{name[1:]} with the statement of {other[1:]}', encode(rows), False
        axiom.update(saved)


def evaluation_export(project, work, tools, *roots):
    return subprocess.check_output(
        [tools / 'leanexport', 'Evaluation', '--', *('Evaluation.' + root for root in roots)],
        cwd=project, env=dict(os.environ, LEAN_PATH=str(work)))


ARITHMETIC_ROOTS = ('gcdLeft', 'gcdRight', 'gcdZero', 'gcdOtherZero', 'gcdLarge', 'logarithm',
                    'remainder', 'remainderZero')


def change_boolean_result(rows):
    """Replace Bool.true at the right endpoint, leaving every earlier use intact."""
    names = {r['in']: r['str'] for r in rows if 'str' in r}
    exprs = {r['ie']: r for r in rows if 'ie' in r}
    target = exprs[rows[-1]['thm']['type']]
    while 'forallE' in target:
        target = exprs[target['forallE']['body']]
    rhs = target['app']
    yes = names[exprs[rhs['arg']]['const']['name']]
    if yes['str'] != 'true' or names[yes['pre']] != {'pre': 0, 'str': 'Bool'}:
        raise AssertionError('expected Bool.true')
    no, = [i for i, n in names.items() if n == {'pre': yes['pre'], 'str': 'false'}]
    rhs['arg'] = next(i for i, t in exprs.items() if t.get('const', {}).get('name') == no)


def recursive_arithmetic(project, work, tools):
    yield 'recursive arithmetic', evaluation_export(project, work, tools, *ARITHMETIC_ROOTS), True
    for key, op, arity in [('gcdLeft', 'gcd', 2), ('logarithm', 'log2', 1),
                           ('remainder', 'modCore', 2)]:
        rows = [json.loads(row) for row in evaluation_export(project, work, tools, key).splitlines()]
        names = {r['in']: r['str'] for r in rows if 'str' in r}
        nat, = [i for i, n in names.items() if n == {'pre': 0, 'str': 'Nat'}]
        name, = [i for i, n in names.items() if n == {'pre': nat, 'str': op}]
        decl, = [r['def'] for r in rows if r.get('def', {}).get('name') == name]
        exprs = {r['ie']: r for r in rows if 'ie' in r}
        zero = next(i for i, r in exprs.items() if r.get('natVal') == '0')
        target = exprs[rows[-1]['thm']['type']]['app']
        expected = target['arg']
        target['arg'] = zero
        yield op + ' wrong answer', encode(rows), False
        # A definition with the same name, type and dependencies but a
        # different body must compute by its own equations.
        body = exprs[decl['value']]['lam']
        for _ in range(arity - 1):
            body = exprs[body['body']]['lam']
        body['body'] = zero
        yield op + ' defined as zero', encode(rows), True
        target['arg'] = expected
        yield op + ' by name alone', encode(rows), False
    for key in ('powerZero', 'productZero', 'divisionZero'):
        rows = [json.loads(row) for row in evaluation_export(project, work, tools, key).splitlines()]
        yield key, encode(rows), True
        exponent, = [r for r in rows if r.get('natVal') == '127']
        exponent['natVal'] = '1099511627776'
        yield key + ' discarded argument', encode(rows), True
        change_boolean_result(rows)
        yield key + ' wrong result', encode(rows), False


def diagonal_cases(project, work, tools):
    """A proof of equality does not by itself compute the recursor's diagonal."""
    for key in ('listDiagonal', 'openDiagonal', 'proofDiagonal', 'scalarLists'):
        data = evaluation_export(project, work, tools, key)
        yield key, data, True
        rows = [json.loads(row) for row in data.splitlines()]
        exprs = {r['ie']: r for r in rows if 'ie' in r}
        names = {r['in']: r['str'] for r in rows if 'str' in r}
        if key == 'listDiagonal':
            # Keep the heads equal and change only a field in the tail.
            value, = [r for r in rows if r.get('natVal') == '65539']
            value['natVal'] = '65538'
        elif key == 'openDiagonal':
            # The two lists now contain different locals. Neither has a
            # value in the evaluation environment.
            name, = [i for i, n in names.items() if n['str'] == 'chooseLeft']
            choose, = [r['def'] for r in rows if r.get('def', {}).get('name') == name]
            body = exprs[exprs[choose['value']]['lam']['body']]['lam']
            if exprs[body['body']]['bvar'] != 1:
                raise AssertionError('unexpected projection')
            body['body'] = next(i for i, t in exprs.items() if t.get('bvar') == 0)
        elif key == 'proofDiagonal':
            change_boolean_result(rows)
        else:
            literal, = [r for r in rows if r.get('strVal') == '😀']
            literal['strVal'] = '😁'
        yield key + ' changed', encode(rows), False


def evaluation_history(binary, env, project, work, tools):
    """Two sibling histories give one name different values, in both orders."""
    data = evaluation_export(project, work, tools, 'readSeed')
    rows = [json.loads(row) for row in data.splitlines()]
    seed, = [r for r in rows if r.get('natVal') == '11']
    answer, = [r for r in rows if r.get('natVal') == '107']
    for i, (start, result) in enumerate(((11, 107), (12, 107), (12, 108), (11, 108))):
        seed['natVal'], answer['natVal'] = str(start), str(result)
        (work / f'seed{i}.ndjson').write_bytes(encode(rows))
    for order in ((0, 1, 2, 3), (2, 3, 0, 1)):
        checks = ' '.join(f'($x{i} (lean:check-file {json.dumps(str(work / f"seed{i}.ndjson"))} $env))'
                          for i in order)
        outputs = ' '.join(f'$x{i}' for i in order)
        source = f'''!(import! &self lib_lean)
!(let $env (lean:theory standard)
    (let* ({checks}) (Results {outputs} (lean:stats $env))))'''
        p = subprocess.run([binary, '--lang', 'petta', '--quiet', '-e', source], cwd=ROOT, env=env,
                           capture_output=True, text=True)
        rest = p.stdout
        for tag in ('Checked (Root', 'Refused', 'Checked (Root', 'Refused'):
            _, found, rest = rest.partition(f'({tag} "Evaluation.readSeed"')
            if not found:
                raise AssertionError((order, p.returncode, p.stdout, p.stderr))
        if p.returncode or p.stderr or '(LeanStats (Declarations 0)' not in rest:
            raise AssertionError((order, p.returncode, p.stdout, p.stderr))


def evaluation_cases(project, work, tools):
    for key in ('returnsFunction', 'storedOperation', 'emptyBytes', 'commonOffset',
                'headOnly', 'headStep', 'outerConstructor', 'signedMinimum',
                'skip', 'unusedFunction', 'computed', 'skipOpaque',
                'separateScopes', 'twoLocalSeeds', 'recursionOnProof', 'unusedNumbers',
                'repeatedCalls', 'commonPart', 'overlappingCalls'):
        # Include the literal's interpretation even though it is implicit
        # in the exported string atom.
        extra = ['String.ofList'] if key == 'emptyBytes' else []
        data = subprocess.check_output([tools / 'leanexport', 'Evaluation', '--', *extra,
                                        'Evaluation.' + key], cwd=project,
                                       env=dict(os.environ, LEAN_PATH=str(work)))
        yield key, data, True
        rows = [json.loads(line) for line in data.splitlines()]
        if key in ('skip', 'skipOpaque'):
            # Increasing the length of the discarded computation must
            # not affect the proof. Switch only the selector in the
            # theorem to make that same comparison necessary.
            if key == 'skip':
                length, = [r for r in rows if r.get('natVal') == '128']
                length['natVal'] = '10000000000'
                yield 'skip long branch', encode(rows), True
                length['natVal'] = '128'
            exprs = {r['ie']: r for r in rows if 'ie' in r}
            side, = [r['in'] for r in rows if r.get('str', {}).get('str') == 'Side']
            ctors = {r['in']: r['str']['str'] for r in rows if r.get('str', {}).get('pre') == side}
            arms = {ctors[d['const']['name']]: i for i, d in exprs.items()
                    if d.get('const', {}).get('name') in ctors}
            choose, = [r['in'] for r in rows if r.get('str', {}).get('str') == 'choose']
            branch, = [t['app'] for t in exprs.values() if 'app' in t and
                       exprs[t['app']['fn']].get('const', {}).get('name') == choose]
            if branch['arg'] != arms['left']:
                raise AssertionError('unexpected selector')
            branch['arg'] = arms['right']
        elif key in ('headOnly', 'headStep'):
            # One addition equation exposes the constructor. A separate
            # question checks its exact predecessor.
            literals = {r['natVal']: r for r in rows if 'natVal' in r}
            literals['17']['natVal'] = '10000000001'
            if key == 'headStep':
                literals['16']['natVal'] = '10000000000'
            yield key + ' large offset', encode(rows), True
            if key == 'headStep':
                literals['16']['natVal'] = '9999999999'
            else:
                change_boolean_result(rows)
        elif key == 'signedMinimum':
            # The sign-bit test needs the number inside a suspended successor.
            exprs = {r['ie']: r for r in rows if 'ie' in r}
            target = exprs[rows[-1]['thm']['type']]['app']
            negated = exprs[target['arg']]['app']
            head = exprs[exprs[negated['fn']]['app']['fn']]['app']['fn']
            label = exprs[head]['const']['name']
            if not any(r.get('in') == label and r.get('str', {}).get('str') == 'neg' for r in rows):
                raise AssertionError('expected a negation')
            target['arg'] = negated['arg']
        elif key == 'outerConstructor':
            exponent, = [r for r in rows if r.get('natVal') == '127']
            exponent['natVal'] = '1099511627776'
            yield 'outerConstructor large power', encode(rows), True
            change_boolean_result(rows)
        elif key == 'unusedFunction':
            # The functions differ. The selecting program never calls
            # either until the Boolean computation changes to true.
            exponent, = [r for r in rows if r.get('natVal') == '127']
            exponent['natVal'] = '1099511627776'
            yield 'unusedFunction large power', encode(rows), True
            exponent['natVal'] = '127'
            choice, = [r for r in rows if r.get('natVal') == '114']
            choice['natVal'] = '113'
        elif key == 'unusedNumbers':
            for r in rows:
                if r.get('natVal') in ('121', '122', '123', '124'):
                    r['natVal'] = str(2**40 + int(r['natVal']))
            yield 'unusedNumbers large powers', encode(rows), True
            literal, = [r for r in rows if r.get('natVal') == '3']
            literal['natVal'] = '5'
        elif key == 'computed':
            # A common case split can agree by congruence before either
            # selector runs. Make the two left arms differ for the control.
            length, = [r for r in rows if r.get('natVal') == '127']
            length['natVal'] = '10000000000'
            yield 'computed long selector', encode(rows), True
            length['natVal'] = '127'
            exprs = {r['ie']: r for r in rows if 'ie' in r}
            rhs = exprs[exprs[rows[-1]['thm']['type']]['app']['arg']]['app']
            exprs[rhs['fn']]['app']['arg'] = rhs['arg']
        elif key == 'separateScopes':
            literal, = [r for r in rows if r.get('natVal') == '43']
            literal['natVal'] = '11'
        elif key == 'twoLocalSeeds':
            literal, = [r for r in rows if r.get('natVal') == '108']
            literal['natVal'] = '107'
        elif key in ('returnsFunction', 'commonOffset'):
            exprs = {r['ie']: r for r in rows if 'ie' in r}
            target = exprs[rows[-1]['thm']['type']]
            for _ in range(2):
                target = exprs[target['forallE']['body']]
            if key == 'commonOffset':
                # Replace only the base of the second addition.
                right = exprs[target['app']['arg']]
                target = exprs[right['app']['fn']]
            if exprs[target['app']['arg']]['bvar'] != 1:
                raise AssertionError('unexpected variable')
            target['app']['arg'] = next(i for i, t in exprs.items() if t.get('bvar') == 0)
        elif key == 'storedOperation':
            literal, = [r for r in rows if r.get('natVal') == '65543']
            literal['natVal'] = '65544'
        elif key == 'recursionOnProof':
            literal, = [r for r in rows if r.get('natVal') == '14']
            literal['natVal'] = '15'
        elif key in ('repeatedCalls', 'commonPart'):
            change_boolean_result(rows)
        elif key == 'overlappingCalls':
            literal, = [r for r in rows if r.get('natVal') == '155117520']
            literal['natVal'] = '155117521'
        else:
            literal, = [r for r in rows if r.get('strVal') == '']
            literal['strVal'] = 'a'
        yield key + ' wrong result', encode(rows), False


def indexed_containers(project, work, tools):
    compile_module('IndexedContainer', project, work, tools)
    for key, indices in [('step', 2), ('peel', 1), ('populated', 0)]:
        data = subprocess.check_output(
            [tools / 'leanexport', 'IndexedContainer', '--', 'IndexedContainer.' + key],
            cwd=project, env=dict(os.environ, LEAN_PATH=str(work)))
        rows = [json.loads(row) for row in data.splitlines()]
        block = nested.nested(rows)
        family, = block['types']
        if key == 'populated':
            if family['numNested'] != 4 or len(block['recs']) != 5:
                raise AssertionError('missing polymorphic nested family')
            yield key, data, True
            yield key + ' permuted records', encode(nested.permuted(rows)), True
            # A different major premise must fail even though all five
            # recursors have the same number of motives and minor premises.
            left, right = block['recs'][:2]
            if left['type'] == right['type']:
                raise AssertionError('missing distinct recursor types')
            left['type'], right['type'] = right['type'], left['type']
            yield key + ' exchanged recursor types', encode(rows), False
            continue
        if (len(block['recs']) != 2 or family['numParams'] != 1 or
                any(r['numIndices'] != indices for r in block['recs'])):
            raise AssertionError('missing indexed nested family')
        yield key, data, True
        yield key + ' permuted records', encode(nested.permuted(rows)), True
        # A local in the container parameters cannot be justified by
        # the existence of a separate index telescope.
        family.update(numParams=0, numIndices=indices+1)
        for ctor in block['ctors']:
            ctor['numParams'] = 0
            ctor['numFields'] += 1
        yield key + ' captured local', encode(rows), False
        family.update(numParams=1, numIndices=indices)
        for ctor in block['ctors']:
            ctor['numParams'] = 1
            ctor['numFields'] -= 1
        block['recs'][-1]['numIndices'] -= 1
        yield key + ' missing index', encode(rows), False
        block['recs'][-1]['numIndices'] += 1
        if key == 'peel':
            exprs = {r['ie']: r for r in rows if 'ie' in r}
            target = exprs[rows[-1]['thm']['type']]
            for _ in range(2):
                target = exprs[target['forallE']['body']]
            if exprs[target['app']['arg']]['bvar'] != 1:
                raise AssertionError('missing first field result')
            target['app']['arg'] = next(i for i, t in exprs.items() if t.get('bvar') == 0)
            yield key + ' different result', encode(rows), False


def extra_exports(project, work, tools):
    yield from evaluation_cases(project, work, tools)
    compile_module('UniformOccurrence', project, work, tools)
    for family in ('Tree', 'Branch'):
        yield 'uniform erased ' + family, subprocess.check_output(
            [tools / 'leanexport', 'UniformOccurrence', '--', family], cwd=project,
            env=dict(os.environ, LEAN_PATH=str(work))), True
    compile_module('IndexedEquality', project, work, tools)
    indexed = subprocess.check_output([tools / 'leanexport', 'IndexedEquality'], cwd=project,
                                      env=dict(os.environ, LEAN_PATH=str(work)))
    eq = next(r['inductive']['types'][0] for r in map(json.loads, indexed.splitlines()) if 'inductive' in r)
    if eq['numParams'] != 0 or eq['numIndices'] != 3:
        raise AssertionError('expected an equality family with three indices')
    yield 'indexed equality with quotient', indexed, True
    compile_module('Sequence', project, work, tools)
    roots = ('twoEnvironments', 'emptyEnds', 'differentTail', 'differentHead')
    data = subprocess.check_output([tools / 'leanexport', 'Sequence', '--',
                                    *('Sequence.' + r for r in roots)], cwd=project,
                                   env=dict(os.environ, LEAN_PATH=str(work)))
    rows = [json.loads(line) for line in data.splitlines()]
    yield 'lookup under binders', data, True
    names = {r['str']['str']: r['in'] for r in rows if 'str' in r}
    for bad in ('changed', 'shifted'):
        # A declaration with the right type but the wrong head or tail
        # equation must compute by its own body. Swapping the operation
        # in both the proposition and its proof changes the result.
        refs = [r['const'] for r in rows if r.get('const', {}).get('name') == names[bad]]
        if not refs:
            raise AssertionError('missing lookup control ' + bad)
        for ref in refs:
            ref['name'] = names['fetch']
        yield 'altered ' + bad, encode(rows), False
        for ref in refs:
            ref['name'] = names[bad]
    seven, = [r for r in rows if r.get('natVal') == '7']
    seven['natVal'] = '8'
    yield 'reuse of a field in a different scope', encode(rows), False

    for name, rows in nested.examples(project, work / 'nested', tools):
        yield name, encode(rows), True
        if name == 'Mutual':
            yield 'permuted records', encode(nested.permuted(rows)), True
        if name == 'Rose':
            for label, changed, _ in nested.rose_controls(rows):
                # This endpoint requires supplied metadata to agree with
                # recomputation, including the number of hidden families.
                yield label, encode(changed), False
        if name == 'Uniform':
            for label, changed, _ in nested.scope_controls(rows):
                yield label, encode(changed), False
    for name, rows in telescopes.exports(project, work / 'scopes', tools):
        yield name, encode(rows), True
        for label, data, result in telescopes.cases(name, rows):
            yield name + '/' + label, data, result == 'complete'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--arena', type=Path, help='extracted Arena corpus for arithmetic controls')
    parser.add_argument('--fresh', action='store_true', help='also run leanexport for nested and computed families')
    parser.add_argument('--tools', type=Path, help='directory containing lean and leanexport for --fresh')
    parser.add_argument('--controls', type=Path, help='the compiled test_kernel_evidence.c, to run on small exports')
    args = parser.parse_args()
    base = [args.binary.resolve(strict=True), '--lang', 'lean', '--explain']
    env = dict(os.environ, PATH='')
    env.pop('CETTA_CHECK', None)
    env.pop('CETTA_CHECK_REPORT', None)
    count = 0

    def check(label, data, good, *flags, profile='open', verdict=None):
        """Good is the expected verdict, or None where only a rejection would be wrong."""
        nonlocal count
        cmd = [*base, '--profile', profile, *flags, '-']
        p = subprocess.run(cmd, input=data, capture_output=True, env=env)
        states = ('accepted', 'rejected', 'declined', 'fault', 'resource')
        if not p.stdout or p.stderr or p.returncode not in range(len(states)):
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        row = json.loads(p.stdout)
        if row['verdict'] != states[p.returncode] or (p.returncode == 1 if good is None else (p.returncode == 0) != good) or (
            verdict and row['verdict'] != verdict) or (not verdict and p.returncode > 2):
            raise AssertionError((label, row))
        if good and row.get('input_sha256') != hashlib.sha256(data).hexdigest():
            raise AssertionError((label, 'input digest', row))
        count += 1
        return row

    verdict_only = [x for x in base if x != '--explain'] + ['--profile', 'open']

    def check_verdict(label, data, good):
        """Check liveness and release on a seekable input without explanations."""
        nonlocal count
        with tempfile.TemporaryFile() as f:
            f.write(data)
            f.seek(0)
            p = subprocess.run([*verdict_only, '-'], stdin=f, capture_output=True, env=env)
        if p.returncode not in (0, 1, 2) or (p.returncode == 0) != good:
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        count += 1

    for label, data, good in metadata_indices():
        check(label + ' pipe', data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label + ' file', data, good)
    for changed, data in sound_statements():
        for policy in ('standard', 'open', 'sealed'):
            expected = ('rejected' if changed == 'level' else
                        'declined' if policy == 'sealed' or changed == 'endpoint' else 'accepted')
            check(f'Quot.sound {changed} under {policy}', data, expected == 'accepted',
                  profile=policy, verdict=expected)
    for label, data, good in (*version_cases(derivable=True), *indexed_fields()):
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, document, good in conversion_cases():
        check(label, document.encode(), good, verdict='accepted' if good else 'rejected')
    source = (args.mettapedia / 'metta/mm0/lean/arena/013_thmProof.ndjson').read_bytes()
    lines = source.splitlines(keepends=True)
    first = b''.join(lines[:12])
    control = check('identity and citation', source, True, '--root', 'thmProof', profile='sealed')
    if control['checked'] != 2 or not control['proofs']:
        raise AssertionError(control)
    prefix = check('prefix', first, True)
    for data, expected, completed in ((source, control, len(lines)), (first + b'{"thm":', prefix, 12)):
        p = subprocess.run([*base, '--profile', 'sealed', '--emit-runtime-stats', '-'],
                           input=data, capture_output=True, env=env)
        if p.returncode != (0 if data == source else 1):
            raise AssertionError(('statistics exit', p))
        row = json.loads(p.stdout)
        text = p.stderr.decode().strip()
        if not text.startswith('(LeanStats ') or not text.endswith(')'):
            raise AssertionError(text)
        counts, sep, label = text[11:-1].partition(' max_work_name=')
        stats = {k: int(v) for k, v in (part.split('=') for part in counts.split())}
        if (not sep or json.loads(label) != expected['root'] or stats['declarations'] != expected['checked']
                or stats['max_work_line'] != completed or stats['max_proofs_line'] != completed
                or not 0 < stats['max_block_work'] <= stats['work'] == row['work']
                or not 0 < stats['max_block_proofs'] <= stats['proofs'] == row['proofs']
                or stats['peak_terms'] < stats['terms'] or stats['collections'] != 0):
            raise AssertionError(('statistics', stats, label, expected))
    chosen = check('root before the last declaration', source, True, '--root', 'pImpliesP')
    if any(chosen[field] != prefix[field] for field in ('root','root_type_hash','root_proof_hash','axioms')):
        raise AssertionError((prefix, chosen))
    check('line endings', source.replace(b'\n', b'\r\n'), True)
    check('blank line', first + b'\n', False, verdict='rejected')
    check('blank before header', b'\n' + source, False, verdict='rejected')
    check('missing declaration group', first.replace(b'"all":[1],', b''), False, verdict='rejected')
    check('missing root', first, False, '--root', 'thmProof', verdict='fault')
    check('work', source, False, '--steps', '0', verdict='resource')
    limited = check('explicit budget spans declarations', source, False, '--steps',
                    str(control['work'] - 1), profile='sealed', verdict='resource')
    if limited['checked'] != 1:
        raise AssertionError(limited)
    partial = check('malformed last line', first + b'{"thm":', False, verdict='rejected')
    if partial['checked'] != 1 or 'input_sha256' in partial:
        raise AssertionError(partial)
    check('redefinition', first + lines[11], False)
    check('field duplication', first.replace(b'"value":6', b'"value":6,"value":6'), False)
    check('captured binder', first.replace(b'"body":1,"name":3', b'"body":2,"name":3'), False)
    alpha = check('alpha', source.replace(b'"p"', '"π"'.encode()), True)
    if any(alpha[key] != control[key] for key in ('root_type_hash', 'root_proof_hash')):
        raise AssertionError(alpha)
    for label, external in [('x.y', '«x.y»'), ('0', '«0»'), ('', '«»'), ('a»b', '«a»»b»')]:
        data = first.replace(b'"pImpliesP"', json.dumps(label).encode())
        if check('quoted component', data, True, '--root', external)['root'] != external:
            raise AssertionError(label)
        if label:
            check('different component', data, False, '--root', label if '»' not in label else '«a»b»',
                  verdict='fault')
    check('unlicensed citation', b''.join(lines[:11] + lines[12:]), False, verdict='rejected')
    check('premise after use', b''.join(lines[:11] + lines[12:] + lines[11:12]), False, verdict='rejected')
    check('incorrect theorem type', first.replace(b'"type":4', b'"type":0'), False)
    check('forward reference', source.replace(b'"fn":11', b'"fn":12'), False)
    check('syntax version', source.replace(b'"3.1.0"', b'"0.0.0"'), False, verdict='declined')
    for label, data, verdict, reason in (*diagnosis_cases(), *literal_type_cases()):
        row = check(label, data, verdict == 'accepted', verdict=verdict)
        if reason not in row['reason']:
            raise AssertionError((label, row))
        if label == 'universe':
            if row.get('attempted') != 'large' or row.get('comparison_heads') != [{'sort': 2}, {'sort': 0}]:
                raise AssertionError(('lost the two universes', row))
            check('interrupted diagnosis', data, False, '--steps', str(row['work'] - 1), verdict='resource')
    # The reason for a refusal is sought once in each shared part.
    check('a difference at every leaf', shared_difference(60), False, '--steps', '1000000')
    # A bad reference must be detected even when the pipe is still open.
    with subprocess.Popen([*base, '-'], env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as p:
        try:
            p.stdin.write(first + b'{"ie":7,"app":{"fn":999,"arg":2}}\n')
            if p.wait(timeout=15) != 1 or json.loads(p.stdout.read())['checked'] != 1:
                raise AssertionError('reader did not preserve the checked prefix')
        finally:
            if p.poll() is None:
                p.kill()
    axiom = b''.join(lines[:4]) + b'{"axiom":{"name":1,"type":0,"isUnsafe":false,"levelParams":[]}}\n'
    for policy in ('open', 'standard', 'sealed'):
        check('axiom policy', axiom, policy == 'open', profile=policy, verdict='accepted' if policy == 'open' else 'declined')
    for name, data, status, _, declarations, *_ in quotients._cases():
        good = status == 'accepted'
        row = check(name, quotients._encode(data), good, verdict='accepted' if good else 'rejected')
        if row['checked'] != declarations:
            raise AssertionError((name, row))
    for kind, prefix, whole, ready in equality_cases():
        before = check(kind + ' before quotient', prefix, True)
        after = check(kind + ' with quotient', whole, ready, verdict='accepted' if ready else 'rejected')
        if after['checked'] != before['checked'] + int(ready) or (
                not ready and after['reason'] != 'quotient requires Eq'):
            raise AssertionError((kind, before, after))
    syntax = (quotients.EQ_PREFIX + quotients.QUOT_TYPE_SYNTAX + quotients.QUOT_CTOR_SYNTAX +
              quotients.QUOT_LIFT_SYNTAX + quotients.QUOT_IND_SYNTAX)
    secondary = [quotients.QUOT_CTOR_DECL, quotients.QUOT_LIFT_DECL, quotients.QUOT_IND_DECL]
    for descriptor in secondary:
        row = check('secondary without Quot', quotients._encode(syntax + [descriptor]),
                    False, verdict='rejected')
        if row['checked'] != 1 or row['root'] is not None:
            raise AssertionError(row)
    check('use before Quot', quotients._encode(syntax + secondary + quotients.USE_QUOT_MK),
          False, verdict='rejected')
    package = quotients._encode(syntax + secondary + [quotients.QUOT_TYPE_DECL])
    row = check('redundant records before Quot', package, True, '--root', 'Quot.lift')
    if row['checked'] != 2 or row['root'] != 'Quot.lift':
        raise AssertionError(row)
    check('renamed built-in universe', package.replace(b'"str":"v"', b'"str":"w"'),
          False, verdict='rejected')
    constructors = args.mettapedia / 'metta/lean-kernel/tests/data/adversarial/cases_w2'
    for name in ('w2_06a_c5_nonuniform_in_const_fn', 'w2_06b_c5_nonuniform_lvl_in_const_fn'):
        row = check(name, (constructors / (name + '.ndjson')).read_bytes(), False, verdict='rejected')
        if row['reason'] != 'nonuniform inductive occurrence':
            raise AssertionError((name, row))
    for s, codes, second, good in [
        ('', [], None, True), ('é€😀', [233, 8364, 128512], None, True),
        ('é', [195, 169], None, False), ('a\0b', [97, 0, 98], None, True),
        ('a\0b', [], 'a\0c', False),
    ]:
        check('Unicode scalars', literals.string_case(s, codes, second), good)
    check('changed addition', literals.first_projection(1), True)
    check('incorrect sum by name', literals.first_projection(2), False)
    check('symbolic call', literals.unrelated_literal(), True)
    check('shared arithmetic', literals.twice(131), True)
    if args.arena:
        # A reference to a secondary quotient constant must resolve
        # from the installed prefix, regardless of theorem name order.
        source, = (args.arena / 'good/tutorial').glob('*_quotLiftReduction.ndjson')
        original = source.read_bytes()
        lift = check('quotient reduction', original, True)
        for name, data in quotients.renamed_lifts(original):
            renamed = check('renamed quotient reduction', data, True)
            if renamed['root'] != name or any(renamed[key] != lift[key] for key in
                    ('root_type_hash', 'root_proof_hash', 'axioms', 'checked')):
                raise AssertionError((name, renamed, lift))
        cases = list(scaling_cases(args.arena))
        if len(cases) != 16:
            raise AssertionError('missing scaling examples')
        for label, data, good in cases:
            check(label, data, good)
    for label, data, good in comparison_cases(10**9):
        check(label, data, good)
        check_verdict(label, data, good)
    for label, good, build in blocks.examples():
        document = blocks.Library()
        build(document)
        check(label, document.encode(), good, verdict='accepted' if good else 'rejected')
    for label, data in blocks.contradictions():
        check(label, data, False, verdict='rejected')
    for label, data, good in blocks.changed_records():
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data, good in (*constant_cases(), *name_cases()):
        check(label, data, good)
    for label, data, good in (*changed_shift(), *large_types(60), *large_types(40000)):
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data in forged_axioms():
        for policy in ('standard', 'sealed'):
            check(label, data, False, profile=policy, verdict='declined')
    if args.controls:
        with tempfile.TemporaryDirectory() as work:
            files = [Path(work) / f'{i}.ndjson' for i in range(2 * len(COMPARISONS))]
            for path, (_, data, _) in zip(files, comparison_cases(3)):
                path.write_bytes(data)
            steps = []
            for i, data in enumerate((blocks.signature(), *blocks.pages(blocks.signature()))):
                steps.append(Path(work) / f'page{i}.ndjson')
                steps[-1].write_bytes(data)
            instances = []
            for i, data in enumerate(observation_instances()):
                instances.append(Path(work) / f'instance{i}.ndjson')
                instances[-1].write_bytes(data)
            exchanges = []
            for i, (observed, documents) in enumerate(exchange_cases()):
                exchanges.append('--observed' if observed else '--exchange')
                for j, data in enumerate(documents):
                    path = Path(work) / f'comparison{i}-{j}.ndjson'
                    path.write_bytes(data)
                    exchanges.append(path)
            if len(exchanges) != 4 * 14:
                raise AssertionError('missing release contrasts')
            subprocess.run([args.controls, *exchanges, '--instances', *instances, '--steps', *steps,
                            '--exports', *files], check=True)
    for label, data, good in comparison_cases(4):
        for hint, altered in advice(data):
            check(f'{label}, {hint}', altered, good)
        for form, altered in spellings(data):
            check_verdict(f'{label}, {form}', altered, good)
    label, data, _ = next(comparison_cases(4))
    for changed, altered in misread_heights(data):
        check(f'{label}, {changed}', altered, False, verdict='rejected')
    # The space for checking a library follows its statements and
    # definitions, not its proofs. Allow a generous sum for each record.
    with tempfile.TemporaryDirectory() as work:
        path, sizes = Path(work) / 'proofs.ndjson', []
        for theorems in (1500, 6000):
            data = many_proofs(theorems, 60)
            path.write_bytes(data)
            code, out, err, _, peak = workloads.run_measured([*verdict_only, path])
            if code or not peak:
                raise AssertionError(('many proofs', code, out, err, peak))
            sizes.append((1024 * peak, data.count(b'\n')))
            count += 1
    (small, few), (large, many) = sizes
    if large - small > 40 * (many - few):
        raise AssertionError(('memory for checked proofs', sizes))
    for generate in (workloads.gen_a1_irrel, workloads.gen_a2_discard,
                     workloads.gen_a3_nat_lit_add, workloads.gen_a4_let_chain):
        for size in (8, 100, 1000):
            check(generate.__name__, generate(size), True)
    if args.fresh:
        project = args.mettapedia.resolve() / 'lean/mettapedia'
        tools = args.tools or Path(subprocess.check_output(
            ['lean', '--print-prefix'], cwd=project, text=True).strip()) / 'bin'
        for label, data, good in standard_basis(project, tools.resolve()):
            row = check(label, data, good, profile='standard')
            if not good and row['reason'] != 'axiom policy or statement':
                raise AssertionError((label, row))
        with tempfile.TemporaryDirectory() as work:
            compile_module('Evaluation', project, Path(work), tools.resolve())
            evaluation_history(base[0], env, project, Path(work), tools.resolve())
            for label, data, good in indexed_containers(project, Path(work), tools.resolve()):
                check(label, data, good, verdict='accepted' if good else 'rejected')
            for label, data, good in diagonal_cases(project, Path(work), tools.resolve()):
                check(label, data, good, verdict='accepted' if good else 'rejected')
            for label, data, good in recursive_arithmetic(project, Path(work), tools.resolve()):
                row = check(label, data, good, verdict='accepted' if good else 'rejected')
                if label in ('powerZero', 'divisionZero', 'productZero'):
                    small = row['work']
                if label.endswith(' discarded argument') and row['work'] > 4 * small:
                    raise AssertionError((label, 'arithmetic forced a discarded argument'))
            for label, data, good in (*proofs(project, Path(work), tools.resolve()), *numerals(project, Path(work), tools.resolve())):
                check(label, data, good)
            for label, data, good in blocks.random_exports(1, 40, blocks.reference(tools.resolve() / 'leanchecker')):
                check(label, data, good)
            for label, data, good in extra_exports(project, Path(work), tools.resolve()):
                row = check(label, data, good)
                check_verdict(label, data, good)
                if label in ('skip', 'computed', 'headOnly', 'unusedFunction', 'outerConstructor'):
                    short_work = row['work']
                if (label in ('skip long branch', 'computed long selector', 'headOnly large offset',
                              'unusedFunction large power', 'outerConstructor large power')
                        and row['work'] > 4 * short_work):
                    raise AssertionError((label, 'conversion forced an unnecessary computation'))
    print(f'PASS {count} Lean exports and an interrupted pipe')


if __name__ == '__main__':
    main()
