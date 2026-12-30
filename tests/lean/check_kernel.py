"""Check the kernel on complete documents, malformed prefixes and fresh exports."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unicodedata

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import head_forms
import inductive_blocks as blocks
import inductive_telescope_controls as telescopes
import literal_operations as literals
import nested_inductives as nested
import perf_ladder as workloads
import quotient_controls as quotients
import random_terms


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


def observed_positions():
    """A selector over element types, a near miss, and one checked byte image."""
    b, c, call = blocks, blocks.const, blocks.call
    doc = b.Library().need('Nat', 'True', 'List', 'Eq')
    seq = c('List', b.ZERO)
    xs_of = lambda a: call(seq, a)

    def selector(name, changed, other=False):
        seq_type = (lambda a: call(c('Chain'), a)) if other else xs_of

        def read(a, xs):
            action = b.arrow(b.NAT, a, a)
            nil = b.fun(b.NAT, a, body=lambda _i, fallback: fallback)

            def at(x, _xs, earlier, i, fallback):
                step = b.fun(b.NAT, a, body=lambda j, _ih: call(earlier, j, x if changed else fallback))
                return call(c('Nat.rec', b.ONE), b.fun(b.NAT, body=lambda _j: a), x, step, i)

            fields = a, seq_type(a), action, b.NAT, a
            step = b.fun(*fields, body=at)
            arms = [nil, step]
            if other:
                arms.append(b.fun(*fields, body=lambda _x, _xs, _k, _i, d: d))
            rec = c('Chain.rec', b.ONE) if other else c('List.rec', b.ONE, b.ZERO)
            return call(rec, a, b.fun(seq_type(a), body=lambda _t: action), *arms, xs)

        doc.define(name, b.every(b.TYPE, seq_type, b.NAT, lambda a, *_: a, body=lambda a, *_: a),
                   b.fun(b.TYPE, seq_type, body=read))

    selector('entry', False)
    selector('shiftFallback', True)
    cell = [lambda a: a, lambda a, _: call(c('Chain'), a)]
    doc.family('Chain', b.TYPE, [('end', []), ('cell', cell), ('other', cell)], [b.TYPE])
    selector('pick', False, other=True)

    # A fixed parameter before the spine and a distinct default after
    # the index. On empty input the function returns the parameter.
    def with_prefix(name, changed):
        def read(a, fixed, xs):
            action = b.arrow(a, b.NAT, a, a)
            nil = b.fun(a, b.NAT, a, body=lambda q, _i, _d: q)

            def at(x, _tail, earlier, q, i, d):
                step = b.fun(b.NAT, a, body=lambda j, _ih: call(earlier, x if changed else q, j, d))
                return call(c('Nat.rec', b.ONE), b.fun(b.NAT, body=lambda _j: a), x, step, i)

            step = b.fun(a, xs_of(a), action, a, b.NAT, a, body=at)
            return call(c('List.rec', b.ONE, b.ZERO), a, b.fun(xs_of(a), body=lambda _t: action),
                        nil, step, xs, fixed)

        args = b.TYPE, lambda a: a, lambda a, _: xs_of(a)
        doc.define(name, b.every(*args, b.NAT, lambda a, *_: a, body=lambda a, *_: a),
                   b.fun(*args, body=read))

    with_prefix('carry', False)
    with_prefix('shiftPrefix', True)
    a, byte, box, text, char = c('Array', b.ZERO), c('UInt8'), c('ByteArray'), c('String'), c('Char')
    for typename in ('Char', 'UInt8'):
        doc.define(typename, b.TYPE, b.NAT)
        doc.define(typename + '.ofNat', b.arrow(b.NAT, c(typename)), b.fun(b.NAT, body=lambda x: x))
    doc.family('Array', b.sort(b.up(b.U)), [('mk', [lambda t: call(c('List', b.U), t)])],
               [b.sort(b.up(b.U))], levels=['u'])
    doc.family('ByteArray', b.TYPE, [('mk', [call(a, byte)])])
    doc.define('ByteArray.IsValidUTF8', b.arrow(box, b.PROP), b.fun(box, body=lambda _: c('True')))
    valid = lambda x: call(c('ByteArray.IsValidUTF8'), x)
    doc.family('String', b.TYPE, [('ofByteArray', [box, valid])])
    word = '\x00é😀'
    items = call(c('List.nil', b.ZERO), byte)
    for n in reversed(word.encode()):
        items = call(c('List.cons', b.ZERO), byte, call(c('UInt8.ofNat'), b.numeral(n)), items)
    data = call(c('ByteArray.mk'), call(c('Array.mk', b.ZERO), byte, items))
    value = call(c('String.ofByteArray'), data, c('True.intro'))
    doc.define('String.ofList', b.arrow(xs_of(char), text), b.fun(xs_of(char), body=lambda _: value))

    def item(s, i):
        xs = b.project('Array', 0, b.project('ByteArray', 0, b.project('String', 0, s)))
        return call(c('entry'), byte, xs, i, call(c('UInt8.ofNat'), b.numeral(17)))

    doc.define('byteAt', b.arrow(text, b.NAT, b.NAT), b.fun(text, b.NAT, body=item))
    return doc


def position_cases():
    b, c, call = blocks, blocks.const, blocks.call
    doc = observed_positions()
    word = '\x00é😀'
    text = ('str', word)
    eq, refl = c('Eq', b.ONE), c('Eq.refl', b.ONE)

    def sample(i, result, reverse=False):
        read = call(c('byteAt'), text, b.numeral(i))
        a, z = (result, read) if reverse else (read, result)
        doc.theorem('observe' + str(i), call(eq, b.NAT, a, z), call(refl, b.NAT, result))

    for i, n in enumerate(word.encode()):
        sample(i, b.numeral(n), i % 2)
    sample(7, b.numeral(17))
    base = declared_records(doc)
    yield 'positions through an embedded zero', base, 'accepted', 28
    for family in ('String', 'ByteArray'):
        yield 'positions without eta for ' + family, declared_records(doc, no_eta=family), 'accepted', 28
    for name in ('ofByteArray', 'IsValidUTF8'):
        old = b'"str":"' + name.encode() + b'"'
        assert base.count(old) == 1
        yield 'positions with a renamed ' + name, base.replace(old, b'"str":"alternative"'), 'accepted', 28
    for family in ('String', 'ByteArray', 'Array'):
        rows = [json.loads(row) for row in base.splitlines()]
        block, = [f for row in rows for f in row.get('inductive', {}).get('types', [])
                  if f['name'] == doc.name(family)]
        block.update(hasEta=False, hasProjections=False)
        yield 'positions without projections for ' + family, encode(rows), 'rejected', 19
    for opaque in (False, True):
        rows = [json.loads(row) for row in base.splitlines()]
        definition, = [r for r in rows if r.get('def', {}).get('name') == doc.name('String.ofList')]
        decl = definition.pop('def')
        if opaque:
            definition['opaque'] = {key: decl[key] for key in ('all','name','levelParams','type','value')}
            definition['opaque']['isUnsafe'] = False
        else:
            rows.remove(definition)
        yield 'opaque encoding' if opaque else 'missing encoding', encode(rows), 'declined', 20 if opaque else 19
    rows = [json.loads(row) for row in base.splitlines()]
    literal, = [row for row in rows if 'strVal' in row]
    literal['strVal'] = '\x00é😁'
    yield 'changed last UTF-8 byte despite matching first', encode(rows), 'declined', 20
    sample(8, b.numeral(0))
    yield 'wrong out-of-range default', declared_records(doc), 'rejected', 28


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


def byte_fields(*, eliminators=False, literal_on_right=None):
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
    if not eliminators and literal_on_right is None:
        yield 'byte data without eta', declared_records(doc, no_eta='ByteArray'), True

    if literal_on_right is not None:
        # Projection exposes the payload in both editions of the structure.
        # Equating the entire literal with its constructor requires eta.
        made = doc.term(call(const('ByteArray.mk'), empty))
        x, y = (made, literal) if literal_on_right else (literal, made)
        equal('whole', data, x, y)
        side = 'right' if literal_on_right else 'left'
        yield 'byte literal ' + side + ' with eta', declared_records(doc), True
        yield 'byte literal ' + side + ' without eta', declared_records(doc, no_eta='ByteArray'), False
        return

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
    if eliminators:
        # Projecting a field and eliminating the complete literal have
        # different permissions. Only the feature on the major changes.
        for family, ty, view, lit, target in (
                ('ByteArray', data, call(array, byte), literal, doc.term(empty)),
                ('String', text, data, string, literal)):
            motive = doc.term(blocks.fun(ty, body=lambda _: view))
            branch = doc.term(blocks.fun(view, body=lambda x: x))
            answer = doc.apps(doc.const(family + '.rec', [doc.level(blocks.ONE)]), motive, branch, lit)
            equal('case' + family, view, answer, target)
            yield family + ' recursor with eta', declared_records(doc), True
            yield family + ' recursor without eta', declared_records(doc, no_eta=family), False
        return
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


def metadata_declarations():
    """Use the last metadata alias as a type in an actual declaration."""
    for name, payload, depth in (('empty', {}, 1), ('integer', {'k': 123}, 1),
                                 ('nested', {'x': [[['tag']]]}, 1), ('retained', {}, 77)):
        doc = blocks.Document()
        rows = [json.loads(doc.lines[0]), {'ie': 0, 'sort': 0}]
        rows.extend({'ie': i, 'mdata': {'data': payload, 'expr': i - 1}} for i in range(1, depth + 1))
        rows.extend([{'in': 1, 'str': {'pre': 0, 'str': 'sample'}},
                     {'axiom': {'name': 1, 'type': depth, 'levelParams': [], 'isUnsafe': False}}])
        yield f'metadata used by a declaration, {name}', encode(rows), True


def opaque_safety():
    """Only historical editions allow an opaque declaration to omit isUnsafe."""
    for lean, fmt in (('4.36.0', '3.1.0'), ('4.37.0', '3.1.0'), ('4.37.1', '3.1.0'),
                      ('4.38.0-rc1', '3.1.0'), ('4.38.0-rc1', '3.2.0')):
        doc = blocks.Document()
        doc.opaque('sample', blocks.TYPE, blocks.PROP)
        rows = list(map(json.loads, doc.lines))
        rows[0]['meta']['lean']['version'] = lean
        rows[0]['meta']['format']['version'] = fmt
        del rows[-1]['opaque']['isUnsafe']
        yield f'opaque safety omission in {lean}, format {fmt}', encode(rows), not lean.startswith('4.38.')


def recursor_prefixes():
    """The minor binders have the same domains in the equation and its type."""
    for change in ('rename', 'domain', 'motive'):
        doc = blocks.Library().need('Bool')
        rows = list(map(json.loads, declared_records(doc).decode().splitlines()))
        rec = next(r['inductive']['recs'][0] for r in rows if 'inductive' in r)
        nodes = {r['ie']: r for r in rows if 'ie' in r}
        motive = nodes[rec['rules'][0]['rhs']]['lam']
        minor = nodes[motive['body']]['lam']
        if change == 'rename':
            minor['name'] = rec['name']
        elif change == 'domain':
            minor['type'] = motive['type']
        else:
            motive['type'] = rec['type']
        yield f'recursor prefix {change}', encode(rows), change == 'rename'


def iterated_addition():
    """Changing the seed function or the repeated call invalidates the shortcut."""
    b = blocks
    nat, fun, app, lit, const = b.NAT, b.fun, b.call, b.numeral, b.const
    unary, binary = b.arrow(nat, nat), b.arrow(nat, nat, nat)

    def recur(ty, base, step, n):
        return app(const('Nat.rec', b.ONE), fun(nat, body=lambda _: ty), base, fun(nat, ty, body=step), n)

    for d, n, x, change, error in (
            (1, 0, 3, '', 0), (3, 4, 5, '', 0), (0, 3, 7, '', 0), (1, 5, 0, '', 1),
            (1, 2, 4, 'double-seed', 0), (3, 3, 1, 'single-call', 0)):
        doc = b.Library().need('Nat', 'Eq')
        doc.define('Nat.add', binary, fun(nat, nat, body=lambda a, k: recur(
            nat, a, lambda _, z: app(const('Nat.succ'), z), k)))

        def seed(y):
            arg = app(const('Nat.add'), y, y) if change == 'double-seed' else y
            return app(const('Nat.add'), arg, lit(d))

        def step(_, f):
            return fun(nat, body=lambda y: app(f, y if change == 'single-call' else app(f, y)))

        doc.define('repeat', binary, fun(nat, body=lambda i: recur(unary, fun(nat, body=seed), step, i)))
        doc.define('result', nat, app(const('repeat'), lit(n), lit(x)))
        answer = lit(x + (d << n) + error)
        doc.theorem('observe', app(const('Eq', b.ONE), nat, const('result'), answer),
                    app(const('Eq.refl', b.ONE), nat, answer))
        yield f'iteration {d}, {n}, {x}, {change or "twice"}, error {error}', declared_records(doc), not (change or error)


def repeated_bindings():
    """Equal open bodies, an unused intermediate, and the same index under a lambda."""
    b = blocks
    for n, index, nested, change in (
            (6, 0, False, ''), (7, 0, False, ''), (6, 0, True, ''), (7, 0, True, ''),
            (6, 1, False, ''), (7, 1, True, ''), (7, 6, True, ''), (7, 7, False, ''),
            (7, 8, False, ''), (7, 8, True, ''), (7, 0, True, 'type'), (7, 0, False, 'answer')):
        doc = b.Library().need('Bool', 'Eq')
        result = b.BOOL
        typ = doc.term(result)
        yes, no = doc.const('Bool.true'), doc.const('Bool.false')
        motive = doc.term(b.fun(result, body=lambda _: result))
        ls = [doc.level(b.ONE)]
        flip = doc.apps(doc.const('Bool.rec', ls), motive, yes, no, doc.bvar(0))
        body = doc.bvar(index + int(nested))
        if nested:
            body = doc.app(doc.lam('z', typ, body), yes)
        for i in range(n):
            domain = doc.sort(doc.level(b.ONE)) if change == 'type' and i == n // 2 else typ
            body = doc.let_e('x', domain, flip, body)
        doc.add_def('run', typ, doc.let_e('x', typ, no, body))
        if change != 'type' and index <= n:
            value = yes if bool((n - index) % 2) != (change == 'answer') else no
            doc.add_thm('observed', doc.apps(doc.const('Eq', ls), typ, doc.const('run'), value),
                        doc.apps(doc.const('Eq.refl', ls), typ, value))
        label = f'let run {n}, index {index}, lambda {nested}, {change or "original"}'
        yield label, declared_records(doc), index <= n and not change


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


def product_endpoint_controls():
    """Issue a false witness for a true equation, then change the statement alone.

    A natural product can be zero or equal its first factor. A declaration
    named Nat.mul may also have an entirely different definition. Each case
    is asked directly so that ordinary admission cannot hide a false alarm.
    """
    b = blocks

    def iterate(initial, step, n):
        return b.call(b.const('Nat.rec', b.ONE), b.fun(b.NAT, body=lambda _: b.NAT),
                      initial, b.fun(b.NAT, b.NAT, body=step), n)

    def multiply(x, y):
        return iterate(b.const('Nat.zero'), lambda _, p: b.call(b.const('Nat.add'), p, x), y)

    def arithmetic(changed_mul=False):
        d = b.Library().need('Nat', 'Eq')
        binary = b.arrow(b.NAT, b.NAT, b.NAT)
        d.define('Nat.add', binary, b.fun(b.NAT, b.NAT, body=lambda x, y: iterate(
            x, lambda _, z: b.call(b.const('Nat.succ'), z), y)))
        d.define('Nat.mul', binary, b.fun(b.NAT, b.NAT, body=(lambda _, y: y) if changed_mul else multiply))
        return d

    for name, initial, a, n, result, changed_mul, valid in (
            ('base', 1, 0, 1, 1, False, True),
            ('zero-product', 0, 2, 7, 0, False, True),
            ('positive-factor', 1, 3, 7, 6, False, False),
            ('theorem', 1, 6, 6, 720, False, True),
            ('equal-bound', 1, 2, 2, 2, False, True),
            ('other-product', 1, 1, 7, 1, True, True),
            ('large-factor', 1, 6, 2**64 + 6, 720, False, False),
            ('large-statement', 1, 2**64 + 6, 6, 720, False, False),
    ):
        d = arithmetic(changed_mul)

        def f(k):
            return iterate(b.numeral(initial), lambda i, p: b.call(
                b.const('Nat.mul'), b.call(b.const('Nat.succ'), i), p), b.numeral(k))

        d.theorem('example', b.call(b.const('Eq', b.ONE), b.NAT, f(a), b.numeral(result)),
                  b.call(b.const('Eq.refl', b.ONE), b.NAT, f(n)))
        yield name, d.encode(), valid, None

    # Change both the initial value and the recurrence, keeping the
    # recursion depth fixed. With seed 1 the value is 6! = 720. Changing
    # the seed in the witness alone leaves that true statement intact.
    def product(seed):
        return iterate(b.numeral(seed), lambda i, p: b.call(
            b.const('Nat.mul'), b.call(b.const('Nat.add'), i, b.numeral(seed)), p), b.numeral(6))

    large = 2**64 + 1
    for label, stated, supplied, reason in (
            ('same-seed', 1, 1, ''),
            ('changed-statement', large, 1, 'Disproved'),
            ('changed-witness', 1, large, 'TypeMismatch')):
        d = arithmetic()
        d.theorem('example', b.call(b.const('Eq', b.ONE), b.NAT, product(stated), b.numeral(720)),
                  b.call(b.const('Eq.refl', b.ONE), b.NAT, product(supplied)))
        yield label, d.encode(), not reason, reason


def record_expansions():
    """Rebuild a record from its fields, then change just the last data field."""
    b = blocks
    eq, refl = b.const('Eq', b.ONE), b.const('Eq.refl', b.ONE)
    for changed, reverse in itertools.product((False, True), repeat=2):
        doc = b.Library().need('Nat', 'True', 'Bool', 'Eq')
        doc.family('Row', b.TYPE, [('mk', [b.NAT, b.TRUE, lambda a, *_: a])], [b.TYPE])
        row = b.call(b.const('Row'), b.BOOL)
        domain = b.arrow(b.NAT, row)

        def sides(f):
            r = b.call(f, b.numeral(0))
            last = b.const('Bool.true') if changed else b.project('Row', 2, r)
            made = b.call(b.const('Row.mk'), b.BOOL, b.project('Row', 0, r), b.const('True.intro'), last)
            return (made, r) if reverse else (r, made)

        doc.theorem('example', b.every(domain, body=lambda f: b.call(eq, row, *sides(f))),
                    b.fun(domain, body=lambda f: b.call(refl, row, sides(f)[0])))
        yield f'record eta, changed={changed}, reverse={reverse}', doc.encode(), not changed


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
    # mdata aliases an expression across declaration blocks and ignores arbitrary keys in data.
    mdata_rows = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "hp"}},
        {"in": 3, "str": {"pre": 0, "str": "q"}},
        {"ie": 0, "sort": 0},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": False}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"ie": 3, "mdata": {"data": {"type": 999, "ie": 999, "const": {"name": 999}}, "expr": 1}},
        {"ie": 4, "mdata": {"data": {"nested": [1, True, None, "v"]}, "expr": 3}},
        {"ie": 5, "mdata": {"data": {}, "expr": 2}},
        {"thm": {"name": 3, "levelParams": [], "type": 4, "value": 5, "all": [3]}},
    ]
    yield 'mdata across declaration blocks', encode(mdata_rows), True


def local_type_families():
    """Under A : Type, P : Prop, x y : P and F G : P → Type, check z at a second type."""
    for left, right, accepts in (
            ('A', 'Fx', False), ('Fx', 'A', False), ('Fx', 'Gx', False),
            ('Fx', 'Fy', True), ('A', 'hidden', True), ('Fx', 'alias', True)):
        b = workloads.NDJSONBuilder()
        sort = b.sort(b.lsucc(0))
        prop = b.sort(0)
        arg = b.bvar
        typ = b.pi('_', arg(2), sort)
        binders = [('A', sort), ('P', prop), ('x', arg(0)), ('y', arg(1)),
                   ('F', typ), ('G', b.pi('_', arg(3), sort))]

        def field(name, depth):
            # In the body of the last product, z is the nearest binder.
            a, p, x, y, f, g = (arg(depth + i) for i in range(5, -1, -1))
            if name == 'A':
                return a
            if name == 'hidden':
                return b.app(b.lam('_', p, arg(depth + 6)), x)
            if name == 'alias':
                return b.let_e('H', b.pi('_', p, sort), f, b.app(arg(0), arg(depth + 3)))
            return b.app(g if name == 'Gx' else f, y if name == 'Fy' else x)

        binders.append(('z', field(left, 0)))
        result, value = field(right, 1), arg(0)
        for label, domain in reversed(binders):
            result = b.pi(label, domain, result)
            value = b.lam(label, domain, value)
        b.add_def('Guard.apply', result, value)
        yield f'local type family {left} against {right}', b.encode(), accepts


def local_and_inductive_families():
    """Only parameters are rigid. Let-bound heads can compute the family itself."""
    b = blocks
    function = b.arrow(b.PROP, b.PROP)
    ne = b.const('Nonempty', b.ZERO)

    def form(kind, p, f):
        if kind == 'parameter':
            return p
        if kind == 'applied':
            return b.call(f, p)
        if kind == 'alias':
            return b.let(b.PROP, b.call(ne, p), lambda local: local)
        if kind == 'function alias':
            return b.let(function, ne, lambda local: b.call(local, p))
        raise AssertionError(kind)

    for name in ('parameter', 'applied', 'alias', 'function alias'):
        for reverse in (False, True):
            def side(p, f, output):
                return form(name, p, f) if output == reverse else b.call(ne, p)

            doc = b.Library().need('Nonempty')
            args = [b.PROP, function, lambda p, f: side(p, f, False)]
            doc.theorem('Guard.convert', b.every(*args, body=lambda p, f, _: side(p, f, True)),
                        b.fun(*args, body=lambda _p, _f, z: z))
            yield f'local {name} vs inductive, reverse={reverse}', doc.encode(), name.endswith('alias')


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

    yield from byte_fields(eliminators=True)
    for side in (False, True):
        yield from byte_fields(literal_on_right=side)
    yield from repeated_bindings()
    yield from recursor_prefixes()
    yield from iterated_addition()
    yield from opaque_safety()
    yield from metadata_declarations()

    # With the transitional format only the release tag selects the
    # declared policy, even before the first inductive block.
    for fmt in ('3.1.0', '3.2.0'):
        for suffix in ('', ', commit ' + 'a7' * 20):
            doc = blocks.Document()
            doc.opaque('sample', blocks.TYPE, blocks.PROP)
            rows = list(map(json.loads, doc.lines))
            tag = '4.38.0-rc2' + suffix
            rows[0]['meta']['lean']['version'] = tag
            rows[0]['meta']['format']['version'] = fmt
            yield f'opaque safety in {tag}, format {fmt}', encode(rows), True
            del rows[-1]['opaque']['isUnsafe']
            yield f'opaque safety omission in {tag}, format {fmt}', encode(rows), False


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
    d = blocks.Library().need('False')
    d.theorem('test', blocks.FALSE, blocks.fun(blocks.FALSE, body=lambda h: h))
    yield 'a function for a member of an inductive type', d.encode(), 'rejected', 'function type'
    b = workloads.NDJSONBuilder()
    b.add_def('unlicensed', b.sort(0), b.nat_val(1))
    yield 'missing numeral expansion', b.encode(), 'declined', 'value typing'
    d = blocks.Library()
    d.axiom('OtherType', blocks.TYPE)
    d.define('mismatch', blocks.const('OtherType'), blocks.numeral(5))
    yield 'numeral cannot inhabit an unrelated rigid type', d.encode(), 'rejected', 'numeral at a different declared type'
    d = blocks.Library()
    d.axiom('OtherType', blocks.TYPE)
    d.define('mismatch', blocks.const('OtherType'), ('str', 'a'))
    yield 'string literal cannot inhabit an unrelated rigid type', d.encode(), 'rejected', 'literal at a different declared type'
    d = blocks.Library()
    d.axiom('String', blocks.TYPE)
    d.axiom('OtherType', blocks.TYPE)
    d.define('mismatch', blocks.const('OtherType'), ('str', 'a'))
    yield 'string literal with axiom String cannot inhabit an unrelated rigid type', d.encode(), 'rejected', 'literal at a different declared type'
    d = blocks.Library().need('Nat', 'List')
    d.define('mismatch', blocks.call(blocks.const('List', blocks.ZERO), blocks.NAT), ('str', 'a'))
    yield 'string literal cannot inhabit an applied unrelated family', d.encode(), 'rejected', 'literal at a different declared type'
    d = blocks.Library()
    d.axiom('String', blocks.TYPE)
    d.define('Alias', blocks.TYPE, blocks.const('String'))
    d.define('maybe', blocks.const('Alias'), ('str', 'a'))
    yield 'string literal at transparent alias of axiom String stays declined', d.encode(), 'declined', 'value typing'
    d = blocks.Library()
    d.axiom('OtherType', blocks.TYPE)
    d.add_def('mismatch', d.term(blocks.const('OtherType')), d._expr(('bytes', '00'), {'byteArrayVal': '00'}))
    yield 'byte array literal cannot inhabit an unrelated rigid type', declared_records(d), 'rejected', 'literal at a different declared type'
    b = workloads.NDJSONBuilder()
    b.add_def('P', b.sort(b.lsucc(0)), b.sort(0))
    for flag in ('unsafe', 'partial'):
        yield flag, b.encode().replace(b'"safe"', json.dumps(flag).encode()), 'declined', 'unsafe or partial declaration'
    # The safety alternatives and the top-level constructor tags of a
    # supported version are closed. Extra payload fields remain extensible.
    for flag in ('future', 'Safe', ''):
        yield f'unknown safety {flag!r}', b.encode().replace(b'"safe"', json.dumps(flag).encode()), 'rejected', 'malformed export'
    head = json.loads(b.lines[0])
    for name, row in (('name', {'in': 1, 'anon': 0}), ('level', {'il': 1, 'zero': 0}),
                      ('expression', {'ie': 0, 'fvar': 1}), ('declaration', {'futureDeclaration': {}})):
        yield f'unknown {name} constructor', encode([head, row]), 'rejected', 'malformed export'
    unsupported = {'meta': {'format': {'version': '2.0.0'}}}
    yield 'unsupported edition', encode([unsupported]), 'declined', 'export version'
    yield 'second header after unsupported edition', encode([unsupported, head]), 'rejected', 'malformed export'
    rows = [*map(json.loads, b.lines)]
    missing = {**rows[-1], 'def': {k: v for k, v in rows[-1]['def'].items() if k != 'safety'}}
    yield 'missing safety', encode([*rows[:-1], missing]), 'rejected', 'malformed export'
    for label, value in (('non-string safety', 0), ('NUL safety', 'safe\x00unsafe')):
        changed = {**rows[-1], 'def': {**rows[-1]['def'], 'safety': value}}
        yield label, encode([*rows[:-1], changed]), 'rejected', 'malformed export'
    for key, idx in (('in', 1), ('il', 1), ('ie', 0)):
        yield f'lone {key}', encode([rows[0], {key: idx}]), 'rejected', 'malformed export'
    # Metadata annotations erase to their underlying expression, including chained mdata,
    # deep JSON data objects, and projections over constructors; malformed mdata refuses and
    # extra unknown fields on a complete mdata object stay declined.
    mbase = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"ie": 0, "sort": 0},
    ]
    deep = 0
    for _ in range(300):
        deep = [deep]
    yield 'mdata empty object', encode([*mbase, {"ie": 1, "mdata": {"data": {}, "expr": 0}}]), 'accepted', 'checked'
    yield 'mdata integer payload', encode([*mbase, {"ie": 1, "mdata": {"data": {"k": 123}, "expr": 0}}]), 'accepted', 'checked'
    yield 'mdata deep nested payload', encode([*mbase, {"ie": 1, "mdata": {"data": {"x": deep}, "expr": 0}}]), 'accepted', 'checked'
    yield 'mdata extra key declines', encode([*mbase, {"ie": 1, "mdata": {"data": {}, "expr": 0, "extra": 1}}]), 'declined', 'unknown field'
    for label, payload in (
            ('mdata not object', 0),
            ('mdata missing data', {"expr": 0}),
            ('mdata missing expr', {"data": {}}),
            ('mdata typo data', {"date": {}, "expr": 0}),
            ('mdata typo expr', {"data": {}, "exps": 0}),
            ('mdata array data', {"data": [], "expr": 0}),
            ('mdata null data', {"data": None, "expr": 0}),
            ('mdata string data', {"data": "x", "expr": 0})):
        yield label, encode([*mbase, {"ie": 1, "mdata": payload}]), 'rejected', 'malformed export'
    yield 'mdata unknown expr', encode([*mbase, {"ie": 1, "mdata": {"data": {}, "expr": 99}}]), 'rejected', 'unknown or forward reference'
    yield 'mdata self reference', encode([mbase[0], {"ie": 0, "mdata": {"data": {}, "expr": 0}}]), 'rejected', 'unknown or forward reference'
    yield 'mdata forward cycle', encode([
        mbase[0],
        {"ie": 0, "mdata": {"data": {}, "expr": 1}},
        {"ie": 1, "mdata": {"data": {}, "expr": 0}},
    ]), 'rejected', 'unknown or forward reference'
    yield 'mdata hides loose bvar', encode([
        mbase[0],
        {"in": 1, "str": {"pre": 0, "str": "bad"}},
        {"ie": 0, "bvar": 0},
        {"ie": 1, "mdata": {"data": {}, "expr": 0}},
        {"axiom": {"name": 1, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]), 'rejected', 'loose variable'
    yield 'mdata hides bad level', encode([
        mbase[0],
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"in": 2, "str": {"pre": 0, "str": "bad"}},
        {"il": 1, "param": 1},
        {"ie": 0, "sort": 1},
        {"ie": 1, "mdata": {"data": {}, "expr": 0}},
        {"axiom": {"name": 2, "levelParams": [], "type": 1, "isUnsafe": False}},
    ]), 'rejected', 'unbound universe parameter'
    # Projection over an mdata-wrapped constructor reduces normally.
    d = blocks.Library().need('Nat', 'Eq')
    d.family('Pair', blocks.TYPE, [('mk', [blocks.NAT, blocks.NAT])])
    p_val = blocks.call(blocks.const('Pair.mk'), blocks.const('Nat.zero'), blocks.numeral(1))
    d.theorem('projMdata',
              blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                          blocks.project('Pair', 1, p_val), blocks.numeral(1)),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.numeral(1)))
    p_rows = list(map(json.loads, d.lines))
    proj_idx = next(i for i, r in enumerate(p_rows) if 'proj' in r)
    wrapped_ie = p_rows[proj_idx]['proj']['struct']
    new_ie = max((r['ie'] for r in p_rows if 'ie' in r)) + 1
    p_rows[proj_idx]['proj']['struct'] = new_ie
    p_rows.insert(proj_idx, {'ie': new_ie, 'mdata': {'data': {'tag': 'pair'}, 'expr': wrapped_ie}})
    yield 'projection over mdata-wrapped constructor', encode(p_rows), 'accepted', 'checked'
    # Alias lifetime across table/buffer growth: empty first string, large string, wide universe-level const,
    # and chained/repeated mdata forcing reallocations in InputTable and Copy lists.
    g_rows = [
        {"meta": {"format": {"version": "3.2.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "C"}},
        {"ie": 0, "strVal": ""},
        {"ie": 1, "mdata": {"data": {}, "expr": 0}},
        {"ie": 2, "strVal": "x" * 16384},
        {"ie": 3, "mdata": {"data": {"big": True}, "expr": 2}},
        {"ie": 4, "const": {"name": 1, "us": [0] * 64}},
        {"ie": 5, "mdata": {"data": {}, "expr": 4}},
    ]
    nxt = 6
    for prev in (1, 3, 5):
        cur = prev
        for _ in range(24):
            g_rows.append({"ie": nxt, "mdata": {"data": {"step": nxt}, "expr": cur}})
            cur = nxt
            nxt += 1
    yield 'mdata alias lifetime across buffer growth', encode(g_rows), 'accepted', 'checked'
    # Missing mandatory 3.1/3.2 keys refuse as malformed even with a misspelled key,
    # while complete objects with an extra unknown field preserve forward-compatible decline.
    yield 'str missing pre with typo', encode([mbase[0], {"in": 1, "str": {"Pre": 0, "str": "a"}}]), 'rejected', 'malformed export'
    yield 'num missing i with typo', encode([mbase[0], {"in": 1, "num": {"pre": 0, "I": 1}}]), 'rejected', 'malformed export'
    yield 'lam missing binderInfo with typo', encode([*mbase, {"ie": 1, "lam": {"name": 0, "type": 0, "body": 0, "binderinfo": "default"}}]), 'rejected', 'malformed export'
    yield 'letE missing nondep with typo', encode([*mbase, {"ie": 1, "letE": {"name": 0, "type": 0, "value": 0, "body": 0, "nonDep": False}}]), 'rejected', 'malformed export'
    yield 'proj missing typeName with typo', encode([*mbase, {"ie": 1, "proj": {"typename": 0, "idx": 0, "struct": 0}}]), 'rejected', 'malformed export'
    yield 'axiom missing isUnsafe with typo', encode([
        *mbase,
        {"in": 1, "str": {"pre": 0, "str": "ax"}},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isunsafe": False}},
    ]), 'rejected', 'malformed export'
    bad_def = {**rows[-1], 'def': {('levelparams' if k == 'levelParams' else k): v for k, v in rows[-1]['def'].items()}}
    yield 'def missing levelParams with typo', encode([*rows[:-1], bad_def]), 'rejected', 'malformed export'
    bad_hints = {**rows[-1], 'def': {**rows[-1]['def'], 'hints': {'abbrev': 0}}}
    yield 'def hints object missing regular', encode([*rows[:-1], bad_hints]), 'rejected', 'malformed export'
    extra_def = {**rows[-1], 'def': {**rows[-1]['def'], 'futureField': 1}}
    yield 'def complete with extra field declines', encode([*rows[:-1], extra_def]), 'declined', 'unknown field'
    extra_hints = {**rows[-1], 'def': {**rows[-1]['def'], 'hints': {'regular': 0, 'futureField': 1}}}
    yield 'def hints complete with extra field declines', encode([*rows[:-1], extra_hints]), 'declined', 'unknown field'
    yield 'lam complete with extra field declines', encode([
        *mbase,
        {"ie": 1, "lam": {"name": 0, "type": 0, "body": 0, "binderInfo": "default", "futureField": 1}},
    ]), 'declined', 'unknown field'
    d = blocks.Document()
    d.family('Box', blocks.TYPE, [('mk', [blocks.PROP])], large=True)
    irows = list(map(json.loads, d.lines))
    for label, section, old_key, new_key in (
            ('family missing numParams with typo', 'types', 'numParams', 'numparams'),
            ('ctor missing numFields with typo', 'ctors', 'numFields', 'numfields')):
        mod = json.loads(json.dumps(irows))
        entry = mod[-1]['inductive'][section][0]
        entry[new_key] = entry.pop(old_key)
        yield label, encode(mod), 'rejected', 'malformed export'
    mod = json.loads(json.dumps(irows))
    rule = mod[-1]['inductive']['recs'][0]['rules'][0]
    rule['nFields'] = rule.pop('nfields')
    yield 'rec rule missing nfields with typo', encode(mod), 'rejected', 'malformed export'
    mod = json.loads(json.dumps(irows))
    fam = mod[-1]['inductive']['types'][0]
    del fam['isReflexive']
    fam['futureFeature'] = True
    yield 'family transitional future feature declines', encode(mod), 'declined', 'unknown field'
    mod = json.loads(json.dumps(irows))
    mod[-1]['inductive']['types'][0]['futureFeature'] = True
    yield 'family complete 3.1 with extra field declines', encode(mod), 'declined', 'unknown field'
    d = blocks.Document()
    d.opaque('optOp', blocks.TYPE, blocks.PROP)
    orows = list(map(json.loads, d.lines))
    del orows[-1]['opaque']['isUnsafe']
    yield 'opaque omitting optional isUnsafe accepts', encode(orows), 'accepted', 'checked'
    orows[-1]['opaque']['futureField'] = True
    yield 'opaque complete with extra field declines', encode(orows), 'declined', 'unknown field'
    # An opaque constant never unfolds to a function type or non-eta data constructor,
    # while proof irrelevance and structure eta still equate it when the type permits.
    d = blocks.Library()
    prop_id = blocks.every(blocks.PROP, lambda p: p, body=lambda p, _: p)
    d.opaque('secret', blocks.PROP, prop_id)
    d.theorem('badOpaquePi', blocks.const('secret'), blocks.fun(blocks.PROP, lambda p: p, body=lambda _, h: h))
    yield 'opaque constant against function type', d.encode(), 'rejected', 'function type'
    d = blocks.Library().need('Nat', 'Eq')
    d.opaque('hidden', blocks.NAT, blocks.const('Nat.zero'))
    d.theorem('badOpaqueCtor', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                           blocks.const('hidden'), blocks.const('Nat.zero')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.const('Nat.zero')))
    yield 'opaque constant against data constructor', d.encode(), 'rejected', 'does not reduce to constructor'
    d = blocks.Library().need('Eq', 'True', 'Nat')
    d.family('Unit', blocks.TYPE, [('mk', [])])
    d.define('MyUnit', blocks.TYPE, blocks.const('Unit'))
    d.opaque('u', blocks.const('MyUnit'), blocks.const('Unit.mk'))
    d.theorem('opaqueUnitEta', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('MyUnit'),
                                           blocks.const('u'), blocks.const('Unit.mk')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('MyUnit'), blocks.const('u')))
    d.define('MyProp', blocks.PROP, blocks.const('True'))
    d.opaque('p', blocks.const('MyProp'), blocks.const('True.intro'))
    d.theorem('opaqueProofIrr', blocks.call(blocks.const('Eq', blocks.ZERO), blocks.const('MyProp'),
                                            blocks.const('p'), blocks.const('True.intro')),
              blocks.call(blocks.const('Eq.refl', blocks.ZERO), blocks.const('MyProp'), blocks.const('p')))
    d.opaque('P', blocks.PROP, blocks.const('True'))
    d.axiom('pa', blocks.const('P'))
    d.axiom('pb', blocks.const('P'))
    d.theorem('opaquePropIrr', blocks.call(blocks.const('Eq', blocks.ZERO), blocks.const('P'),
                                           blocks.const('pa'), blocks.const('pb')),
              blocks.call(blocks.const('Eq.refl', blocks.ZERO), blocks.const('P'), blocks.const('pa')))
    u_fn = blocks.arrow(blocks.NAT, blocks.const('Unit'))
    d.opaque('fu', u_fn, blocks.fun(blocks.NAT, body=lambda _: blocks.const('Unit.mk')))
    d.theorem('opaqueFunUnit', blocks.call(blocks.const('Eq', blocks.ONE), u_fn,
                                           blocks.const('fu'), blocks.fun(blocks.NAT, body=lambda _: blocks.const('Unit.mk'))),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), u_fn, blocks.const('fu')))
    p_fn = blocks.arrow(blocks.NAT, blocks.const('True'))
    d.opaque('fp', p_fn, blocks.fun(blocks.NAT, body=lambda _: blocks.const('True.intro')))
    d.theorem('opaqueFunProp', blocks.call(blocks.const('Eq', blocks.ZERO), p_fn,
                                           blocks.const('fp'), blocks.fun(blocks.NAT, body=lambda _: blocks.const('True.intro'))),
              blocks.call(blocks.const('Eq.refl', blocks.ZERO), p_fn, blocks.const('fp')))
    d.family('Wrap', blocks.TYPE, [('mk', [blocks.const('Unit'), blocks.const('True')])])
    d.opaque('w', blocks.const('Wrap'), blocks.call(blocks.const('Wrap.mk'), blocks.const('Unit.mk'), blocks.const('True.intro')))
    d.theorem('opaqueWrapEta', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('Wrap'),
                                           blocks.const('w'), blocks.call(blocks.const('Wrap.mk'), blocks.const('Unit.mk'), blocks.const('True.intro'))),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('Wrap'), blocks.const('w')))
    d.define('K', blocks.arrow(blocks.PROP, blocks.NAT), blocks.fun(blocks.PROP, body=lambda _: blocks.const('Nat.zero')))
    d.theorem('discardedOpaquePi', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                               blocks.call(blocks.const('K'), blocks.const('P')),
                                               blocks.call(blocks.const('K'), blocks.every(blocks.PROP, body=lambda q: q))),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.const('Nat.zero')))
    yield 'opaque constant under eta, proof irrelevance and discarding', d.encode(), 'accepted', 'checked'
    # A 1-constructor structure without eta in 3.2 refuses an opaque value; with eta it stays accepted (or declined if fields differ).
    d = blocks.Library().need('Eq')
    d.family('Unit', blocks.TYPE, [('mk', [])])
    d.opaque('u', blocks.const('Unit'), blocks.const('Unit.mk'))
    d.theorem('uEq', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('Unit'),
                                 blocks.const('u'), blocks.const('Unit.mk')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('Unit'), blocks.const('u')))
    yield 'opaque constant of structure without eta', declared_records(d, no_eta='Unit'), 'rejected', 'does not reduce to constructor'
    # Stock Lean reduces Nat.* / ByteArray.* by name even when opaque or axiom; preserve decline rather than falsely refusing stock-accepted files,
    # including through def aliases and mdata expression aliases, while non-builtin opaque aliases still refuse.
    for kind in ('opaque', 'axiom'):
        d = blocks.Library().need('Nat', 'Eq')
        getattr(d, kind)('Nat.add', blocks.arrow(blocks.NAT, blocks.NAT, blocks.NAT),
                         *([blocks.fun(blocks.NAT, blocks.NAT, body=lambda _x, _y: blocks.const('Nat.zero'))] if kind == 'opaque' else []))
        d.theorem('addStock', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                          blocks.call(blocks.const('Nat.add'), blocks.numeral(1), blocks.numeral(1)),
                                          blocks.numeral(2)),
                  blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.numeral(2)))
        yield f'{kind} Nat.add preserves decline', declared_records(d), 'declined', 'value typing'
        d = blocks.Library().need('Nat', 'Eq')
        getattr(d, kind)('Nat.add', blocks.arrow(blocks.NAT, blocks.NAT, blocks.NAT),
                         *([blocks.fun(blocks.NAT, blocks.NAT, body=lambda _x, _y: blocks.const('Nat.zero'))] if kind == 'opaque' else []))
        d.define('myAdd', blocks.arrow(blocks.NAT, blocks.NAT, blocks.NAT), blocks.const('Nat.add'))
        d.theorem('addAliasStock', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                               blocks.call(blocks.const('myAdd'), blocks.numeral(1), blocks.numeral(1)),
                                               blocks.numeral(2)),
                  blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.numeral(2)))
        yield f'{kind} Nat.add def alias preserves decline', declared_records(d), 'declined', 'value typing'
        # Wrap Nat.add itself and the Nat.add 1 1 call in mdata.
        d = blocks.Library().need('Nat', 'Eq')
        getattr(d, kind)('Nat.add', blocks.arrow(blocks.NAT, blocks.NAT, blocks.NAT),
                         *([blocks.fun(blocks.NAT, blocks.NAT, body=lambda _x, _y: blocks.const('Nat.zero'))] if kind == 'opaque' else []))
        d.theorem('addMdataStock', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                               blocks.call(blocks.const('Nat.add'), blocks.numeral(1), blocks.numeral(1)),
                                               blocks.numeral(2)),
                  blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.numeral(2)))
        m_rows = list(map(json.loads, declared_records(d).decode().splitlines()))
        add_name = next(r['in'] for r in m_rows if 'str' in r and r['str']['str'] == 'add')
        add_ie = next(r['ie'] for r in m_rows if 'const' in r and r['const']['name'] == add_name)
        app_idx = next(i for i, r in enumerate(m_rows) if 'app' in r and r['app']['fn'] == add_ie)
        new_ie = max(r['ie'] for r in m_rows if 'ie' in r) + 1
        m_rows[app_idx]['app']['fn'] = new_ie
        m_rows.insert(app_idx, {'ie': new_ie, 'mdata': {'data': {'alias': 'add'}, 'expr': add_ie}})
        yield f'{kind} Nat.add mdata alias preserves decline', encode(m_rows), 'declined', 'value typing'
    d = blocks.Library().need('Nat', 'Bool', 'Eq')
    d.opaque('Nat.beq', blocks.arrow(blocks.NAT, blocks.NAT, blocks.BOOL),
             blocks.fun(blocks.NAT, blocks.NAT, body=lambda _x, _y: blocks.const('Bool.false')))
    d.define('myBeq', blocks.arrow(blocks.NAT, blocks.NAT, blocks.BOOL), blocks.const('Nat.beq'))
    d.theorem('beqStock', blocks.call(blocks.const('Eq', blocks.ONE), blocks.BOOL,
                                      blocks.call(blocks.const('Nat.beq'), blocks.numeral(1), blocks.numeral(1)),
                                      blocks.const('Bool.true')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.BOOL, blocks.const('Bool.true')))
    yield 'opaque Nat.beq preserves decline', declared_records(d), 'declined', 'value typing'
    d = blocks.Library().need('Nat', 'Bool', 'Eq')
    d.opaque('Nat.beq', blocks.arrow(blocks.NAT, blocks.NAT, blocks.BOOL),
             blocks.fun(blocks.NAT, blocks.NAT, body=lambda _x, _y: blocks.const('Bool.false')))
    d.define('myBeq', blocks.arrow(blocks.NAT, blocks.NAT, blocks.BOOL), blocks.const('Nat.beq'))
    d.theorem('beqAliasStock', blocks.call(blocks.const('Eq', blocks.ONE), blocks.BOOL,
                                           blocks.call(blocks.const('myBeq'), blocks.numeral(1), blocks.numeral(1)),
                                           blocks.const('Bool.true')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.BOOL, blocks.const('Bool.true')))
    yield 'opaque Nat.beq def alias preserves decline', declared_records(d), 'declined', 'value typing'
    d = blocks.Library().need('Nat', 'Eq')
    d.opaque('hidden', blocks.NAT, blocks.const('Nat.zero'))
    d.define('myHidden', blocks.NAT, blocks.const('hidden'))
    d.theorem('badHiddenAlias', blocks.call(blocks.const('Eq', blocks.ONE), blocks.NAT,
                                            blocks.const('myHidden'), blocks.const('Nat.zero')),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.NAT, blocks.const('Nat.zero')))
    yield 'opaque non-builtin def alias still refuses', declared_records(d), 'rejected', 'does not reduce to constructor'
    # Opaque String.ofList / Char.ofNat: matching character codes accept, distinct codes refuse,
    # and Unit-eta on String or Char or a discarding def String.ofList still accept.
    for tag, code, verdict, reason in (
            ('opaque String.ofList matching char', 97, 'accepted', 'checked'),
            ('opaque String.ofList differing char', 98, 'rejected', 'different natural numbers')):
        d = blocks.Library().need('Nat', 'List', 'Eq')
        d.define('Char', blocks.TYPE, blocks.NAT)
        d.opaque('Char.ofNat', blocks.arrow(blocks.NAT, blocks.const('Char')), blocks.fun(blocks.NAT, body=lambda x: x))
        chars = blocks.call(blocks.const('List', blocks.ZERO), blocks.const('Char'))
        d.define('String', blocks.TYPE, chars)
        d.opaque('String.ofList', blocks.arrow(chars, blocks.const('String')), blocks.fun(chars, body=lambda cs: cs))
        rhs = blocks.call(blocks.const('String.ofList'),
                          blocks.call(blocks.const('List.cons', blocks.ZERO), blocks.const('Char'),
                                      blocks.call(blocks.const('Char.ofNat'), blocks.numeral(code)),
                                      blocks.call(blocks.const('List.nil', blocks.ZERO), blocks.const('Char'))))
        d.theorem('strEq', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('String'), ('str', 'a'), rhs),
                  blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('String'), ('str', 'a')))
        yield tag, d.encode(), verdict, reason
    for unit_target in ('String', 'Char'):
        d = blocks.Library().need('Nat', 'List', 'Eq')
        d.family('Unit', blocks.TYPE, [('mk', [])])
        d.define('Char', blocks.TYPE, blocks.const('Unit') if unit_target == 'Char' else blocks.NAT)
        d.opaque('Char.ofNat', blocks.arrow(blocks.NAT, blocks.const('Char')),
                 blocks.fun(blocks.NAT, body=lambda x: blocks.const('Unit.mk') if unit_target == 'Char' else x))
        chars = blocks.call(blocks.const('List', blocks.ZERO), blocks.const('Char'))
        d.define('String', blocks.TYPE, blocks.const('Unit') if unit_target == 'String' else chars)
        d.opaque('String.ofList', blocks.arrow(chars, blocks.const('String')),
                 blocks.fun(chars, body=lambda cs: blocks.const('Unit.mk') if unit_target == 'String' else cs))
        rhs = blocks.call(blocks.const('String.ofList'),
                          blocks.call(blocks.const('List.cons', blocks.ZERO), blocks.const('Char'),
                                      blocks.call(blocks.const('Char.ofNat'), blocks.numeral(98)),
                                      blocks.call(blocks.const('List.nil', blocks.ZERO), blocks.const('Char'))))
        d.theorem('strUnit', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('String'), ('str', 'a'), rhs),
                  blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('String'), ('str', 'a')))
        yield f'opaque String.ofList with {unit_target} as Unit', d.encode(), 'accepted', 'checked'
    d = blocks.Library().need('Nat', 'List', 'Eq')
    d.define('Char', blocks.TYPE, blocks.NAT)
    d.opaque('Char.ofNat', blocks.arrow(blocks.NAT, blocks.const('Char')), blocks.fun(blocks.NAT, body=lambda x: x))
    chars = blocks.call(blocks.const('List', blocks.ZERO), blocks.const('Char'))
    d.define('String', blocks.TYPE, chars)
    d.define('String.ofList', blocks.arrow(chars, blocks.const('String')),
             blocks.fun(chars, body=lambda _: blocks.call(blocks.const('List.nil', blocks.ZERO), blocks.const('Char'))))
    rhs = blocks.call(blocks.const('String.ofList'),
                      blocks.call(blocks.const('List.cons', blocks.ZERO), blocks.const('Char'),
                                  blocks.call(blocks.const('Char.ofNat'), blocks.numeral(98)),
                                  blocks.call(blocks.const('List.nil', blocks.ZERO), blocks.const('Char'))))
    d.theorem('strConst', blocks.call(blocks.const('Eq', blocks.ONE), blocks.const('String'), ('str', 'a'), rhs),
              blocks.call(blocks.const('Eq.refl', blocks.ONE), blocks.const('String'), ('str', 'a')))
    yield 'def String.ofList ignoring its argument', d.encode(), 'accepted', 'checked'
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
    # An array of bytes belongs to the newer format.
    b = workloads.NDJSONBuilder()
    b.add_def('P', b.sort(b.lsucc(0)), b.sort(0))
    yield 'a byte array in the older format', encode([*map(json.loads, b.lines), dict(ie=b.next_e, byteArrayVal='00')]), (
        'declined'), 'byte array literal'
    # Two chains f 0 (f 0 ... n) of any function f, with different numbers at their ends.
    for depth, partial in (1, True), (3, False), (3, True):
        b = Counting()

        def chain(f, x):
            for _ in range(depth):
                x = b.call(f, b.zero, x) if partial else b.call(f, x)
            return x

        b.claim((b.binary if partial else b.unary,), b.nat, lambda f: chain(f, b.zero), lambda f: chain(f, b.lit(1)))
        yield f'the ends of two chains of {depth} calls', b.encode(), 'rejected', 'different natural numbers'


def variable_cases():
    """Variables of one type stay different ones, below eta, let and a substitution."""
    A, c, d, g, h = map(blocks.const, 'Acdgh')
    fun, call, let = blocks.fun, blocks.call, blocks.let
    unary, heads, bodies = blocks.arrow(A, A), 'different neutral heads', 'different local variables'
    f = blocks.arrow(unary, A, unary)
    two = blocks.arrow(A, A, A)
    record = blocks.const('Pair')
    first = lambda pair: blocks.project('Pair', 0, pair)
    equations = [
        ('eta below a variable of the same type', two, fun(A, body=lambda x: call(h, x)), [
            (fun(A, A, body=lambda x, y: call(h, x, y)), None),
            (fun(A, A, body=lambda x, y: call(h, y, y)), bodies),
            (fun(A, A, body=lambda x, y: call(h, y, x)), bodies),
            (fun(A, A, body=lambda x, y: call(h, x, x)), bodies)]),
        ('eta of a function beside a variable', f, fun(unary, A, body=lambda f, x: f), [
            (fun(unary, A, A, body=lambda f, x, y: call(f, y)), None),
            (fun(unary, A, A, body=lambda f, x, y: call(f, x)), bodies)]),
        ('let below a variable of the same type', unary, fun(A, body=lambda x: let(A, c, lambda y: call(h, x, y))), [
            (fun(A, body=lambda x: call(h, x, c)), None),
            (fun(A, body=lambda x: call(h, c, c)), heads),
            (fun(A, body=lambda x: call(h, x, x)), heads)]),
        ('variable below a let of the same type', unary, let(A, c, lambda x: fun(A, body=lambda y: call(h, x, y))), [
            (fun(A, body=lambda y: call(h, c, y)), None),
            (fun(A, body=lambda y: call(h, y, y)), heads),
            (fun(A, body=lambda y: call(h, d, y)), 'different axiom constants')]),
        ('two lets of one type', A, call(h, let(A, c, lambda x: x), let(A, d, lambda x: x)), [
            (call(h, c, d), None),
            (call(h, c, c), 'different axiom constants'),
            (call(h, d, d), 'different axiom constants')]),
        ('one open part below two binders', unary, fun(A, body=lambda x: call(h, call(g, x), call(fun(A, body=lambda y: call(g, y)), c))), [
            (fun(A, body=lambda x: call(h, call(g, x), call(g, c))), None),
            (fun(A, body=lambda x: call(h, call(g, x), call(g, x))), heads),
            (fun(A, body=lambda x: call(h, call(g, c), call(g, c))), heads)]),
        ('field of a variable', blocks.arrow(record, A, A), fun(record, A, body=lambda p, x: first(p)), [
            (fun(record, A, body=lambda p, x: call(fun(A, body=lambda y: y), first(p))), None),
            (fun(record, A, body=lambda p, x: x), heads),
            (fun(record, A, body=lambda p, x: c), heads)]),
    ]
    for name, ty, left, answers in equations:
        for number, (right, reason) in enumerate(answers):
            doc = blocks.Library().need('Eq')
            for axiom, its in (('A', blocks.TYPE), ('c', A), ('d', A), ('g', unary), ('h', two)):
                doc.axiom(axiom, its)
            doc.family('Pair', blocks.TYPE, [('Pair.mk', (A, A))])
            doc.theorem('test', call(blocks.const('Eq', blocks.ONE), ty, left, right),
                        call(blocks.const('Eq.refl', blocks.ONE), ty, right))
            yield f'{name}, {number}', doc.encode(), 'rejected' if reason else 'accepted', reason or 'checked'


def neutral_type_cases():
    """A type that no computation can change is no sort, no function type and no inductive type."""
    A, c = blocks.const('A'), blocks.const('c')
    every, fun, call = blocks.every, blocks.fun, blocks.call
    neutral = {
        'a parameter': ((blocks.TYPE,), lambda t: t),
        'a parameter with an argument': ((blocks.arrow(A, blocks.TYPE),), lambda p: call(p, c)),
        'an axiom with an argument': ((), lambda: call(blocks.const('P'), c)),
        'a field of a parameter': ((blocks.const('Box'),), lambda r: blocks.project('Box', 0, r)),
    }
    others = {
        'a sort': (blocks.TYPE, A),
        'a function type': (blocks.arrow(A, A), fun(A, body=lambda x: x)),
        'an inductive type': (blocks.const('Pair'), call(blocks.const('Pair.mk'), c, c)),
    }

    def below(binder, context, body):
        return binder(*context, body=body) if context else body()

    for (one, (context, stuck)), (other, (kind, value)) in itertools.product(neutral.items(), others.items()):
        for given in (True, False):
            doc = blocks.Library()
            doc.axiom('A', blocks.TYPE)
            doc.axiom('c', A)
            doc.axiom('P', blocks.arrow(A, blocks.TYPE))
            doc.family('Pair', blocks.TYPE, [('mk', (A, A))])
            doc.family('Box', blocks.sort(blocks.up(blocks.ONE)), [('mk', (blocks.TYPE,))])
            if given:
                doc.define('test', below(every, context, stuck), below(fun, context, lambda *_: value))
            else:
                doc.define('test', below(every, context, lambda *xs: every(stuck(*xs), body=lambda h: kind)),
                           below(fun, context, lambda *xs: fun(stuck(*xs), body=lambda h: h)))
            yield (f'{other} where {one} is wanted' if given else f'{one} where {other} is wanted'), doc.encode()


def quotient_element_cases():
    """An element of a quotient that no computation can change is no Quot.mk. A proof is, by irrelevance."""
    A, r, c, d = map(blocks.const, 'Arcd')
    every, fun, call, arrow = blocks.every, blocks.fun, blocks.call, blocks.arrow
    for level, base, name in ((blocks.ONE, blocks.TYPE, 'data'), (blocks.ZERO, blocks.PROP, 'proofs')):
        quotient = call(blocks.const('Quot', level), A, r)
        made = [call(blocks.const('Quot.mk', level), A, r, x) for x in (c, d, call(fun(A, body=lambda x: x), c))]
        elements = {
            'a parameter': ((quotient,), lambda s: s),
            'the value of a parameter': ((arrow(A, quotient),), lambda f: call(f, c)),
            'a field of a parameter': ((blocks.const('Box'),), lambda b: blocks.project('Box', 0, b)),
            'an axiom': ((), lambda: blocks.const('q')),
            'an axiom with an argument': ((), lambda: call(blocks.const('p'), c)),
            'another element': ((), lambda: made[1]),
            'the same element': ((), lambda: made[2]),
        }
        for (label, (context, element)), swapped in itertools.product(elements.items(), (False, True)):
            doc = blocks.Library().need('Quot')
            doc.axiom('A', base)
            doc.axiom('r', arrow(A, A, blocks.PROP))
            doc.axiom('c', A)
            doc.axiom('d', A)
            doc.axiom('q', quotient)
            doc.axiom('p', arrow(A, quotient))
            doc.family('Box', base, [('mk', (quotient,))])

            def equation(*xs):
                sides = (made[0], element(*xs)) if swapped else (element(*xs), made[0])
                return call(blocks.const('Eq', level), quotient, *sides)

            def proof(*_):
                return call(blocks.const('Eq.refl', level), quotient, made[0])

            doc.theorem('test', every(*context, body=equation) if context else equation(),
                        fun(*context, body=proof) if context else proof())
            good = name == 'proofs' or label == 'the same element'
            yield f'{label} and Quot.mk of {name}' + ', swapped' * swapped, doc.encode(), good


def eta_opaque_nat_cases():
    """Eta expansion of a neutral function must follow body diagnosis, not refuse undecided stock builtins."""
    nat, succ = blocks.NAT, blocks.const('Nat.succ')
    eq1, refl1 = blocks.const('Eq', blocks.ONE), blocks.const('Eq.refl', blocks.ONE)
    nat_rec = blocks.const('Nat.rec', blocks.ONE)
    every, fun, call, arrow = blocks.every, blocks.fun, blocks.call, blocks.arrow

    def add_nat_add(doc, opaque):
        body = fun(nat, nat, body=lambda x, y: (
            x if opaque else call(nat_rec, fun(nat, body=lambda _: nat), x,
                                  fun(nat, nat, body=lambda _, r: call(succ, r)), y)))
        if opaque:
            doc.opaque('Nat.add', arrow(nat, nat, nat), body)
        else:
            doc.define('Nat.add', arrow(nat, nat, nat), body)

    for label, opaque, rhs_n, verdict, reason in (
        ('eta with defined Nat.add 1 1 = 2', False, 2, 'accepted', ''),
        ('eta with opaque Nat.add 1 1 = 2', True, 2, 'declined', 'value typing'),
        ('eta with opaque Nat.add 1 1 = 3', True, 3, 'rejected', 'opaque natural operation disagrees with numeral'),
    ):
        for swapped in (False, True):
            doc = blocks.Library().need('Nat', 'Eq')
            add_nat_add(doc, opaque)

            def sides(f):
                lam_side = fun(nat, body=lambda u: call(f, call(blocks.const('Nat.add'), blocks.numeral(1), blocks.numeral(1)), u))
                neu_side = call(f, blocks.numeral(rhs_n))
                return (neu_side, lam_side) if swapped else (lam_side, neu_side)

            doc.theorem('test',
                        every(arrow(nat, nat, nat), body=lambda f: call(eq1, arrow(nat, nat), *sides(f))),
                        fun(arrow(nat, nat, nat), body=lambda f: call(refl1, arrow(nat, nat), call(f, blocks.numeral(rhs_n)))))
            yield label + (', swapped' if swapped else ''), doc.encode(), verdict, reason

    # Alias domain under eta: expansion enters bodies below domain(wide), not domain(a).
    doc = blocks.Library().need('Nat', 'Eq')
    doc.define('MyNat', blocks.TYPE, nat)
    doc.theorem('test',
                every(arrow(nat, nat), body=lambda f: call(eq1, arrow(nat, nat),
                                                           fun(blocks.const('MyNat'), body=lambda _: blocks.numeral(0)), f)),
                fun(arrow(nat, nat), body=lambda f: call(refl1, arrow(nat, nat), f)))
    yield 'eta with aliased lambda domain', doc.encode(), 'rejected', ''


def undefined_operation_cases():
    """Official Lean computes Nat.mul by its name, also where a document gives it no definition. Whatever waits for it is open here."""
    nat, succ, A, pair = blocks.NAT, blocks.const('Nat.succ'), blocks.const('A'), blocks.const('Pair')
    every, fun, call, arrow, number = blocks.every, blocks.fun, blocks.call, blocks.arrow, blocks.numeral
    context = (arrow(nat, nat), arrow(nat, blocks.TYPE), arrow(nat, nat, nat), A)

    def recursion(n, zero, step, result=nat):
        return call(blocks.const('Nat.rec', blocks.ONE), fun(nat, body=lambda _: result), zero, fun(nat, result, body=step), n)

    def made(x, a):
        return call(blocks.const('Pair.mk'), x, a)

    places = {
        'alone': (nat, lambda x, *_: x),
        'as an argument': (nat, lambda x, f, F, g, a: call(f, x)),
        'as the first argument': (nat, lambda x, f, F, g, a: call(g, x, number(0))),
        'in a successor': (nat, lambda x, *_: call(succ, x)),
        'in a record': (pair, lambda x, f, F, g, a: made(x, a)),
        'as a field': (nat, lambda x, f, F, g, a: blocks.project('Pair', 0, made(x, a))),
        'in a function': (arrow(nat, nat), lambda x, f, F, g, a: call(g, x)),
        'below a binder': (arrow(nat, nat), lambda x, f, F, g, a: fun(nat, body=lambda u: call(g, x, u))),
        'in a type': (blocks.TYPE, lambda x, f, F, g, a: call(F, x)),
        'as a selector': (nat, lambda x, *_: recursion(x, number(0), lambda n, _: n)),
        'as a selector of a call': (nat, lambda x, f, F, g, a: recursion(x, number(7), lambda n, _: call(f, n))),
        'as the length of a recursion': (nat, lambda x, *_: recursion(x, number(5), lambda _, z: call(succ, z))),
        'below a field of a recursion': (nat, lambda x, f, F, g, a: blocks.project('Pair', 0, recursion(
            x, made(number(0), a), lambda n, _: made(n, a), pair))),
    }
    for kind, (place, (ty, put)), right in itertools.product(('opaque', 'axiom'), places.items(), (True, False)):
        doc = blocks.Library().need('Nat', 'Eq')
        doc.axiom('A', blocks.TYPE)
        doc.family('Pair', blocks.TYPE, [('mk', (nat, A))])
        if kind == 'axiom':
            doc.axiom('Nat.mul', arrow(nat, nat, nat))
        else:
            doc.opaque('Nat.mul', arrow(nat, nat, nat), fun(nat, nat, body=lambda x, _: x))
        product, answer = call(blocks.const('Nat.mul'), number(2), number(3)), number(6 if right else 7)
        level = blocks.up(blocks.ONE) if ty == blocks.TYPE else blocks.ONE
        doc.theorem('test',
                    every(*context, body=lambda *xs: call(blocks.const('Eq', level), ty, put(product, *xs), put(answer, *xs))),
                    fun(*context, body=lambda *xs: call(blocks.const('Eq.refl', level), ty, put(answer, *xs))))
        yield f'2 * 3 without a definition ({kind}) {place}, {"right" if right else "wrong"}', doc.encode(), right


def waiting_for_proof_cases(*, mixed=False):
    """f x h computes with the constructor of h and waits for a variable. Two such calls agree by congruence, whatever the proofs.

    Their values need not agree: with h a variable there is none. So the arguments of a common function are compared as they stand.
    Since 4.37 no proof computes unless it is written as a constructor, so there the call and its value differ."""
    every, fun, call, arrow, const, prop = blocks.every, blocks.fun, blocks.call, blocks.arrow, blocks.const, blocks.PROP
    a, t, acc, data = const('A'), const('T'), const('Acc'), blocks.ONE

    def related(y, x):
        return call(const('R'), y, x)

    def smaller(x, result):
        return every(a, lambda y: related(y, x), body=result)

    def access(level, result, step, x, h):
        return call(const('Acc.rec', level), fun(a, lambda x: call(acc, x), body=lambda x, _: result(x)), step, x, h)

    def step(result, body):
        return fun(a, lambda x: smaller(x, lambda y, _: call(acc, y)), lambda x, _: smaller(x, lambda y, _: result(y)), body=body)

    def shown(x, h):
        return call(const('Acc.intro'), x, fun(a, lambda y: related(y, x), body=lambda y, r: call(const('inverse'), x, y, h, r)))

    def f(x, h):
        return call(const('f'), x, h)

    def library():
        doc = blocks.Library().need('Eq')
        for name, ty in (('A', blocks.TYPE), ('T', blocks.TYPE), ('R', arrow(a, a, prop)), ('F', arrow(t, blocks.TYPE))):
            doc.axiom(name, ty)
        doc.family('Acc', prop, [('intro', [a, lambda x: smaller(x, lambda y, _: call(acc, y))], lambda x, _: [x])], indices=[a])
        doc.axiom('step', every(a, lambda x: smaller(x, lambda *_: t), body=lambda *_: t))
        doc.theorem('inverse', every(a, a, lambda x, _: call(acc, x), lambda x, y, _: related(y, x), body=lambda x, y, *_: call(acc, y)),
                    fun(a, a, lambda x, _: call(acc, x), body=lambda x, y, h: access(
                        blocks.ZERO, lambda x: arrow(related(y, x), call(acc, y)), step(
                            lambda x: arrow(related(y, x), call(acc, y)), lambda x, below, _: call(below, y)), x, h)))
        same = every(a, lambda x: call(acc, x), body=lambda x, _: call(acc, x))
        doc.theorem('shown', same, fun(a, lambda x: call(acc, x), body=shown))
        doc.define('seen', same, fun(a, lambda x: call(acc, x), body=shown))
        doc.define('f', every(a, lambda x: call(acc, x), body=lambda *_: t), fun(a, lambda x: call(acc, x), body=lambda x, h: access(
            data, lambda _: t, step(lambda _: t, lambda x, _, values: call(const('step'), x, values)), x, h)))
        return doc

    def value(x, h):
        return call(const('step'), x, fun(a, lambda y: related(y, x), body=lambda y, r: f(y, call(const('inverse'), x, y, h, r))))

    # Over x y : A, h i : Acc x, j : Acc y and u : T, with the answer.
    pairs = {
        'a proof and its constructor': (lambda x, y, h, i, j, u: (f(x, h), f(x, call(const('shown'), x, h))), True),
        'a proof and its definition': (lambda x, y, h, i, j, u: (f(x, call(const('seen'), x, h)), f(x, i)), True),
        'two proofs': (lambda x, y, h, i, j, u: (f(x, h), f(x, i)), True),
        'two constructors': (lambda x, y, h, i, j, u: (f(x, call(const('shown'), x, h)), f(x, call(const('seen'), x, i))), True),
        'a constructor and its value': (lambda x, y, h, i, j, u: (f(x, call(const('shown'), x, h)), value(x, h)), True),
        'two elements': (lambda x, y, h, i, j, u: (f(x, h), f(y, j)), False),
        'two elements with constructors': (lambda x, y, h, i, j, u: (f(x, call(const('shown'), x, h)), f(y, call(const('shown'), y, j))), False),
        'a call and a variable': (lambda x, y, h, i, j, u: (f(x, h), u), False),
    }

    if mixed:
        # Expose just one proof. Vary the data index and, independently,
        # the proof at the same index, keeping the surrounding call.
        def exposed(x, h):
            return f(x, call(const('shown'), x, h))

        pairs = {
            'two elements, right exposed': (lambda x, y, h, i, j, u: (f(x, h), exposed(y, j)), False),
            'two elements, left exposed': (lambda x, y, h, i, j, u: (exposed(x, h), f(y, j)), False),
            'one proof, right exposed': (lambda x, y, h, i, j, u: (f(x, h), exposed(x, h)), True),
            'one proof, left exposed': (lambda x, y, h, i, j, u: (exposed(x, h), f(x, h)), True),
            'two proofs, right exposed': (lambda x, y, h, i, j, u: (f(x, h), exposed(x, i)), True),
            'two proofs, left exposed': (lambda x, y, h, i, j, u: (exposed(x, h), f(x, i)), True),
        }

    # The place of the call, below variables g : T -> T, k : T -> T -> T and D : T -> Type.
    places = {
        'alone': (t, lambda v, g, k, D: v), 'as an argument': (t, lambda v, g, k, D: call(g, v)),
        'as an argument, twice': (t, lambda v, g, k, D: call(g, call(g, v))), 'as the first argument': (t, lambda v, g, k, D: call(k, v, call(g, v))),
        'as the last argument': (t, lambda v, g, k, D: call(k, call(g, v), v)), 'in a function': (arrow(t, t), lambda v, g, k, D: call(k, v)),
        'below a binder': (arrow(t, t), lambda v, g, k, D: fun(t, body=lambda z: call(k, z, v))),
        'in a type': (blocks.TYPE, lambda v, g, k, D: call(D, v)), 'in a domain': (blocks.TYPE, lambda v, g, k, D: arrow(call(D, call(g, v)), t)),
        'in a declared type': (blocks.TYPE, lambda v, g, k, D: call(const('F'), v)),
    }
    context = (a, a, lambda x, _: call(acc, x), lambda x, *_: call(acc, x), lambda x, y, *_: call(acc, y), t,
               arrow(t, t), arrow(t, t, t), arrow(t, blocks.TYPE))
    for (what, (pair, good)), (place, (ty, put)) in itertools.product(pairs.items(), places.items()):
        def side(i, xs):
            return put(pair(*xs[:6])[i], *xs[6:9])

        def editions(label, doc):
            yield label, doc.encode(), good
            header, *body = doc.lines
            header = json.loads(header)
            header['meta']['lean']['version'] = '4.37.1'
            yield label + ' in 4.37', encode([header, *map(json.loads, body)]), good and what != 'a constructor and its value'

        doc, level = library(), blocks.up(data) if ty == blocks.TYPE else data
        doc.theorem('test', every(*context, body=lambda *xs: call(const('Eq', level), ty, side(0, xs), side(1, xs))),
                    fun(*context, body=lambda *xs: call(const('Eq.refl', level), ty, side(0, xs))))
        yield from editions(f'{what} {place}', doc)
        if ty == blocks.TYPE:
            doc = library()
            doc.define('test', every(*context, lambda *xs: side(0, xs), body=lambda *xs: side(1, xs)),
                       fun(*context, lambda *xs: side(0, xs), body=lambda *xs: xs[-1]))
            yield from editions(f'{what} {place}, given', doc)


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


def turned(data):
    """The same records with the fields of each in the opposite order."""
    def turn(x):
        return {k: turn(v) for k, v in reversed(x.items())} if isinstance(x, dict) else (
            [turn(v) for v in x] if isinstance(x, list) else x)

    return encode(turn(json.loads(row)) for row in data.splitlines())


def spellings(data):
    """The same records with other spaces, another order of fields and escaped names."""
    rows = [json.loads(row) for row in data.splitlines()]
    yield 'spaces', b''.join(json.dumps(row).encode() + b'\n' for row in rows)
    yield 'tabs', b''.join(json.dumps(row, separators=('\t,\t', '\t:\t')).encode() + b'\t\n' for row in rows)
    yield 'returns', b''.join(json.dumps(row, separators=(',\r', '\r:\r')).encode() + b'\r\n' for row in rows)
    yield 'negative zero', b''.join(re.sub(rb':0([,}])', rb':-0\1', json.dumps(row, separators=(',', ':')).encode()) + b'\n' for row in rows)

    yield 'order', turned(data)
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


def spelled(**names):
    """An empty document in which these names have other components. Without components it is the anonymous name."""
    d = blocks.Library()
    for name, components in names.items():
        at = 0
        for part in components:
            d._emit({'in': d.next_n, **({'str': {'pre': at, 'str': part}} if isinstance(part, str) else {'num': {'i': part, 'pre': at}})})
            at, d.next_n = d.next_n, d.next_n + 1
        d.names[name] = at
    return d


def in_codes(data, name):
    """The document, and if the name ends with a string once more with an escape for each character of its last entry."""
    yield data
    if name and isinstance(name[-1], str) and name[-1]:
        text = json.dumps(name[-1]).encode()
        at = data.rindex(b'"str":' + text) + 6
        yield data[:at] + b'"' + b''.join(b'\\u%04X' % ord(c) for c in name[-1]) + b'"' + data[at + len(text):]


ALIKE = [(('a', 'b'), ('a.b',)), (('a', 1), ('a', '1')), (('a',), ('\N{LEFT-POINTING DOUBLE ANGLE QUOTATION MARK}a'
         '\N{RIGHT-POINTING DOUBLE ANGLE QUOTATION MARK}',)), (('a',), ('a', '')), ((1,), (2,)), (('a',), ('A',)),
         (('\u00e9',), ('e\u0301',)), (('a',), ('a\0b',)), (('a\0b',), ('a\0c',)), ((0,), ()), (('',), ()), (('[anonymous]',), ()),
         ((1,), (2**64 + 1,)), ((2**63,), (2**63 - 1,)), ((2**64,), (str(2**64),))]


def name_cases(alike=ALIKE):
    """A constant or a level parameter is known by its whole name, and not by one that looks like it."""
    def document(first, second, levels, both=False):
        d = spelled(first=first, second=second)
        at = blocks.param('second')
        if levels:
            d.define('user', blocks.sort(blocks.up(at)), blocks.sort(at), ['first', 'second'][:1 + both])
        else:
            d.define('first', blocks.TYPE, blocks.PROP)
            d.define('second' if both else 'user', blocks.TYPE, blocks.const('first' if both else 'second'))
        return d.encode()

    for levels in False, True:
        what = 'level' if levels else 'constant'
        for one, other in alike:
            for name, use in (one, other), (other, one):
                yield f'{what} {use} for {name}', document(name, use, levels), False
                yield f'{what} {use} beside {name}', document(name, use, levels, both=True), True
        for name in sorted({name for pair in alike for name in pair}, key=str):
            for both in False, True:
                for i, data in enumerate(in_codes(document(name, name, levels, both), name)):
                    yield f'{what} {name}' + ', then in codes' * i + ' twice' * both, data, not both


def component_cases():
    """A number in a name is written in decimal digits, without a sign, a fraction, an exponent or a zero before them."""
    d = spelled(one=(5,), again=(5,))
    d.define('one', blocks.TYPE, blocks.PROP)
    d.define('user', blocks.TYPE, blocks.const('again'))
    for data in d.encode(), turned(d.encode()):
        for part in b'5', b'0', b'-0', b'9223372036854775808', b'1' + b'0' * 400:
            yield f'the component {part}', re.sub(rb'"i": ?5', b'"i":' + part, data), True
        for part in b'5e0', b'5.0', b'05', b'00', b'+5', b'-5', b'-9223372036854775809', b'0x5', b'"5"', b'null', b'true', b'[5]', b'':
            yield f'the component {part}', re.sub(rb'"i": ?5', b'"i":' + part, data), False


def level_name_cases():
    """The anonymous name for a level parameter does not make it the constant in a level."""
    v, one, up, sort = blocks.V, blocks.ONE, blocks.up, blocks.sort
    levels = [one, v, up(v), up(up(v)), ('max', one, v), ('max', one, blocks.U), ('max', blocks.U, v), ('imax', v, one),
              ('imax', one, v), ('imax', blocks.U, v)]
    grid = [dict(u=i, v=j) for i in range(6) for j in range(6)]

    def equal(d, name, a, b):
        d.define(name, sort(up(a)), sort(b), ['u', 'v'])

    def most(d, name, a, b):
        """A field in Sort (a+1) of a type in Sort (b+1)."""
        d.family(name, sort(up(b)), [('mk', [sort(a)])], levels=['u', 'v'])

    for name in (), ('v',):
        right = spelled(v=name)
        for i, (a, b) in enumerate(itertools.product(levels, repeat=2)):
            x, y = ([blocks.value(level, at) for at in grid] for level in (a, b))
            for sign, holds, state in ('=', x == y, equal), ('<=', all(map(int.__le__, x, y)), most):
                if holds:
                    state(right, f'{sign}{i}', a, b)
                else:
                    wrong = spelled(v=name)
                    state(wrong, 'test', a, b)
                    yield f'level {a} {sign} {b}, v is {name}', wrong.encode(), False
        yield f'levels, v is {name}', right.encode(), True
        # A recursor has a level of its own before those of the type.
        params, pair = (sort(blocks.U), sort(v)), blocks.const('Pair', blocks.U, v)
        for own in blocks.U, v:
            d = spelled(v=name)
            d.family('Pair', sort(('max', one, ('max', blocks.U, v))), [('mk', [lambda a, b: a, lambda a, b, _: b])],
                     params, levels=['u', 'v'])
            d.define('first', blocks.every(*params, lambda a, b: blocks.call(pair, a, b), body=lambda a, b, x: a),
                     blocks.fun(*params, lambda a, b: blocks.call(pair, a, b), body=lambda a, b, x: blocks.call(
                         blocks.const('Pair.rec', own, blocks.U, v), a, b, blocks.fun(blocks.call(pair, a, b), body=lambda _: a),
                         blocks.fun(a, b, body=lambda y, _: y), x)), ['u', 'v'])
            yield f'first part of a pair at the level {own}, v is {name}', d.encode(), own == blocks.U


def level_lists():
    """A declaration has a level parameter once, and what is unsafe or partial is no part of the logic. All records of a
    block have the names of its first type. A recursor into every sort has one more in front, u or the first of u_1, u_2
    and so on that is free. With each document come the verdict, a part of the reason and the declaration that is refused."""
    twice, aside = 'duplicate universe parameter', 'unsafe or partial declaration'

    def marked(data, how):
        return re.sub(rb'"isUnsafe": ?false', b'"isUnsafe":true', data) if how == 'unsafe' and b'isUnsafe' in data else (
            re.sub(rb'"safety": ?"safe"', b'"safety":"%s"' % how.encode(), data))

    for kind in 'axiom', 'def', 'thm', 'opaque':
        for levels in ['u', 'v'], ['u', 'u'], ['u', 'again'], ['v', 'u', 'v']:
            d = spelled(u=('u',), again=('u',))
            ty = blocks.every(blocks.PROP, body=lambda p: blocks.arrow(p, p))
            d.declare(kind, 'x', ty, None if kind == 'axiom' else blocks.fun(blocks.PROP, body=lambda p: blocks.fun(p, body=lambda h: h)),
                      levels, **{'def': dict(safety='safe', hints={'regular': 1}), 'thm': {}}.get(kind, dict(isUnsafe=False)))
            good = levels == ['u', 'v']
            yield f'{kind} with the levels {levels}', d.encode(), 'accepted' if good else 'rejected', '' if good else twice, 'x'
            for how in {'def': ('unsafe', 'partial'), 'thm': ()}.get(kind, ('unsafe',)):
                yield f'{how} {kind} with the levels {levels}', marked(d.encode(), how), 'declined', aside, 'x'

    def block(levels=('u',), change=None, w=('w',)):
        d = spelled(w=w)
        a, b = (blocks.const(name, *map(blocks.param, levels)) for name in 'AB')
        d.inductive([('A', blocks.TYPE, [('A.mk', blocks.arrow(b, a))]), ('B', blocks.TYPE, [('B.mk', blocks.arrow(a, b))])],
                    0, levels, change)
        return d.encode()

    for levels in (), ('u',), ('v',), ('u', 'u_1'), ('u_1',), ('u_1', 'u'):
        yield f'two types with the levels {levels}', block(levels), 'accepted', '', None
    for part, i in itertools.product(('types', 'ctors', 'recs'), (0, 1)):
        name = 'AB'[i] + {'types': '', 'ctors': '.mk', 'recs': '.rec'}[part]

        def again(record):
            record[part][i]['levelParams'] = [*record[part][i]['levelParams'], 'u']

        def renamed(record, old='u'):
            row, new = record[part][i], {old: blocks.param('w')}
            row['levelParams'] = ['w' if u == old else u for u in row['levelParams']]
            row['type'] = blocks.at_levels(row['type'], new)
            if part == 'recs':
                row['rules'] = [(c, n, blocks.at_levels(value, new)) for c, n, value in row['rules']]

        yield f'{name} with a level twice', block(change=again), 'rejected', twice, name
        yield f'unsafe {name} with a level twice', marked(block(change=again), 'unsafe'), 'declined', aside, 'A'
        for w in ('w',), ():
            yield f'{name} with the level {w} for u', block(change=renamed, w=w), 'rejected', '', 'A'
            if part == 'recs':
                yield f'{name} into the sorts of {w}', block(change=lambda r: renamed(r, 'u_1'), w=w), 'rejected', '', 'A'
    for own, w, name in ('u', ('u_1',), 'A'), ('u', (), 'A'), ('u_1', ('u_2',), 'A'), ('u_1', ('u',), 'A.rec'):
        def other(record):
            for row in record['recs']:
                row['levelParams'] = ['w' if u == own else u for u in row['levelParams']]
                row['type'] = blocks.at_levels(row['type'], {own: blocks.param('w')})
                row['rules'] = [(c, n, blocks.at_levels(value, {own: blocks.param('w')})) for c, n, value in row['rules']]
        yield f'both recursors with {w} for {own}', block(() if own == 'u' else ('u',), other, w), 'rejected', (
            twice if name == 'A.rec' else ''), name
    for name in 'Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind':
        d = blocks.Library().need('Eq')
        quotient_package(d, False)
        rows = list(map(json.loads, d.encode().splitlines()))
        for row in rows:
            if row.get('quot', {}).get('name') == d.name(name):
                row['quot']['levelParams'] = row['quot']['levelParams'][:1] * 2
        yield f'{name} with a level twice', encode(rows), 'rejected', twice, name


def proof_name_cases():
    """A theorem is checked whatever its name is, also if nothing uses it. A proof that a later type needs is found by it."""
    names = (), ('n', 1), ('n', 2**64 + 1), ('n\0',), ('n',), ('w',)
    for one, other in itertools.permutations(names, 2):
        for good, used in itertools.product((True, False), ('one', 'other')):
            d = spelled(one=one, other=other).need('True', 'False')
            claim = blocks.TRUE if good else blocks.FALSE
            d.theorem('one', claim, blocks.const('True.intro'))
            d.theorem('other', blocks.TRUE, blocks.const('True.intro'))
            d.theorem('user', claim if used == 'one' else blocks.TRUE, blocks.const(used))
            yield f'proof of {one} beside {other}, used is the {used}', d.encode(), good
    P, W, A, B, a, c, f = map(blocks.const, 'PWABacf')
    call, fun, arrow = blocks.call, blocks.fun, blocks.arrow
    for name, good in itertools.product(names, (True, False)):
        d = spelled(w=name, again=name)
        for x, ty in ('P', blocks.PROP), ('A', blocks.TYPE), ('a', A), ('c', A), ('B', arrow(A, blocks.TYPE)):
            d.axiom(x, ty)
        d.axiom('b', call(B, a if good else c))
        d.family('W', blocks.PROP, [('mk', [arrow(P, W)])])
        d.axiom('f', arrow(P, W))
        d.theorem('w', W, call(blocks.const('W.mk'), f))
        chosen = call(blocks.const('W.rec', blocks.ONE), fun(W, body=lambda _: A), fun(arrow(P, W), arrow(P, A), body=lambda *_: a),
                      blocks.const('again'))
        d.define('d', call(B, chosen), blocks.const('b'))
        for i, data in enumerate(in_codes(d.encode(), name)):
            yield f'needed proof of {name}' + ', then in codes' * i, data, good


def anonymous_cases():
    """The anonymous name belongs to the declaration that has it, and to nothing that is not declared."""
    const, call, fun, arrow, nat, boolean = blocks.const, blocks.call, blocks.fun, blocks.arrow, blocks.NAT, blocks.BOOL
    lit = blocks.numeral

    def document(ty, value, claimed, *xs, need=('Nat',)):
        d = spelled(X=()).need(*need, 'Eq')
        d.define('X', ty, value)
        eq = [const(name, blocks.ONE) for name in ('Eq', 'Eq.refl')]
        result = boolean if claimed in (const('Bool.true'), const('Bool.false')) else nat
        d.theorem('use', call(eq[0], result, call(const('X'), *xs), claimed), call(eq[1], result, claimed))
        return d.encode()

    # After the right answer those of the operations that a kernel computes by themselves.
    for n in 40, 5, 0, 6, 2, 1, 3, 16, 8:
        yield f'an anonymous operation gives {n}', document(
            arrow(nat, nat, nat), fun(nat, nat, body=lambda *_: lit(40)), lit(n), lit(2), lit(3)), n == 40
    for n in 40, 1, 2, 4:
        yield f'an anonymous function gives {n}', document(
            arrow(nat, nat), fun(nat, body=lambda _: lit(40)), lit(n), lit(3)), n == 40
    for answer in 'true', 'false':
        yield f'an anonymous comparison gives {answer}', document(
            arrow(nat, nat, boolean), fun(nat, nat, body=lambda *_: const('Bool.true')), const(f'Bool.{answer}'), lit(3), lit(2),
            need=('Nat', 'Bool')), answer == 'true'
    for name in 'Nat', 'Bool', 'String', 'Char', 'Eq', 'Quot', 'Quot.mk':
        for good in True, False:
            d = spelled(X=())
            d.define('X', blocks.TYPE, blocks.PROP)
            d.define('use', blocks.TYPE, const('X' if good else name))
            yield f'{"the anonymous type" if good else name + ", which nothing declares,"} beside {name}', d.encode(), good
    # The type of a literal is the type with its name.
    for ty, literal in ('Nat', lit(1)), ('String', ('str', 'a')):
        d = spelled(X=()).need('Nat')
        d.family('X', blocks.TYPE, [('zero', []), ('succ', [const('X')])])
        d.define('use', const('X'), literal)
        yield f'a literal of the type {ty} in an anonymous one', d.encode(), False
    # A structure under a projection, a value that stays hidden, a constructor and a recursor.
    pair = call(const('X.mk'), lit(1), lit(2))
    for field, value in itertools.product((0, 1), (1, 2)):
        d = spelled(X=()).need('Nat', 'Eq')
        d.family('X', blocks.TYPE, [('mk', [nat, nat])])
        d.theorem('use', call(const('Eq', blocks.ONE), nat, blocks.project('X', field, pair), lit(value)),
                  call(const('Eq.refl', blocks.ONE), nat, lit(value)))
        yield f'field {field} of an anonymous structure is {value}', d.encode(), value == field + 1
    for kind in 'define', 'opaque':
        d = spelled(X=()).need('Nat', 'Eq')
        getattr(d, kind)('X', nat, lit(3))
        d.theorem('use', call(const('Eq', blocks.ONE), nat, const('X'), lit(3)), call(const('Eq.refl', blocks.ONE), nat, lit(3)))
        yield f'the anonymous name, made with {kind}, is 3', d.encode(), kind == 'define'
    for own, good in ('T.mk', True), ('T.rec', False):
        d = spelled(**{own: ()})
        d.family('T', blocks.TYPE, [('mk', [])])
        yield f'{own} has the anonymous name', d.encode(), good
        d.define('' if good else 'X', blocks.TYPE, blocks.PROP)
        yield f'{own} has the anonymous name, and so has another one' if good else f'{own} has it still', d.encode(), False


def nested_name_cases():
    """Lean keeps the names below _nested for the types that it makes. A type in a block cannot mention one, but can have one."""
    names = ('_nested',), ('_nested', 'x'), ('_nested', 0), ('_nested', '_nested'), ('x', '_nested'), (0, '_nested'), ('', '_nested'), (
        '_nested\0',), ('_Nested',)
    call, const, nested = blocks.call, blocks.const, blocks.const('List', blocks.ZERO)
    for name in names:
        kept = name[0] == '_nested'
        for field in (lambda x: x), (lambda x: blocks.arrow(x, blocks.PROP)), (lambda x: call(nested, x)):
            d = spelled(X=name).need('List')
            d.define('X', blocks.TYPE, blocks.PROP)
            d.family('T', blocks.TYPE, [('mk', [field(const('X'))])])
            yield f'a field {field(const("X"))}, X is {name}', d.encode(), not kept
        d = spelled(X=name)
        d.family('X', blocks.TYPE, [('mk', [])])
        yield f'a type {name} with a constructor', d.encode(), not kept
        d = spelled(**{'X': name, 'T.mk': (*name, 'mk'), 'D': (*name, 'D'), 'v': name})
        d.define('D', blocks.TYPE, blocks.PROP)
        d.family('X', blocks.TYPE, [])
        d.family('T', blocks.sort(blocks.up(blocks.V)), [('mk', [blocks.sort(blocks.V)])], levels=['v'])
        yield f'a definition, an empty type, a constructor and a level below {name}', d.encode(), True
    # Below the anonymous name such a name is the same as alone.
    for name in (), ('T',):
        for own in 'node', '_nested':
            d = spelled(**{'T': name, 'T.node': (*name, own)}).need('List')
            d.family('T', blocks.TYPE, [('node', [call(nested, const('T'))])])
            yield f'nested type {name} with the constructor {own}', d.encode(), True
        d = spelled(T=name)
        d.family('T', blocks.TYPE, [('_nested', []), ('node', [lambda a: a, lambda a, _: call(const('T'), a)])], [blocks.TYPE])
        d.family('Y', blocks.TYPE, [('node', [call(const('T'), const('Y'))])])
        yield f'a type with a field in {name} of itself', d.encode(), True
        # Lean makes a copy of the container with this name, and refuses the block. Here is no copy.
        d = spelled(**{'Box': name, 'Y.node': ('_nested', 'T_1') if name else ('_nested_1',)})
        d.family('Box', blocks.TYPE, [('mk', [lambda a: a])], [blocks.TYPE])
        d.family('Y', blocks.TYPE, [('node', [call(const('Box'), const('Y'))])])
        yield f'a constructor with the name that Lean gives to its copy of {name}', d.encode(), True
        for own, good in ((*name, 'rec_1'), True), (('T',) * (not name) + ('rec_1',), False):
            d = spelled(**{'T': name, 'T.rec_1': own}).need('List')
            d.family('T', blocks.TYPE, [('node', [call(nested, const('T'))])])
            yield f'nested type {name} with the recursor {own}', d.encode(), good


def printed(name):
    """How a name is written. Two names are never written alike, and what is written can be read again."""
    def part(x):
        if isinstance(x, int):
            return str(x)
        hidden = {c for c in x if c != ' ' and unicodedata.category(c)[0] in 'CZ'}
        if x and x != '[anonymous]' and not hidden and not set(x) & set('.«»') and not (x.isascii() and x.isdigit()):
            return x
        return '«' + ''.join(rf'\u{{{ord(c):x}}}' if c in hidden else c * (1 + (c in '»\\')) for c in x) + '»'
    return '.'.join(map(part, name)) or '[anonymous]'


PRINTED = [(), ('[anonymous]',), ('',), ('', ''), ('a',), ('a', 'b'), ('a.b',), ('a', 1), ('a', '1'), (1,), ('1',), ('01',), (0,), ('0',),
           (2**63 - 1,), (2**63,), (2**64,), (2**64 + 1,), (str(2**64),), ('a', '[anonymous]'), ('[anonymous]', 'a'), ('_nested',),
           ('\\',), ('a\\b',), ('a\\\\b',), ('a.\\b',), ('a.\\\\b',), ('a\0b',), ('a\\u{0}b',), ('a.\\u{0}b',), ('a\0',), ('\0',), ('0\0',),
           ('»',), ('»', '»'), ('a»b',), ('a»»b',), ('«a»',), ('».«',), ('a b',), ('a', ' '), ('a\nb',), ('a\tb',), ('a\x1b[2Jb',),
           ('a\x7fb',), ('a\x85b',), ('a\xa0b',), ('a\u200bb',), ('a\u2028b',), ('a\u202eb',), ('\ue000',), ('\U0010ffff',),
           ('é',), ('e\u0301',), ('٣',), ('²',), ('"',), ('_a', '_n1')]
UNREADABLE = ('.', 'a.', '.a', 'a..b', '«a', '«a»b', '«»»', '01', '«a\\»', '«\\u{}»', '«\\u{d800}»', '«\\u{110000}»', '«\\u{0»',
              '«\\x»')


def reasons(names):
    """A theorem that rests on the axiom base through a theorem of each name."""
    d = spelled(**{f'x{i}': name for i, name in enumerate(names)}).need('True')
    d.axiom('base', blocks.TRUE)
    last = 'base'
    for x in *(f'x{i}' for i in range(len(names))), 'user':
        d.theorem(x, blocks.TRUE, blocks.const(last))
        last = x
    return d.encode()


def assumptions(names):
    """A theorem that mentions an axiom of each name."""
    d = spelled(**{f'x{i}': name for i, name in enumerate(names)}).need('True')
    parts = [blocks.const(f'x{i}') for i in range(len(names))]
    for x in parts:
        d.axiom(x[1], blocks.PROP)
    d.theorem('user', blocks.arrow(*parts, blocks.TRUE), blocks.fun(*parts, body=lambda *_: blocks.const('True.intro')))
    return d.encode()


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


def axioms_by_name():
    """The statement of a standard axiom under several names, of which only one is standard."""
    choice = 'Classical', 'choice'
    for name in choice, (), ('Classical.choice',), ('Classical', 'choice\0'), ('Classical\0', 'choice'), (*choice, 0), (2**64, *choice):
        d = spelled(choice=name).need('Nonempty')
        ty = blocks.every(blocks.sort(blocks.U), lambda a: blocks.call(blocks.const('Nonempty', blocks.U), a), body=lambda a, _: a)
        d.declare('axiom', 'choice', ty, levels=['u'], isUnsafe=False)
        yield f'axiom of choice called {name}', d.encode(), name == choice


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
    directory = tempfile.TemporaryDirectory()
    compact = Path(directory.name) / 'export.leanb'

    def check(label, data, good, *flags, profile='open', verdict=None):
        """Good is the expected verdict, or None where only a rejection would be wrong. Both forms have to say it."""
        nonlocal count
        cmd = [*base, '--profile', profile, *flags, '-']
        p = subprocess.run(cmd, input=data, capture_output=True, env=env)
        states = ('accepted', 'rejected', 'declined', 'fault', 'resource')
        if not p.stdout or p.stderr or p.returncode not in range(len(states)) or not p.stdout[:-1].decode().isprintable():
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        row = json.loads(p.stdout)
        if row['verdict'] != states[p.returncode] or (p.returncode == 1 if good is None else (p.returncode == 0) != good) or (
            verdict and row['verdict'] != verdict) or (not verdict and p.returncode > 2):
            raise AssertionError((label, row))
        if good and row.get('input_sha256') != hashlib.sha256(data).hexdigest():
            raise AssertionError((label, 'input digest', row))
        if write_compact(label, data, row['line'], row.get('reason')):
            q = subprocess.run([*cmd[:-1], compact], capture_output=True, env=env)
            again = json.loads(q.stdout)
            own = {'input_sha256', 'elapsed_ms'}
            if int(os.environ.get('CETTA_LEAN_THREADS', '1') or '1') > 1:
                own |= {'work', 'proofs'}
            if q.returncode != p.returncode or any(again.get(x) != row.get(x) for x in (again.keys() | row.keys()) - own):
                raise AssertionError((label, 'the compact form says something else', row, again))
        count += 1
        return row

    lean = [x for x in base if x != '--explain']
    verdict_only = lean + ['--profile', 'open']

    def place(text):
        said = re.fullmatch(rb'\(lean:\w+ "line (\d+): (.*)"\)\n', text)
        return (int(said[1]), said[2].decode()) if said else (None, None)

    # What the readers of the two forms say. All other reasons come from the check.
    reading = {'malformed export', 'malformed JSON', 'unknown or forward reference', 'unknown field', 'declaration kind',
               'unknown definition safety', 'export version'}

    def write_compact(label, data, line=None, reason=None):
        """The export in its compact form. The writer refuses what the reader refuses in a check, at the same line and
        for the same reason, and nothing else. Then there is no file. A check can end before it comes to that line."""
        compact.unlink(missing_ok=True)
        p = subprocess.run([*lean, '--emit-leanb', compact, '-'], input=data, capture_output=True, env=env)
        at, why = place(p.stderr)
        if compact.exists() == bool(p.returncode) or (at is None) == bool(p.returncode) or not (
                (at, why) == (line, reason) if reason in reading else at is None or (reason and why in reading and line <= at)):
            raise AssertionError((label, 'compact form', p, line, reason))
        return not p.returncode

    def check_verdict(label, data, good):
        """Check liveness and release on a seekable input without explanations."""
        nonlocal count
        with tempfile.TemporaryFile() as f:
            f.write(data)
            f.seek(0)
            p = subprocess.run([*verdict_only, '-'], stdin=f, capture_output=True, env=env)
        if p.returncode not in (0, 1, 2) or (p.returncode == 1 if good is None else (p.returncode == 0) != good):
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        if write_compact(label, data, *place(p.stderr)):
            q = subprocess.run([*verdict_only, compact], capture_output=True, env=env)
            par = int(os.environ.get('CETTA_LEAN_THREADS', '1') or '1') > 1
            same = (q.returncode, q.stdout, q.stderr) == (p.returncode, p.stdout, p.stderr)
            if not same and par and p.returncode == 0 and q.returncode == 0 and p.stderr == q.stderr:
                same = p.stdout.split()[:2] == q.stdout.split()[:2]
            if not same:
                raise AssertionError((label, 'the compact form says something else', p, q))
        count += 1
        return p.returncode

    for label, data, good in metadata_indices():
        check(label + ' pipe', data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label + ' file', data, good)
    for changed, data in sound_statements():
        for policy in ('standard', 'open', 'sealed'):
            expected = ('rejected' if changed == 'level' else
                        'declined' if policy == 'sealed' else 'rejected' if changed == 'endpoint' else 'accepted')
            check(f'Quot.sound {changed} under {policy}', data, expected == 'accepted',
                  profile=policy, verdict=expected)
    for label, data, good in local_type_families():
        result = check(label, data, good, profile='sealed', verdict='accepted' if good else 'rejected')
        if not good and result['reason'] != 'conversion: distinct local type families':
            raise AssertionError((label, result))
    for label, data, good in local_and_inductive_families():
        result = check(label, data, good, profile='sealed', verdict='accepted' if good else 'rejected')
        if not good and result['reason'] != 'conversion: local type family and inductive family':
            raise AssertionError((label, result))
    for label, data, expected, checked in position_cases():
        good = expected == 'accepted'
        row = check(label, data, good, verdict=expected)
        if row['checked'] != checked or check_verdict(label, data, good) != (
                'accepted', 'rejected', 'declined').index(expected):
            raise AssertionError((label, row))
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
    for label, data, verdict, reason in (*diagnosis_cases(), *variable_cases(), *literal_type_cases()):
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
        for name in ('T',), ():
            document = spelled(T=name)
            build(document)
            check(f'{label}, T is {name}', document.encode(), good, verdict='accepted' if good else 'rejected')
    for label, data in blocks.contradictions():
        check(label, data, False, verdict='rejected')
    for label, data, good in blocks.changed_records():
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data, good in head_forms.equations():
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data, good in quotient_element_cases():
        check(label, data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label, data, good)
    for label, data, verdict, reason in eta_opaque_nat_cases():
        row = check(label, data, verdict == 'accepted', verdict=verdict)
        if reason and reason not in row['reason']:
            raise AssertionError((label, reason, row))
        check_verdict(label, data, verdict == 'accepted')
    for label, data, good in waiting_for_proof_cases():
        check(label, data, good)
        check_verdict(label, data, good)
    for label, data, right in undefined_operation_cases():
        check(label, data, None if right else False)
        check_verdict(label, data, None if right else False)
    for label, data in neutral_type_cases():
        check(label, data, False, verdict='rejected')
        check_verdict(label, data, False)
    for label, data, good in record_expansions():
        check(label, data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label, data, good)
    for label, data, good, _ in product_endpoint_controls():
        row = check(label, data, good, verdict='accepted' if good else 'rejected')
        if label in ('large-factor', 'large-statement') and 'smaller than a factor' not in row['reason']:
            raise AssertionError((label, row))
        if check_verdict(label, data, good) != int(not good):
            raise AssertionError((label, 'expected a decision without explanations'))
    for label, data, good in constant_cases():
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data, good in (*name_cases(), *anonymous_cases()):
        check(label, data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label + ', turned', turned(data), good)
    for label, data, good in component_cases():
        check(label, data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label, data, good)
    for label, data, verdict, reason, name in level_lists():
        row = check(label, data, verdict == 'accepted', verdict=verdict)
        if verdict != 'accepted' and (reason not in row['reason'] or row['attempted'] != name):
            raise AssertionError((label, row))
        check_verdict(label, data, verdict == 'accepted')
    for label, data, good in (*level_name_cases(), *proof_name_cases(), *nested_name_cases()):
        check(label, data, good, verdict='accepted' if good else 'rejected')
        check_verdict(label, data, good)
        check_verdict(label + ', turned', turned(data), good)
    data, written = assumptions(PRINTED), sorted(map(printed, PRINTED))
    found = check('names of axioms', data, True)['axioms']
    if sorted(found) != written or len(set(written)) != len(PRINTED):
        raise AssertionError(('printed names', found, written))
    if check('reasons of theorems', reasons(PRINTED), True)['axioms'] != ['base']:
        raise AssertionError('an axiom behind other theorems')
    for name in written:
        if check('root ' + name, data, True, '--root', name)['root'] != name:
            raise AssertionError(('root', name))
    for name in UNREADABLE:
        check('root ' + name, data, False, '--root', name, verdict='fault')
    for name in (), ('a\0b',), ('n', 2**64 + 1):
        d = spelled(x=name).need('True', 'False')
        d.theorem('x', blocks.FALSE, blocks.const('True.intro'))
        if check(f'wrong proof of {name}', d.encode(), False, verdict='rejected')['attempted'] != printed(name):
            raise AssertionError(('the refused declaration', name))
    for label, data, good in (*changed_shift(), *large_types(60), *large_types(40000)):
        check(label, data, good, verdict='accepted' if good else 'rejected')
    for label, data in forged_axioms():
        reserved = label != 'axiom other'
        check(label, data, False, profile='sealed', verdict='declined')
        check(label, data, False, profile='standard', verdict='rejected' if reserved else 'declined')
        check(label, data, not reserved, profile='open', verdict='rejected' if reserved else 'accepted')
    for label, data, good in axioms_by_name():
        check(label, data, good, profile='standard', verdict='accepted' if good else 'declined')
        check(label, data, True)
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
            positions = Path(work) / 'positions.ndjson'
            positions.write_bytes(declared_records(observed_positions()))
            subprocess.run([args.controls, *exchanges, '--positions', positions,
                            '--instances', *instances, '--steps', *steps,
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
        path = Path(work) / 'proofs.ndjson'
        sizes = {path: [], compact: []}
        for theorems in (1500, 6000):
            data = many_proofs(theorems, 60)
            path.write_bytes(data)
            write_compact('many proofs', data)
            for form in sizes:
                code, out, err, _, peak = workloads.run_measured([*verdict_only, form])
                if code or not peak:
                    raise AssertionError(('many proofs', form, code, out, err, peak))
                sizes[form].append((1024 * peak, data.count(b'\n')))
            count += 1
    for (small, few), (large, many) in sizes.values():
        if large - small > 40 * (many - few):
            raise AssertionError(('memory for checked proofs', sizes))
    for generate in (workloads.gen_a1_irrel, workloads.gen_a2_discard,
                     workloads.gen_a3_nat_lit_add, workloads.gen_a4_let_chain):
        for size in (8, 100, 1000):
            check(generate.__name__, generate(size), True)
    # The index of a counter grows by one successor per step. Asking for its
    # number at every step must not count the earlier steps again.
    short, long = (check('counter', workloads.gen_a5_counter(size), True)['work'] for size in (1000, 8000))
    if long > 10 * short:
        raise AssertionError(('a counter that asks for its number', short, long))
    check('counter with a wrong answer', workloads.gen_a5_counter(1000, 1001), False, verdict='rejected')
    # Multi-threaded wave checking must match single-threaded verdicts, theorem
    # reuse across waves, and exact earliest-line failure reporting (both NDJSON
    # and compact LEANB001; total work/proofs across threads may vary).
    def run_mt(data, jobs, expect_rc):
        p = subprocess.run([*base, '--profile', 'open', '-j', str(jobs), '-'],
                           input=data, capture_output=True, env=env)
        if p.returncode != expect_rc or p.stderr:
            raise AssertionError(('mt run', jobs, expect_rc, p.returncode, p.stdout, p.stderr))
        return json.loads(p.stdout)

    mt_data = many_proofs(200, 12)
    r1 = check('parallel theorem waves -j 1', mt_data, True, '-j', '1')
    r4 = run_mt(mt_data, 4, 0)
    for key in ('verdict', 'line', 'checked', 'decl_count', 'root', 'root_type_hash', 'root_proof_hash', 'axioms'):
        if r1.get(key) != r4.get(key):
            raise AssertionError(('parallel theorem waves', key, r1, r4))
    # Two failures in the same parallel wave (both thm/thm and def/thm) must
    # always report the strictly earlier declaration and roll back checked count.
    for kind in ('thm', 'def'):
        d = blocks.Library().need('True', 'False')
        for i in range(12):
            d.theorem(f'okBefore{i}', blocks.TRUE, blocks.const('True.intro'))
        if kind == 'thm':
            d.theorem('badEarly', blocks.FALSE, blocks.const('True.intro'))
        else:
            d.define('badEarly', blocks.FALSE, blocks.const('True.intro'))
        for i in range(12):
            d.theorem(f'okMid{i}', blocks.TRUE, blocks.const('True.intro'))
        d.theorem('badLate', blocks.FALSE, blocks.const('True.intro'))
        data = d.encode()
        r1 = check(f'earliest wave failure ({kind}) -j 1', data, False, '-j', '1', verdict='rejected')
        r4 = run_mt(data, 4, 1)
        for key in ('verdict', 'line', 'checked', 'decl_count', 'attempted', 'reason', 'comparison_heads'):
            if r1.get(key) != r4.get(key):
                raise AssertionError((f'earliest wave failure ({kind})', key, r1, r4))
        if r4['attempted'] != 'badEarly' or r4['checked'] != r1['checked']:
            raise AssertionError((f'earliest wave failure ({kind})', r1, r4))
        if write_compact(f'earliest wave failure ({kind})', data, r1['line'], r1.get('reason')):
            q = subprocess.run([*base, '--profile', 'open', '-j', '4', compact], capture_output=True, env=env)
            r4c = json.loads(q.stdout)
            for key in ('verdict', 'line', 'checked', 'decl_count', 'attempted', 'reason', 'comparison_heads'):
                if r1.get(key) != r4c.get(key):
                    raise AssertionError((f'earliest wave failure compact ({kind})', key, r1, r4c))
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
            for proofs_too in (False, True):
                for label, data, good in random_terms.random_equations(1, 80, blocks.reference(tools.resolve() / 'leanchecker'), proofs_too):
                    check(label, data, good, verdict='accepted' if good else 'rejected')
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
