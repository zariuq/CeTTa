"""Inductive types with the recursors that a checker computes when it leaves out the checks.

An invalid declaration is then refused for its own fault, and not because its recursor looks strange.
A term is a tuple with de Bruijn indices. Binders can be written as Python functions."""
import argparse
import concurrent.futures
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import perf_ladder as workloads

serial = itertools.count()
ZERO = ('zero',)


def up(u):
    return ('succ', u)


def param(name):
    return ('param', name)


def sort(u):
    return ('sort', u)


ONE = up(ZERO)
PROP, TYPE = sort(ZERO), sort(ONE)


def const(name, *levels):
    return ('const', name, levels)


def call(f, *xs):
    for x in xs:
        f = ('app', f, x)
    return f


def project(record, i, x):
    return ('proj', record, i, x)


def numeral(n):
    return ('nat', n)


def local():
    return ('local', next(serial))


def rebuild(t, f, d=0):
    """Change the subterms of t, where f also learns how many binders it is under."""
    kind = t[0]
    if kind == 'app':
        return ('app', f(t[1], d), f(t[2], d))
    if kind in ('lam', 'pi'):
        return (kind, t[1], f(t[2], d), f(t[3], d + 1))
    if kind == 'let':
        return (kind, t[1], f(t[2], d), f(t[3], d), f(t[4], d + 1))
    if kind == 'proj':
        return (*t[:3], f(t[3], d))
    return t


def abstract(t, x, d=0):
    return ('var', d) if t == x else rebuild(t, lambda s, e: abstract(s, x, e), d)


def lift(t, n, d=0):
    if t[0] == 'var':
        return ('var', t[1] + n) if t[1] >= d else t
    return rebuild(t, lambda s, e: lift(s, n, e), d) if n else t


def instantiate(t, x, d=0):
    if t[0] == 'var':
        return lift(x, d) if t[1] == d else ('var', t[1] - 1) if t[1] > d else t
    return rebuild(t, lambda s, e: instantiate(s, x, e), d)


def subterms(t):
    yield t
    if t[0] not in ('const', 'sort'):
        for s in t[1:]:
            if isinstance(s, tuple):
                yield from subterms(s)


def loose(t, d=0):
    if t[0] == 'var':
        return t[1] >= d
    found = []
    rebuild(t, lambda s, e: found.append(loose(s, e)) or s, d)
    return any(found)


def bind(kind, name, ty, body):
    x = local()
    return (kind, name, ty, abstract(body(x), x))


def telescope(kind, types, body):
    """Each type can be a function of the variables before it, and the body is one of all."""
    def go(i, xs):
        if i == len(types):
            return body(*xs)
        ty = types[i](*xs) if callable(types[i]) else types[i]
        return bind(kind, f'x{i}', ty, lambda x: go(i + 1, xs + [x]))
    return go(0, [])


def every(*types, body):
    return telescope('pi', types, body)


def fun(*types, body):
    return telescope('lam', types, body)


def arrow(*types):
    return every(*types[:-1], body=lambda *_: types[-1])


def let(ty, value, body):
    x = local()
    return ('let', 'x', ty, value, abstract(body(x), x))


def close(kind, variables, body):
    """Abstract a list of variables with their types."""
    for x, ty in reversed(variables):
        body = (kind, 'x', ty, abstract(body, x))
    return body


def spine(t):
    xs = []
    while t[0] == 'app':
        xs.append(t[2])
        t = t[1]
    return t, xs[::-1]


def value(u, params):
    kind = u[0]
    if kind == 'zero':
        return 0
    if kind == 'succ':
        return 1 + value(u[1], params)
    if kind == 'param':
        return params[u[1]]
    a, b = value(u[1], params), value(u[2], params)
    return 0 if kind == 'imax' and not b else max(a, b)


def values(u):
    """The values of a level at small values of its parameters."""
    names, todo = set(), [u]
    while todo:
        v = todo.pop()
        if v[0] == 'param':
            names.add(v[1])
        else:
            todo.extend(v[1:])
    for at in itertools.product(range(4), repeat=len(names)):
        yield value(u, dict(zip(sorted(names), at)))


def simplified(kind, a, b):
    """The smaller forms that a specialized level takes."""
    def positive(u):
        return u[0] == 'succ' or (u[0] == 'max' and any(map(positive, u[1:]))) or (u[0] == 'imax' and positive(u[2]))

    if a == b or a == ZERO:
        return b
    if kind == 'imax' and not positive(b):
        return b if b == ZERO or a == ONE else ('imax', a, b)
    if b == ZERO:
        return a
    if b[0] == 'max' and a in b[1:]:
        return b
    if a[0] == 'max' and b in a[1:]:
        return a
    (x, m), (y, n) = ((u, 0) for u in (a, b))
    while x[0] == 'succ':
        x, m = x[1], m + 1
    while y[0] == 'succ':
        y, n = y[1], n + 1
    return (a if m > n else b) if x == y else ('max', a, b)


def at_levels(t, levels, simplify=False):
    def level(u):
        if u[0] == 'param':
            return levels.get(u[1], u)
        new = (u[0], *map(level, u[1:]))
        return simplified(*new) if simplify and new != u and u[0] in ('max', 'imax') else new

    if t[0] == 'sort':
        return sort(level(t[1]))
    if t[0] == 'const':
        return const(t[1], *map(level, t[2]))
    return rebuild(t, lambda s, _: at_levels(s, levels, simplify))


ANNOTATIONS = {'optParam': 2, 'autoParam': 2, 'outParam': 1, 'semiOutParam': 1}


def plain(ty):
    head, xs = spine(ty)
    return plain(xs[0]) if head[0] == 'const' and ANNOTATIONS.get(head[1]) == len(xs) else ty


class Document(workloads.NDJSONBuilder):
    """An export, and what a later declaration has to know about the earlier ones."""

    def __init__(self):
        super().__init__()
        self.types, self.values, self.families = {}, {}, {}

    def level(self, u):
        if u[0] == 'zero':
            return 0
        if u[0] == 'param':
            return self.lparam(u[1])
        if u[0] == 'succ':
            return self.lsucc(self.level(u[1]))
        key = (u[0], *map(self.level, u[1:]))
        if key not in self.levels:
            self._emit({'il': self.next_l, u[0]: list(key[1:])})
            self.levels[key] = self.next_l
            self.next_l += 1
        return self.levels[key]

    def term(self, t):
        kind = t[0]
        if kind == 'var':
            return self.bvar(t[1])
        if kind == 'sort':
            return self.sort(self.level(t[1]))
        if kind == 'const':
            return self.const(t[1], [self.level(u) for u in t[2]])
        if kind == 'app':
            return self.app(self.term(t[1]), self.term(t[2]))
        if kind in ('lam', 'pi'):
            return getattr(self, kind)(t[1], self.term(t[2]), self.term(t[3]))
        if kind == 'let':
            return self.let_e(t[1], *map(self.term, t[2:]))
        if kind == 'nat':
            return self.nat_val(t[1])
        if kind == 'str':
            return self._expr(t, {'strVal': t[1]})
        if kind == 'proj':
            x, n = self.term(t[3]), self.name(t[1])
            return self._expr((*t[:3], x), {'proj': {'idx': t[2], 'struct': x, 'typeName': n}})
        raise ValueError(t)

    def declare(self, record_kind, name, ty, proof=None, levels=(), **fields):
        record = dict(name=self.name(name), levelParams=[self.name(u) for u in levels], type=self.term(ty), **fields)
        if proof:
            record.update(value=self.term(proof), all=[self.name(name)])
        self._emit({record_kind: record})
        self.types[name] = (levels, ty)

    def define(self, name, ty, body, levels=()):
        self.values[name] = (levels, body)
        self.declare('def', name, ty, body, levels, safety='safe', hints={'regular': 1})

    def theorem(self, name, ty, proof):
        self.declare('thm', name, ty, proof)

    def opaque(self, name, ty, body):
        self.declare('opaque', name, ty, body, isUnsafe=False)

    def axiom(self, name, ty):
        self.declare('axiom', name, ty, isUnsafe=False)

    def head_form(self, t):
        while True:
            head, xs = spine(t)
            if head[0] == 'lam' and xs:
                t = call(instantiate(head[3], xs[0]), *xs[1:])
            elif head[0] == 'let':
                t = call(instantiate(head[4], head[3]), *xs)
            elif head[0] == 'const' and head[1] in self.values:
                levels, body = self.values[head[1]]
                t = call(at_levels(body, dict(zip(levels, head[2]))), *xs)
            # A proof of an equation is taken for reflexivity, and a pair for the pair of its parts.
            elif head[:2] == ('const', 'Eq.rec') and len(xs) > 5:
                t = call(xs[3], *xs[6:])
            elif head[:2] == ('const', 'Prod.rec') and len(xs) > 4:
                t = call(xs[3], project('Prod', 0, xs[4]), project('Prod', 1, xs[4]), *xs[5:])
            else:
                return t

    def type_of(self, t, context):
        kind = t[0]
        if kind == 'local':
            return context[t]
        if kind == 'sort':
            return sort(up(t[1]))
        if kind == 'const':
            levels, ty = self.types[t[1]]
            return at_levels(ty, dict(zip(levels, t[2])))
        if kind == 'app':
            return instantiate(self.head_form(self.type_of(t[1], context))[3], t[2])
        if kind == 'let':
            return self.type_of(instantiate(t[4], t[3]), context)
        if kind == 'nat':
            return const('Nat')
        x = local()
        inner, body = {**context, x: t[2]}, instantiate(t[3], x)
        if kind == 'lam':
            return ('pi', t[1], t[2], abstract(self.type_of(body, inner), x))
        return sort(('imax', self.level_of(t[2], context), self.level_of(body, inner)))

    def level_of(self, ty, context):
        return self.head_form(self.type_of(ty, context))[1]

    def inductive(self, types, params=0, levels=(), change=None, **forced):
        """Types are triples of a name, a type and a list of named constructors."""
        block = Block(self, types, params, levels, **forced)
        record = block.record()
        self.types.update({r['name']: (r['levelParams'], r['type']) for r in record['recs']})
        if change:
            change(record)
        self._emit({'inductive': {
            part: [{key: (self.name(v) if key in ('name', 'induct') else self.term(v) if key == 'type' else
                          [self.name(n) for n in v] if key in ('all', 'ctors', 'levelParams') else
                          [dict(ctor=self.name(c), nfields=n, rhs=self.term(rhs)) for c, n, rhs in v] if key == 'rules' else v)
                    for key, v in dict(row, isUnsafe=False).items()} for row in rows]
            for part, rows in record.items()}})
        return block

    def family(self, name, result, constructors, params=(), indices=(), levels=(), **options):
        """One type. A constructor has a name, fields and perhaps its result's indices."""
        n, us = len(params), map(param, levels)
        head = const(name, *us)
        return self.inductive([(name, every(*params, *indices, body=lambda *_: result), [
            (f'{name}.{c}', every(*params, *fields, body=lambda *xs, at=at: call(head, *xs[:n], *(at[0](*xs) if at else ()))))
            for c, fields, *at in constructors])], n, levels, **options)


class Block:
    """The records of a block of inductive types. Nothing here asks whether the block is allowed."""

    def __init__(self, doc, types, params, levels, large=None, unique=None, uncover=False, owned=False):
        self.doc, self.declared, self.levels = doc, types, tuple(levels)
        self.names, self.context = [t[0] for t in types], {}
        us = tuple(map(param, levels))
        for name, ty, constructors in types:
            doc.types[name] = (self.levels, ty)
            doc.types.update({c: (self.levels, t) for c, t in constructors})
        ty, self.params = types[0][1], []
        for _ in range(params):
            ty = doc.head_form(ty)
            self.params.append((self.fresh(plain(ty[2])), plain(ty[2])))
            ty = instantiate(ty[3], self.params[-1][0])
        xs = [x for x, _ in self.params]
        self.families = [dict(prefix=call(const(n, *us), *xs), rec=n + '.rec', type=self.opened(ty, xs),
                              ctors=[(c, call(const(c, *us), *xs), self.opened(t, xs)) for c, t in cs])
                         for n, ty, cs in types]
        for f in self.families:  # grows on the way
            for _, _, ty in f['ctors']:
                self.containers(ty, uncover)
        for f in self.families:
            f['indices'], end = self.inputs(f['type'])
            f['level'] = end[1]
        self.written = [t for f in self.families for _, _, ty in f['ctors'] for t in self.domains(ty)]
        self.large = self.eliminates() if large is None else large
        sizes = [len(list(self.domains(ty))) for f in self.families for _, _, ty in f['ctors']]
        self.unique = (len(self.families) == 1 and sizes == [0] and not any(values(self.families[0]['level']))
                       if unique is None else unique)
        name = next(n for n in ('u', 'u_1', 'u_2', 'u_3') if n not in levels)
        self.rec_levels = ((name,) if self.large else ()) + self.levels
        self.generate(sort(param(name)) if self.large else PROP, owned)
        doc.families.update({n: dict(params=params, all=self.names, ctors=[c for c, _ in cs]) for n, _, cs in types})

    def fresh(self, ty):
        x = local()
        self.context[x] = ty
        return x

    def opened(self, ty, xs):
        for x in xs:
            ty = instantiate(self.doc.head_form(ty)[3], x)
        return ty

    def domains(self, ty):
        while ty[0] == 'pi':
            yield ty[2]
            ty = ty[3]

    def inputs(self, ty):
        """Evaluate a type to a telescope and its end."""
        ty, xs = self.doc.head_form(ty), []
        while ty[0] == 'pi':
            xs.append((self.fresh(plain(ty[2])), plain(ty[2])))
            ty = self.doc.head_form(instantiate(ty[3], xs[-1][0]))
        return xs, ty

    def mentions(self, t):
        return any(s[0] == 'const' and s[1] in self.names for s in subterms(t))

    def containers(self, t, uncover):
        """Add a family for each container at these types, in the order in which they are written."""
        head, xs = spine(t)
        info = self.doc.families.get(head[1]) if head[0] == 'const' else None
        if info and len(xs) >= info['params'] and any(map(self.mentions, xs[:info['params']])):
            xs = xs[:info['params']]
            known = [x for x, _ in self.params]
            fixed = all(not loose(x) and all(s[0] != 'local' or s in known for s in subterms(x)) for x in xs)
            if fixed and all(f['prefix'] != call(head, *xs) for f in self.families):
                for name in info['all']:
                    self.families.append(dict(
                        prefix=call(const(name, *head[2]), *xs), type=self.special(name, head[2], xs),
                        rec=f'{self.names[0]}.rec_{len(self.families) - len(self.names) + 1}',
                        ctors=[(c, call(const(c, *head[2]), *xs), self.special(c, head[2], xs))
                               for c in self.doc.families[name]['ctors']]))
            return
        rebuild(t, lambda s, _: self.containers(s, uncover) or s)
        if uncover and t[0] == 'pi':
            self.containers(self.inputs(t[2])[1], False)

    def special(self, name, levels, xs):
        names, ty = self.doc.types[name]
        return self.opened(at_levels(ty, dict(zip(names, levels)), True), xs)

    def family_at(self, t):
        head, xs = spine(t)
        for i, f in enumerate(self.families):
            h, ys = spine(f['prefix'])
            if h == head and xs[:len(ys)] == ys and len(xs) == len(ys) + len(f['indices']):
                return i, xs[len(ys):]
        return None

    def eliminates(self):
        f = self.families[0]
        if all(values(f['level'])) or (len(self.families) == 1 and not f['ctors']):
            return True
        if len(self.families) > 1 or len(f['ctors']) > 1:
            return False
        ty, data = f['ctors'][0][2], []
        while ty[0] == 'pi':
            x = self.fresh(ty[2])
            if any(values(self.doc.level_of(ty[2], self.context))):
                data.append(x)
            ty = instantiate(ty[3], x)
        return all(x in spine(ty)[1] for x in data)

    def generate(self, result, owned):
        for f in self.families:
            f['major'] = (local(), call(f['prefix'], *[x for x, _ in f['indices']]))
            f['motive'] = (local(), close('pi', [*f['indices'], f['major']], result))
        minors = []
        for f in self.families:
            f['cases'] = []
            for _, constructor, ty in f['ctors']:
                fields, recursive = [], []
                while ty[0] == 'pi':
                    x = self.fresh(plain(ty[2]))
                    fields.append((x, plain(ty[2])))
                    inputs, end = self.inputs(ty[2])
                    if found := self.family_at(end):
                        recursive.append((x, inputs, *found))
                    ty = instantiate(ty[3], x)
                i, at = (not owned and self.family_at(ty)) or (self.families.index(f), spine(ty)[1][len(self.params):])
                hypotheses = [(local(), close('pi', ys, call(self.families[j]['motive'][0], *ix, call(x, *[y for y, _ in ys]))))
                              for x, ys, j, ix in recursive]
                goal = call(self.families[i]['motive'][0], *at, call(constructor, *[x for x, _ in fields]))
                f['cases'].append((fields, recursive))
                minors.append((local(), close('pi', fields + hypotheses, goal)))
        outer = [*self.params, *[f['motive'] for f in self.families], *minors]
        rest = iter(minors)
        for f in self.families:
            x = f['major'][0]
            f['rec_type'] = close('pi', [*outer, *f['indices'], f['major']],
                                  call(f['motive'][0], *[i for i, _ in f['indices']], x))
            f['rules'] = []
            for (name, _, _), (fields, recursive) in zip(f['ctors'], f['cases']):
                again = [close('lam', ys, call(const(self.families[j]['rec'], *map(param, self.rec_levels)),
                                               *[y for y, _ in outer], *ix, call(x, *[y for y, _ in ys])))
                         for x, ys, j, ix in recursive]
                f['rules'].append((name, len(fields), close('lam', outer + fields, call(
                    next(rest)[0], *[x for x, _ in fields], *again))))
        self.minors = len(minors)

    def record(self):
        n = len(self.params)
        types = [dict(name=name, type=ty, levelParams=self.levels, numParams=n, numIndices=len(f['indices']), all=self.names,
                      ctors=[c for c, _ in cs], numNested=len(self.families) - len(self.names),
                      isRec=any(map(self.mentions, self.written)),
                      isReflexive=any(t[0] == 'pi' and self.mentions(t) for t in self.written))
                 for (name, ty, cs), f in zip(self.declared, self.families)]
        ctors = [dict(name=c, type=ty, levelParams=self.levels, numParams=n, induct=name, cidx=i,
                      numFields=len(list(self.domains(ty))) - n)
                 for name, _, cs in self.declared for i, (c, ty) in enumerate(cs)]
        recs = [dict(name=f['rec'], type=f['rec_type'], levelParams=self.rec_levels, all=self.names, numParams=n,
                     numIndices=len(f['indices']), numMotives=len(self.families), numMinors=self.minors, k=self.unique,
                     rules=f['rules']) for f in self.families]
        return dict(types=types, ctors=ctors, recs=recs)


NAT, BOOL, FALSE, TRUE = map(const, ('Nat', 'Bool', 'False', 'True'))
U, V = param('u'), param('v')


def number(n):
    return call(const('Nat.succ'), number(n - 1)) if n else const('Nat.zero')


class Library(Document):
    """Ordinary declarations, each written when it is first needed."""

    def need(self, *names):
        for name in names:
            if name not in self.types:
                getattr(self, 'make_' + name)()
        return self

    def make_Nat(self):
        self.family('Nat', TYPE, [('zero', []), ('succ', [NAT])])

    def make_Bool(self):
        self.family('Bool', TYPE, [('false', []), ('true', [])])

    def make_False(self):
        self.family('False', PROP, [])

    def make_True(self):
        self.family('True', PROP, [('intro', [])])

    def make_And(self):
        self.family('And', PROP, [('intro', [lambda a, b: a, lambda a, b, _: b])], [PROP, PROP])

    def make_Or(self):
        self.family('Or', PROP, [('inl', [lambda a, b: a]), ('inr', [lambda a, b: b])], [PROP, PROP])

    def make_Eq(self):
        self.family('Eq', PROP, [('refl', [], lambda a, x: [x])], [sort(U), lambda a: a], [lambda a, x: a], ['u'])

    def make_Nonempty(self):
        self.family('Nonempty', PROP, [('intro', [lambda a: a])], [sort(U)], levels=['u'])

    def make_List(self):
        self.family('List', sort(up(U)), [('nil', []), ('cons', [lambda a: a, lambda a, _: call(const('List', U), a)])],
                    [sort(up(U))], levels=['u'])

    def make_Quot(self):
        """The type comes last. The exporter writes it first."""
        self.need('Eq')
        quot, mk, eq = const('Quot', U), const('Quot.mk', U), const('Eq', V)
        relation = [sort(U), lambda a: arrow(a, a, PROP)]
        for kind, name, levels, ty in (
                ('ctor', 'Quot.mk', 'u', every(*relation, lambda a, r: a, body=lambda a, r, _: call(quot, a, r))),
                ('lift', 'Quot.lift', 'uv', every(
                    *relation, sort(V), lambda a, r, b: arrow(a, b),
                    lambda a, r, b, f: every(a, a, body=lambda x, y: arrow(call(r, x, y), call(eq, b, call(f, x), call(f, y)))),
                    lambda a, r, *_: call(quot, a, r), body=lambda a, r, b, *_: b)),
                ('ind', 'Quot.ind', 'u', every(
                    *relation, lambda a, r: arrow(call(quot, a, r), PROP),
                    lambda a, r, b: every(a, body=lambda x: call(b, call(mk, a, r, x))),
                    lambda a, r, *_: call(quot, a, r), body=lambda a, r, b, _, q: call(b, q))),
                ('type', 'Quot', 'u', every(*relation, body=lambda *_: sort(U)))):
            self.declare('quot', name, ty, levels=levels, kind=kind)

    def make_Prod(self):
        self.family('Prod', sort(up(('max', U, V))), [('mk', [lambda a, b: a, lambda a, b, _: b])],
                    [sort(up(U)), sort(up(V))], levels=['u', 'v'])

    def make_Vec(self):
        vec = const('Vec')
        self.need('Nat').family('Vec', TYPE, [
            ('nil', [], lambda a: [number(0)]),
            ('cons', [NAT, lambda a, _: a, lambda a, n, _: call(vec, a, n)], lambda a, n, *_: [call(const('Nat.succ'), n)])],
            [TYPE], [NAT])

    def make_Even(self):
        even, odd = const('Even'), const('Odd')
        self.inductive([
            ('Even', arrow(TYPE, TYPE), [
                ('Even.nil', every(TYPE, body=lambda a: call(even, a))),
                ('Even.cons', every(TYPE, lambda a: a, lambda a, _: call(odd, a), body=lambda a, *_: call(even, a)))]),
            ('Odd', arrow(TYPE, TYPE), [
                ('Odd.cons', every(TYPE, lambda a: a, lambda a, _: call(even, a), body=lambda a, *_: call(odd, a)))])], 1)

    def make_Rose(self):
        self.need('List').family('Rose', TYPE, [('node', [lambda a: a, lambda a, _: call(const('List', ZERO), call(const('Rose'), a))])], [TYPE])

    def make_Refuter(self):
        self.need('False').family('Refuter', TYPE, [('mk', [lambda a: arrow(a, FALSE)])], [TYPE])

    def make_Sequence(self):
        self.need('Nat').family('Sequence', TYPE, [('mk', [lambda a: arrow(NAT, a)])], [TYPE])

    def make_Holds(self):
        """Every member of a list of numbers has the property p."""
        numbers = call(const('List', ZERO), NAT)
        self.need('Nat', 'List').family('Holds', PROP, [
            ('nil', [], lambda p: [call(const('List.nil', ZERO), NAT)]),
            ('cons', [NAT, numbers, lambda p, x, xs: call(p, x), lambda p, x, xs, _: call(const('Holds'), p, xs)],
             lambda p, x, xs, *_: [call(const('List.cons', ZERO), NAT, x, xs)])], [arrow(NAT, PROP)], [numbers])

    def make_Kind(self):
        self.define('Kind', sort(up(ONE)), TYPE)

    def make_Claim(self):
        self.define('Claim', TYPE, PROP)

    def make_Not(self):
        self.need('False').define('Not', arrow(PROP, PROP), fun(PROP, body=lambda p: arrow(p, FALSE)))

    def make_Predicate(self):
        self.need('Nat').define('Predicate', arrow(TYPE, TYPE), fun(TYPE, body=lambda a: arrow(a, NAT)))

    def make_Forget(self):
        self.need('Nat').define('Forget', arrow(TYPE, TYPE), fun(TYPE, body=lambda _: NAT))

    def make_Twice(self):
        self.need('Prod').define('Twice', arrow(TYPE, TYPE), fun(TYPE, body=lambda a: call(const('Prod', ZERO, ZERO), a, a)))

    def make_Couple(self):
        self.need('Twice').family('Couple', TYPE, [('mk', [lambda a: call(const('Twice'), a)])], [TYPE])

    def make_Short(self):
        lists = const('List', ZERO)
        self.need('List', 'True').define('Short', every(TYPE, lambda a: call(lists, a), body=lambda *_: PROP), fun(
            TYPE, lambda a: call(lists, a), body=lambda *_: TRUE))

    def make_Any(self):
        self.need('True').define('Any', every(TYPE, lambda a: a, body=lambda *_: PROP), fun(
            TYPE, lambda a: a, body=lambda *_: TRUE))

    def make_At(self):
        at = const('At')
        self.family('At', TYPE, [
            ('here', [lambda a: a], lambda a, x: [x]),
            ('there', [lambda a: a, lambda a, x: a, lambda a, x, y: call(at, a, x)], lambda a, x, y, h: [y])],
            [TYPE], [lambda a: a])

    def make_Mystery(self):
        self.axiom('Mystery', arrow(TYPE, TYPE))

    def make_Riddle(self):
        self.axiom('Riddle', arrow(PROP, PROP))

    def make_size(self):
        self.need('Nat').axiom('size', arrow(TYPE, NAT))

    def make_optParam(self):
        self.define('optParam', every(sort(U), body=lambda a: arrow(a, sort(U))), fun(sort(U), lambda a: a, body=lambda a, _: a), ['u'])


PAIR = call(const('Prod', ZERO, ZERO), NAT, NAT)


def same(n):
    return call(const('Eq', ONE), NAT, n, n)


def along(kind, ty, n, h):
    """A type of this kind, behind a cast along a proof h that n equals n."""
    motive = fun(NAT, lambda b: call(const('Eq', ONE), NAT, n, b), body=lambda *_: kind)
    return call(const('Eq.rec', up(kind[1]), ONE), NAT, n, motive, ty, n, h)


def taken_apart(kind, ty, p):
    """A type of this kind, behind a match on a pair of numbers."""
    return call(const('Prod.rec', up(kind[1]), ZERO, ZERO), NAT, NAT, fun(PAIR, body=lambda _: kind),
                fun(NAT, NAT, body=lambda *_: ty), p)


def examples():
    """Blocks with a condition each, as a label, a verdict and a function that writes them."""
    t, prod = const('T'), const('Prod', ZERO, ZERO)

    def lists(*xs):
        return call(const('List', ZERO), *xs)

    def both(p, q):
        return call(const('And'), p, q)

    def either(p, q):
        return call(const('Or'), p, q)

    def one(*fields, kind=TYPE, needs=(), **options):
        """A type T with one constructor and no parameters."""
        return lambda d: d.need(*needs).family('T', kind, [('mk', list(fields))], **options)

    yield 'lists', True, lambda d: d.need('List')
    yield 'mutual lists', True, lambda d: d.need('Even')
    yield 'vectors', True, lambda d: d.need('Vec')
    yield 'trees with lists', True, lambda d: d.need('Rose')
    yield 'recursion through a function', True, one(arrow(NAT, t), kind=TYPE, needs=['Nat'])
    yield 'a member of each family of a container', True, one(call(const('Odd'), t), needs=['Even'])
    yield 'containers of containers', True, one(call(prod, lists(t), call(const('Rose'), t)), needs=['Rose', 'Prod'])
    yield 'equal indices', True, one(call(const('Vec'), t, number(2)), needs=['Vec'])
    yield 'indices in order', True, lambda d: d.need('Nat', 'Bool').family('T', TYPE, [
        ('mk', [NAT, lambda n: call(t, n, const('Bool.true'))], lambda n, _: [call(const('Nat.succ'), n), const('Bool.false')])], [], [NAT, BOOL])
    yield 'a record', True, one(NAT, NAT, needs=['Nat'])

    # Containers are read off the type as it is written.
    yield 'a container that evaluation discards', True, one(call(const('Forget'), lists(t)), needs=['List', 'Forget'])
    yield 'one container of two is used', True, one(
        call(fun(TYPE, TYPE, body=lambda a, _: a), lists(t), call(const('Sequence'), t)), needs=['List', 'Sequence'])
    yield 'a container that evaluation uncovers', False, one(call(const('Twice'), t), needs=['Twice'], uncover=True)
    pair, hidden = call(const('Prod', ZERO, ZERO), t, t), call(const('Twice'), t)
    yield 'a container that is written twice', True, one(pair, pair, needs=['Twice'])
    yield 'a container that is written, then uncovered', False, one(pair, hidden, needs=['Twice'], uncover=True)
    yield 'a container that is uncovered, then written', False, one(hidden, pair, needs=['Twice'], uncover=True)
    yield 'a container that another container hides', False, one(pair, call(const('Couple'), t), needs=['Couple'], uncover=True)
    # In place of a container stands another type of the same block. Nothing else is known about it.
    yield 'a proposition about a list of the type', False, one(lists(t), lambda x: call(const('Short'), t, x), needs=['Short'])
    yield 'a container with a proposition about its list', False, lambda d: d.need('Short').family(
        'Box', TYPE, [('mk', [lambda a: lists(a), lambda a, x: call(const('Short'), a, x)])], [TYPE]) and d.family(
        'T', TYPE, [('mk', [call(const('Box'), t)])])
    yield 'a proposition about any member', True, one(
        t, lists(t), lambda x, y: call(const('Any'), t, x), lambda x, y, _: call(const('Any'), lists(t), y), needs=['Any', 'List'])
    yield 'a container whose index has the type', False, one(t, lambda x: call(const('At'), t, x), needs=['At'])
    yield 'a container whose index has a nested type', False, one(
        lists(t), lambda x: call(const('At'), lists(t), x), needs=['At', 'List'])
    yield 'a container at an earlier number', True, one(NAT, lambda n: call(const('At'), NAT, n), t, needs=['At', 'Nat'])
    yield 'an occurrence in a default value', True, one(
        call(const('optParam', ONE), NAT, call(const('size'), t)), needs=['optParam', 'size'])

    # What evaluation shows can depend on the types of the parameters and of the earlier fields.
    yield 'a field behind a cast', True, one(NAT, same, lambda n, h: along(TYPE, t, n, h), needs=['Nat', 'Eq'])
    yield 'lists behind a cast', True, one(NAT, same, lambda n, h: along(TYPE, lists(t), n, h), needs=['Nat', 'Eq', 'List'])
    yield 'a function behind a cast', True, one(NAT, same, lambda n, h: along(TYPE, arrow(NAT, t), n, h), needs=['Nat', 'Eq'])
    yield 'negative behind a cast', False, one(NAT, same, lambda n, h: along(TYPE, arrow(t, NAT), n, h), needs=['Nat', 'Eq'])
    yield 'a field behind a pair', True, one(PAIR, lambda p: taken_apart(TYPE, t, p), needs=['Nat', 'Prod'])
    yield 'a field behind a cast by a parameter', True, lambda d: d.need('Nat', 'Eq').family(
        'T', TYPE, [('mk', [lambda n, h: along(TYPE, call(t, n, h), n, h)])], [NAT, same])
    for label, around, kind in (('the universe', sort(up(ONE)), TYPE), ('the indices', sort(up(ONE)), arrow(NAT, TYPE)),
                                ('the universe of a proposition', TYPE, PROP)):
        for how, needs, params, hide in ('cast', ['Nat', 'Eq'], [NAT, same], along), ('pair', ['Nat', 'Prod'], [PAIR], taken_apart):
            hidden = lambda *xs, around=around, kind=kind, hide=hide: hide(around, kind, *xs)
            ends = [number(0)] if kind[0] == 'pi' else []
            yield f'{label} behind a {how}', True, lambda d, needs=needs, params=params, hidden=hidden, ends=ends: (
                d.need(*needs).inductive([('T', every(*params, body=hidden), [
                    ('T.mk', every(*params, body=lambda *xs: call(t, *xs, *ends)))])], len(params)))

    # Strict positivity.
    yield 'negative', False, one(arrow(t, FALSE), needs=['False'])
    yield 'negative and recursive', False, one(arrow(t, t))
    yield 'negative twice', False, one(arrow(arrow(t, NAT), t), needs=['Nat'])
    yield 'negative by definition', False, one(call(const('Predicate'), t), needs=['Predicate'])
    yield 'negative after a function', False, one(arrow(NAT, t, NAT), needs=['Nat'])
    yield 'negative in a container', False, one(call(const('Refuter'), t), needs=['Refuter'])
    yield 'negative in a container of a container', False, one(lists(call(const('Refuter'), t)), needs=['List', 'Refuter'])
    yield 'negative predicate', False, one(call(const('Not'), t), kind=PROP, needs=['Not'])
    yield 'under an unknown function', False, one(call(const('Mystery'), t), needs=['Mystery'])
    yield 'under an unknown connective', False, one(call(const('Riddle'), t), kind=PROP, needs=['Riddle'])
    yield 'a container at a field', False, lambda d: d.need('Nat', 'List').family('T', TYPE, [
        ('mk', [NAT, lambda n: lists(call(t, n))], lambda n, _: [n])], [], [NAT])
    yield 'a container at a field, beside a parameter', False, lambda d: d.need('Nat', 'List').family('T', TYPE, [
        ('mk', [NAT, lambda a, n: lists(call(t, a, n))], lambda a, n, _: [n])], [TYPE], [NAT])
    yield 'in its own index', False, lambda d: d.need('Nat').family('T', TYPE, [
        ('mk', [call(t, call(t, NAT))], lambda _: [NAT])], [], [TYPE])
    yield 'in the index of the result', False, lambda d: d.need('Nat').family('T', TYPE, [
        ('mk', [], lambda: [call(t, NAT)])], [], [TYPE])
    yield 'a type in an index', True, lambda d: d.need('Nat').family('T', TYPE, [
        ('mk', [call(t, arrow(NAT, NAT))], lambda _: [NAT])], [], [TYPE])

    # The universe of a field.
    yield 'a type as a field', False, one(TYPE)
    yield 'a type as a field one universe up', True, one(TYPE, kind=sort(up(ONE)))
    yield 'a proposition as a field', True, one(PROP, kind=sort(up(ONE)))
    yield 'a function to types as a field', False, one(arrow(NAT, TYPE), needs=['Nat'])
    yield 'a type behind a definition as a field', False, one(const('Kind'), needs=['Kind'])
    yield 'a type as a field of a proposition', True, one(TYPE, kind=PROP)
    yield 'a field in another universe', False, one(sort(U), kind=sort(up(V)), levels=['u', 'v'])
    yield 'a number in a type that may be a proposition', False, one(NAT, kind=sort(V), needs=['Nat'], levels=['v'])

    # What a proposition reveals.
    yield 'no proofs', True, lambda d: d.need('False')
    yield 'one proof with its parts', True, one(NAT, lambda n: call(const('Eq', ONE), NAT, n, n), kind=PROP, needs=['Nat', 'Eq'])
    yield 'a record of proofs', True, one(TRUE, TRUE, kind=PROP, needs=['True'])
    yield 'two proofs, told apart', False, lambda d: d.family('T', PROP, [('left', []), ('right', [])], large=True)
    yield 'a number in a proof, taken out', False, one(NAT, kind=PROP, needs=['Nat'], large=True)
    yield 'a number in a proof', True, one(NAT, kind=PROP, needs=['Nat'])
    yield 'a number in a proof, known from the index', True, lambda d: d.need('Nat').family(
        'T', PROP, [('mk', [NAT], lambda n: [n])], [], [NAT])
    yield 'a number in a proof, half known from the index', False, lambda d: d.need('Nat').family(
        'T', PROP, [('mk', [NAT], lambda n: [call(const('Nat.succ'), n)])], [], [NAT], large=True)
    yield 'a number in a proof behind a definition', False, one(
        NAT, kind=const('Claim'), needs=['Nat', 'Claim'], large=True)
    yield 'one proof with a container, taken apart', False, one(either(t, TRUE), kind=PROP, needs=['Or', 'True'], large=True)
    yield 'one proof with a container', True, one(either(t, TRUE), kind=PROP, needs=['Or', 'True'])
    yield 'one proof with a pair, taken apart', False, one(both(t, TRUE), kind=PROP, needs=['And', 'True'], large=True)
    yield 'a property of all members', True, lambda d: d.need('Holds').family('T', PROP, [
        ('mk', [call(const('Holds'), fun(NAT, body=lambda n: call(t, n)), call(const('List.nil', ZERO), NAT))], lambda _: [number(0)])], [], [NAT])
    yield 'two types that may be propositions, told apart', False, lambda d: d.family(
        'T', sort(V), [('left', []), ('right', [])], levels=['v'], large=True)
    yield 'mutual propositions, taken apart', False, lambda d: d.inductive(
        [('S', PROP, [('S.mk', const('S'))]), ('T', PROP, [('T.mk', arrow(const('S'), t))])], large=True)
    yield 'mutual propositions', True, lambda d: d.inductive(
        [('S', PROP, [('S.mk', const('S'))]), ('T', PROP, [('T.mk', arrow(const('S'), t))])])
    yield 'small elimination claimed for a type', False, one(NAT, needs=['Nat'], large=False)

    # Names that belong to the kernel.
    yield 'a type called Quot', False, lambda d: d.family(
        'Quot', sort(U), [('mk', [lambda a, r: a])], [sort(U), lambda a: arrow(a, a, PROP)], levels=['u'])
    yield 'a constructor called Quot.lift', False, lambda d: d.inductive([('T', TYPE, [('Quot.lift', t)])])

    # Recursion on a proof by its type alone.
    yield 'equality', True, lambda d: d.need('Eq')
    yield 'unique proof with a part', False, one(TRUE, kind=PROP, needs=['True'], unique=True)
    yield 'unique element of a type', False, one(unique=True)
    yield 'unique proof of two', False, lambda d: d.family('T', PROP, [('left', []), ('right', [])], unique=True)
    yield 'unique proof, not claimed', False, one(kind=PROP, unique=False)

    # Parameters.
    a, p = lambda a: a, const('P')
    yield 'another parameter in a field', False, lambda d: d.family('P', TYPE, [('mk', [lambda a: call(p, arrow(a, a))])], [TYPE])
    yield 'another parameter that evaluation discards', False, lambda d: d.need('Nat').family(
        'P', TYPE, [('mk', [lambda a: call(fun(TYPE, body=lambda _: NAT), call(p, arrow(a, a)))])], [TYPE])
    yield 'parameters in another order', False, lambda d: d.family(
        'P', TYPE, [('mk', [lambda a, b: call(p, b, a)])], [TYPE, TYPE])
    yield 'another universe in a field', False, lambda d: d.need('Nat').family(
        'P', sort(up(U)), [('mk', [lambda a: call(const('P', ZERO), NAT)])], [sort(up(U))], levels=['u'])
    yield 'a parameter of the wrong type', False, lambda d: d.inductive([
        ('P', arrow(TYPE, TYPE), [('P.mk', every(PROP, body=lambda a: call(p, a)))])], 1)
    yield 'another parameter in the result', False, lambda d: d.inductive([
        ('P', arrow(TYPE, TYPE), [('P.mk', every(TYPE, body=lambda a: call(p, arrow(a, a))))])], 1)
    yield 'an index taken for a parameter', False, lambda d: d.need('Nat').inductive([
        ('P', arrow(NAT, TYPE), [('P.mk', every(NAT, body=lambda n: call(p, call(const('Nat.succ'), n))))])], 1)
    yield 'parameters that differ in a mutual block', False, lambda d: d.inductive([
        ('S', arrow(TYPE, TYPE), [('S.mk', every(TYPE, body=lambda a: call(const('S'), a)))]),
        ('P', arrow(PROP, TYPE), [('P.mk', every(PROP, body=lambda a: call(p, a)))])], 1)
    yield 'universes that differ in a mutual block', False, lambda d: d.inductive([
        ('S', TYPE, [('S.mk', const('S'))]), ('P', sort(up(ONE)), [('P.mk', arrow(const('S'), p))])])
    for owned in (False, True):
        yield f'a constructor of another family ({"with its own" if owned else "with the other"} motive)', False, lambda d, owned=owned: d.inductive([
            ('S', TYPE, [('S.mk', p)]), ('P', TYPE, [('P.mk', arrow(const('S'), p))])], owned=owned)


def contradictions():
    """What an invalid type is good for: a closed proof of False."""
    d = Library().need('False')
    t = const('T')
    d.family('T', TYPE, [('mk', [arrow(t, FALSE)])])
    refute = fun(t, body=lambda x: call(const('T.rec', ZERO), fun(t, body=lambda _: arrow(t, FALSE)),
                                       fun(arrow(t, FALSE), body=lambda f: f), x, x))
    d.theorem('contradiction', FALSE, call(refute, call(const('T.mk'), refute)))
    yield 'a type of its own refutations', d.encode()

    # The two proofs of T \/ True are equal, and the second recursor tells them apart.
    d = Library().need('False', 'Or', 'True', 'Nat', 'Eq')
    either = call(const('Or'), t, TRUE)
    d.family('T', PROP, [('mk', [either])], large=True)
    left = call(const('Or.inl'), t, TRUE, call(const('T.mk'), call(const('Or.inr'), t, TRUE, const('True.intro'))))
    right = call(const('Or.inr'), t, TRUE, const('True.intro'))

    def told(h):
        return call(const('T.rec_1', ONE), fun(t, body=lambda _: NAT), fun(either, body=lambda _: NAT),
                    fun(either, NAT, body=lambda *_: number(0)), fun(t, NAT, body=lambda *_: number(0)),
                    fun(TRUE, body=lambda _: number(1)), h)

    equal = call(const('Eq', ONE), NAT)
    d.theorem('merged', call(equal, number(0), number(1)), call(const('Eq.refl', ONE), NAT, told(left)))
    split = fun(NAT, body=lambda n: call(const('Nat.rec', ONE), fun(NAT, body=lambda _: PROP), TRUE, fun(NAT, PROP, body=lambda *_: FALSE), n))
    d.theorem('contradiction', FALSE, call(
        const('Eq.rec', ZERO, ONE), NAT, number(0), fun(NAT, lambda n: call(equal, number(0), n), body=lambda n, _: call(split, n)),
        const('True.intro'), number(1), const('merged')))
    yield 'a proof whose shape is revealed', d.encode()


def changed_records():
    """A valid block of two families with a container, and one change to its records at a time."""
    def build(change=None):
        d = Library().need('List', 'Nat')
        s, t, lists = const('S'), const('T'), const('List', ZERO)
        d.inductive([
            ('S', arrow(NAT, TYPE), [('S.leaf', call(s, number(0))),
                                     ('S.node', every(NAT, lambda n: call(s, n), t, body=lambda n, *_: call(s, call(const('Nat.succ'), n))))]),
            ('T', TYPE, [('T.mk', arrow(call(lists, t), call(s, number(1)), t, t))])], change=change)
        return d.encode()

    def swap(rows, key, i=0, j=1):
        rows[i][key], rows[j][key] = rows[j][key], rows[i][key]

    def rule(record, rec, i, change):
        rules = record['recs'][rec]['rules']
        rules[i] = change(*rules[i])

    def inside(t, f):
        return (*t[:3], inside(t[3], f)) if t[0] == 'lam' else f(t)

    yield 'as generated', build(), True
    changes = {
        'a rule without its last recursive call': lambda r: rule(r, 0, 1, lambda c, n, t: (c, n, inside(t, lambda b: b[1]))),
        'a rule that calls another recursor': lambda r: rule(r, 1, 0, lambda c, n, t: (c, n, inside(t, lambda b: call(b[1], call(
            const('S.rec', param('u')), *spine(b[2])[1]))))),
        'a rule with one field more': lambda r: rule(r, 0, 1, lambda c, n, t: (c, n + 1, t)),
        'a rule with one field less': lambda r: rule(r, 0, 1, lambda c, n, t: (c, n - 1, t)),
        'rules in another order': lambda r: r['recs'][0]['rules'].reverse(),
        'rules for each other': lambda r: r['recs'][0].update(rules=[
            (*a[:2], b[2]) for a, b in zip(r['recs'][0]['rules'], reversed(r['recs'][0]['rules']))]),
        'a missing rule': lambda r: r['recs'][0]['rules'].pop(),
        'types of recursors exchanged': lambda r: swap(r['recs'], 'type', 1, 2),
        'names of recursors exchanged': lambda r: swap(r['recs'], 'name', 1, 2),
        'one motive more': lambda r: r['recs'][0].update(numMotives=4),
        'one minor premise less': lambda r: r['recs'][0].update(numMinors=4),
        'an index taken for a parameter': lambda r: r['recs'][0].update(numParams=1, numIndices=0),
        'recursion by the type alone': lambda r: r['recs'][1].update(k=True),
        'a recursor without its universe': lambda r: r['recs'][1].update(levelParams=()),
        'a constructor with one field less': lambda r: r['ctors'][1].update(numFields=2),
        'a constructor with a parameter': lambda r: r['ctors'][1].update(numParams=1, numFields=2),
        'a constructor in another place': lambda r: swap(r['ctors'], 'cidx'),
        'a constructor of another type': lambda r: r['ctors'][0].update(induct='T'),
    }
    for label, change in changes.items():
        yield label, build(change), False


def signature():
    """Declarations of every kind, from which single proof steps can be built."""
    d = Library().need('Nat', 'Bool', 'True', 'Nonempty', 'Eq', 'List')
    d.family('Pair', TYPE, [('mk', [NAT, NAT])])
    d.family('Both', PROP, [('mk', [TRUE, TRUE])])
    d.family('Some', PROP, [('mk', [NAT, lambda p, n: call(p, n)])], [arrow(NAT, PROP)])
    d.family('Later', PROP, [('mk', [NAT, TRUE, lambda n, _: call(const('Eq', ONE), NAT, n, n)])])
    d.family('Box', sort(V), [('mk', [lambda a: a])], [sort(V)], levels=['v'])
    d.family('Chain', TYPE, [('mk', [NAT, const('Chain')])])
    d.family('At', TYPE, [('mk', [NAT], lambda n: [n])], [], [NAT])
    d.family('Typed', sort(up(ONE)), [('mk', [TYPE, lambda a: a])])
    d.define('Above', sort(up(up(up(U)))), sort(up(up(U))), ['u'])
    d.family('Lifted', const('Above', V), [('mk', [NAT])], levels=['v'])
    d.family('Char', TYPE, [('ofNat', [NAT])])
    d.family('String', TYPE, [('ofList', [call(const('List', ZERO), const('Char'))])])
    d.define('two', NAT, number(2))
    d.theorem('fact', TRUE, const('True.intro'))
    d.opaque('secret', NAT, number(3))
    d.axiom('given', NAT)
    d.define('same', every(sort(U), body=lambda a: arrow(a, a)), fun(sort(U), lambda a: a, body=lambda a, x: x), ['u'])

    def recurse(result, zero, step, n):
        return call(const('Nat.rec', ONE), fun(NAT, body=lambda _: result), zero, fun(NAT, result, body=step), n)

    d.define('isZero', arrow(NAT, BOOL), fun(NAT, body=lambda n: recurse(
        BOOL, const('Bool.true'), lambda *_: const('Bool.false'), n)))
    d.define('Nat.add', arrow(NAT, NAT, NAT), fun(NAT, NAT, body=lambda x, y: recurse(
        NAT, x, lambda _, z: call(const('Nat.succ'), z), y)))
    d.define('Nat.pred', arrow(NAT, NAT), fun(NAT, body=lambda n: recurse(NAT, number(0), lambda k, _: k, n)))
    d.define('Nat.sub', arrow(NAT, NAT, NAT), fun(NAT, NAT, body=lambda x, y: recurse(
        NAT, x, lambda _, z: call(const('Nat.pred'), z), y)))
    for name, empty in (('Nat.beq', False), ('Nat.ble', True)):
        yes, no = const('Bool.true'), const('Bool.false')
        test = arrow(NAT, BOOL)
        d.define(name, arrow(NAT, test), fun(NAT, body=lambda x: recurse(
            test, fun(NAT, body=lambda y: recurse(BOOL, yes, lambda *_: yes if empty else no, y)),
            lambda _, less: fun(NAT, body=lambda y: recurse(BOOL, no, lambda k, _: call(less, k), y)), x)))
    # A name promises nothing.
    d.define('Nat.mul', arrow(NAT, NAT, NAT), fun(NAT, NAT, body=lambda x, y: call(const('Nat.add'), y, y)))
    d.make_Quot()
    return d.encode()


def pages(data):
    """The same declarations as a sequence of documents with one each."""
    meta, *rows = data.splitlines(keepends=True)
    terms, secondary = [meta], []
    for row in rows:
        record = json.loads(row)
        if record.keys() & {'in', 'il', 'ie'}:
            terms.append(row)
        elif record.get('quot', {}).get('kind', 'type') != 'type':
            secondary.append(row)
        else:
            yield b''.join([*terms, *(secondary if 'quot' in record else []), row])


class Draw:
    """A random block over ordinary containers. It can break any of the conditions."""
    SORTS = {'Type': TYPE, 'Prop': PROP, 'TypeU': sort(up(U)), 'SortV': sort(V), 'Kind': const('Kind'),
             'Claim': const('Claim'), 'Type1': sort(up(ONE)), 'Max': sort(('max', ONE, V)), 'Imax': sort(('imax', ONE, V))}
    LEVELS = {'TypeU': ['u'], 'SortV': ['v'], 'Max': ['v'], 'Imax': ['v']}

    def __init__(self, seed):
        r = self.random = random.Random(seed)
        self.doc = Library().need('Nat', 'Bool')
        self.kind = self.pick(Type=10, Prop=8, TypeU=2, SortV=2, Kind=1, Claim=1, Type1=1, Max=1, Imax=1)
        self.prop = self.kind in ('Prop', 'Claim')
        if self.kind in ('Kind', 'Claim'):
            self.doc.need(self.kind)
        self.result, self.levels = self.SORTS[self.kind], self.LEVELS.get(self.kind, [])
        self.params = []
        if r.random() < .5:
            self.params.append(('type', sort(up(U)) if self.kind == 'TypeU' else TYPE))
            if r.random() < .2:
                self.params.append(('relation', lambda a, *_: arrow(a, a, PROP)))
        if r.random() < .25:
            self.params.append(('number', NAT))
        self.names = ['T' + s for s in r.choice([' ', ' ', ' ', 'ab', 'abc']).strip()] or ['T']
        # Some blocks use one kind of field again and again.
        self.habit = r.choice(['number', 'recursive', 'linked', 'spelled' if self.kind == 'Type' else 'linked'])
        kinds = ['number'] * 5 + ['truth'] * 2 + ['type'] * r.choice((0, 0, 1))
        self.indices = {n: r.choices(kinds, k=r.choice((0, 0, 0, 1, 1, 2))) for n in self.names}

    def pick(self, **weights):
        return self.random.choices(list(weights), weights.values())[0]

    def index(self, kind, known, inner):
        r = self.random
        if kind == 'truth':
            return r.choice([const('Bool.true'), const('Bool.false')])
        if kind == 'type':
            return inner() if r.random() < .5 else NAT
        numbers = [x for x, k in known if k == 'number']
        if not numbers or r.random() < .4:
            return number(r.randrange(3))
        n = r.choice(numbers)
        return call(const('Nat.succ'), n) if r.random() < .3 else n

    def occurrence(self, known, name=None, params=None):
        name = name or self.random.choice(self.names)
        params = [x for x, _ in known[:len(self.params)]] if params is None else params
        head = const(name, *map(param, self.levels))
        inner = {'number': number(0), 'truth': const('Bool.true'), 'type': NAT}
        return call(head, *params, *[self.index(k, known, lambda: call(head, *params, *[inner[j] for j in self.indices[name]]))
                                     for k in self.indices[name]])

    def container(self, known, deep=True):
        x = self.container(known, False) if deep and self.random.random() < .25 else self.occurrence(known)
        if self.prop:
            c = self.pick(And=4, Or=3, Holds=1, Riddle=1, Not=1)
            self.doc.need(c, 'True')
            if c in ('Riddle', 'Not'):
                return call(const(c), x)
            if c == 'Holds':
                return call(const(c), fun(NAT, body=lambda n: self.occurrence([*known, (n, 'number')])),
                            call(const('List.nil', ZERO), NAT))
            return call(const(c), x, self.random.choice([TRUE, x, self.occurrence(known)]))
        level = {'TypeU': U, 'Type1': ONE}.get(self.kind, ZERO)
        c = 'List' if self.kind not in ('Type', 'Kind', 'TypeU', 'Type1') else self.pick(List=3, Prod=2) if level != ZERO else self.pick(
            List=3, Prod=2, Vec=2, Even=1, Odd=1, Rose=1, Refuter=1, Sequence=1, Mystery=.5, Twice=.5, Forget=.5, Predicate=.5)
        self.doc.need('Even' if c == 'Odd' else c)
        if c == 'Prod':
            return call(const(c, level, level), x, self.occurrence(known))
        if c == 'Vec':
            return call(const(c), x, self.index('number', known, None))
        return call(const('List', level) if c == 'List' else const(c), x)

    def spelled(self, known):
        """The same container whenever it is asked for, as it is written or only as it evaluates."""
        self.doc.need('List', 'Twice')
        t = self.occurrence(known[:len(self.params)], self.names[0])
        pair, lists = call(const('Prod', ZERO, ZERO), t, t), const('List', ZERO)
        return self.random.choice([
            pair, call(lists, t), self.wrapped(pair), call(const('Twice'), t), call(fun(TYPE, body=lambda a: call(lists, a)), t),
            let(TYPE, t, lambda a: call(lists, a))])

    def linked(self, known):
        """A field whose type depends on an earlier field in more than a number, or one to depend on."""
        r, kind = self.random, {'Kind': TYPE, 'Claim': PROP}.get(self.kind, self.result)
        earlier = [(x, k) for x, k in known if isinstance(k, tuple)]
        if not earlier or r.random() < .4:
            what = r.choice(['same', 'pair', 'member'])
            if what == 'member':
                ty = self.container(known) if r.random() < .5 else self.occurrence(known)
                return ty, (what, ty)
            self.doc.need('Eq', 'Prod')
            n = self.index('number', known, None)
            return (same(n), (what, n)) if what == 'same' else (PAIR, (what,))
        x, (what, *of) = r.choice(earlier)
        if what == 'member':
            if self.prop or kind != TYPE:
                return NAT, 'number'
            ty, name = *of, r.choice(['Any', 'Short', 'At'])
            head, xs = spine(ty)
            self.doc.need(name)
            if name == 'Short':
                return (call(const(name), *xs, x) if head == const('List', ZERO) else call(const('Short'), ty, call(
                    const('List.nil', ZERO), ty))), None
            return call(const(name), ty, x), None
        ty = self.container(known) if r.random() < .3 else self.occurrence(known)
        return (along(kind, ty, *of, x) if what == 'same' else taken_apart(kind, ty, x)), None

    def wrapped(self, ty):
        if self.random.random() < .85:
            return ty
        kind = {'Kind': TYPE, 'Claim': PROP}.get(self.kind, self.result)
        return call(fun(kind, body=lambda x: x), ty) if self.random.random() < .5 else let(kind, ty, lambda x: x)

    def field(self, known):
        """The type of a field, and whether it can serve as an index."""
        weights = dict(number=5, truth=2, equation=1, map=1, recursive=6, function=3, container=4, containers=1,
                       negative=1, large=.6, erased=.4, other=.5, captured=.4)
        choice = self.pick(**{**weights, self.habit: 25})
        given = [x for x, _ in known]
        if choice in ('number', 'truth'):
            return (NAT if choice == 'number' else BOOL), choice
        if choice == 'equation':
            self.doc.need('Eq')
            return call(const('Eq', ONE), NAT, self.index('number', known, None), self.index('number', known, None)), None
        if choice == 'map':
            return arrow(NAT, self.random.choice([NAT, PROP])), None
        if choice == 'recursive':
            return self.wrapped(self.occurrence(known)), None
        if choice == 'function':
            return every(NAT, body=lambda n: self.wrapped(self.occurrence([*known, (n, 'number')]))), None
        if choice == 'container':
            return self.wrapped(self.container(known)), None
        if choice == 'linked':
            return self.linked(known)
        if choice == 'spelled':
            return self.spelled(known), None
        if choice == 'containers':
            return every(NAT, body=lambda n: self.container([*known, (n, 'number')])), None
        if choice == 'negative':
            return arrow(self.occurrence(known), self.occurrence(known) if self.prop or self.random.random() < .5 else NAT), None
        if choice == 'large':
            return self.random.choice([TYPE, PROP, arrow(NAT, TYPE)]), None
        if choice == 'erased':
            return call(fun(PROP if self.prop else TYPE, body=lambda _: NAT), self.occurrence(known)), 'number'
        if choice == 'other' and self.params and self.params[-1][0] == 'number':
            n = len(self.params)
            return self.occurrence(known, params=[*given[:n - 1], call(const('Nat.succ'), given[n - 1])]), None
        if choice == 'other' and self.params and self.kind != 'TypeU':
            return self.occurrence(known, params=[arrow(given[0], given[0]), *given[1:len(self.params)]]), None
        if choice == 'captured' and self.kind == 'Type' and known[len(self.params):] and any(self.indices.values()):
            self.doc.need('List')
            return call(const('List', ZERO), self.occurrence(known, self.random.choice([n for n in self.names if self.indices[n]]))), None
        return NAT, 'number'

    def constructor(self, name):
        fields = self.random.choice((0, 1, 1, 2, 2, 3, 4))

        def go(i, known):
            if i < len(self.params):
                kind, ty = self.params[i]
                ty = ty(*[x for x, _ in known]) if callable(ty) else ty
                return bind('pi', f'p{i}', ty, lambda x: go(i + 1, [*known, (x, kind)]))
            if i < len(self.params) + fields:
                ty, kind = self.field(known)
                return bind('pi', f'x{i}', ty, lambda x: go(i + 1, [*known, (x, kind)]))
            return self.occurrence(known, name if self.random.random() < .98 else None)
        return go(0, [])

    def write(self, change=None, **forced):
        kinds = {'number': NAT, 'truth': BOOL, 'type': TYPE}
        types = [(n, every(*[ty for _, ty in self.params], *[kinds[k] for k in self.indices[n]], body=lambda *_: self.result),
                  [(f'{n}.c{i}', self.constructor(n)) for i in range(self.random.choice((0, 1, 1, 1, 2, 2, 3)))])
                 for n in self.names]
        block = self.doc.inductive(types, len(self.params), self.levels, change=change, **forced)
        return block, self.doc.encode()


def random_exports(seed, count, accepts):
    """Yield a label, an export and the verdict of a reference, which is asked about each."""
    for i in range(count):
        at = f'{seed}/{i}'

        def case(what, **forced):
            block, data = Draw(at).write(**forced)
            good = accepts(data)
            return block, [] if good is None else [(f'random block {at}{what}', data, good)]

        block, cases = case('')
        yield from cases
        if not block.large:
            yield from case(', taken apart', large=True)[1]
        if not block.unique:
            yield from case(', unique', unique=True)[1]
        yield from case(', evaluated', uncover=True)[1]


def reference(checker):
    """The verdict of `leanchecker --from-export`, which needs a file.

    It adds constants in the order of their dependencies, and overlooks those that only the type of
    another family of a block mentions. It has no verdict then."""
    def accepts(data):
        with tempfile.NamedTemporaryFile(suffix='.ndjson') as f:
            f.write(data)
            f.flush()
            p = subprocess.run([checker, '--from-export', f.name], capture_output=True, timeout=120)
        return None if b'unknown constant' in p.stdout else p.returncode == 0
    return accepts


def main():
    parser = argparse.ArgumentParser(description='Compare verdicts on random inductive types with those of a reference.')
    parser.add_argument('binary', type=Path)
    parser.add_argument('checker', type=Path, help='leanchecker, whose verdict counts')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--count', type=int, default=1000)
    args = parser.parse_args()
    binary, seen, wrong = args.binary.resolve(strict=True), [0, 0], 0

    def verdict(case):
        label, data, good = case
        return label, good, subprocess.run([binary, '--lang', 'lean', '--profile', 'open', '-'],
                                           input=data, capture_output=True, timeout=120).returncode

    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        for label, good, code in pool.map(verdict, random_exports(args.seed, args.count, reference(args.checker))):
            seen[good] += 1
            if (code == 0) != good or code > 2:
                wrong += 1
                print(f'WRONG {label}: {"valid" if good else "invalid"}, exit {code}')
    print(f'{"FAIL" if wrong else "PASS"}: {seen[1]} valid and {seen[0]} invalid blocks, {wrong} wrong')
    return bool(wrong)


if __name__ == '__main__':
    sys.exit(main())
