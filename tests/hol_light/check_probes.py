#!/usr/bin/env python3
"""Check the HOL Light kernel against a second one, written here, on generated streams.

fuzz_gen writes streams of kernel operations that aim at the side conditions of
the rules. Many of the operations must be refused. The class Theory below
decides every record on its own. Its terms have numbers in the place of bound
variables, so terms that differ in the names of these variables are the same
object, and a substitution cannot capture.

The command `cetta --lang hol` must agree:

- The operations that hold form a proof. After each theorem the proof states
  its hypotheses, its conclusion and the axioms that it rests on.
- An operation that does not hold is appended to the proof so far. That stream
  must be refused at this operation.
"""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

NAME, TYVAR, TYAPP, VAR, CONST, COMB, ABS = range(0x01, 0x08)
REFL, TRANS, MK_COMB, ABS_RULE, BETA, ASSUME, EQ_MP, DEDUCT, INST_TYPE, INST = range(0x10, 0x1a)
NEW_TYPE, NEW_CONSTANT, NEW_AXIOM, NEW_DEFINITION, NEW_TYPEDEF = range(0x20, 0x25)
EXPECT_AXIOMS, EXPECT_ALPHA, END = 0x34, 0x35, 0x7f

# Operands in the order of the encoding: an id of a name, type, term or theorem, a number (u), bytes
# (b), and lists. The second field is the space in which a record defines its result.
LAYOUT = {
    NAME: ('b', 'N'), TYVAR: ('N', 'Y'), TYAPP: ('N*Y', 'Y'), VAR: ('NY', 'T'), CONST: ('NY', 'T'),
    COMB: ('TT', 'T'), ABS: ('TT', 'T'), REFL: ('T', 'H'), TRANS: ('HH', 'H'), MK_COMB: ('HH', 'H'),
    ABS_RULE: ('TH', 'H'), BETA: ('T', 'H'), ASSUME: ('T', 'H'), EQ_MP: ('HH', 'H'), DEDUCT: ('HH', 'H'),
    INST_TYPE: ('%YYH', 'H'), INST: ('%TTH', 'H'), NEW_TYPE: ('Nu', ''), NEW_CONSTANT: ('NY', ''),
    NEW_AXIOM: ('T', 'H'), NEW_DEFINITION: ('T', 'H'), NEW_TYPEDEF: ('NNNH', 'HH'),
    EXPECT_AXIOMS: ('H*H', ''), EXPECT_ALPHA: ('H*TT', ''),
}


class Refused(Exception):
    pass


def need(condition):
    if not condition:
        raise Refused


# ---- types and terms -----------------------------------------------------------

class Node:
    """A type or a term. Equal ones are the same object."""
    __slots__ = ('kind', 'parts', 'type', 'frees', 'tyvars')
    known = {}

    def __new__(cls, kind, *parts):
        key = (kind, *(id(p) if isinstance(p, Node) else p for p in parts))
        node = cls.known.get(key)
        if node is None:
            node = cls.known[key] = object.__new__(cls)
            node.kind, node.parts = kind, parts
            node.type = TYPE_OF[kind](*parts) if kind in TYPE_OF else None
            inner = [p for p in parts if isinstance(p, Node)]
            node.frees = frozenset([node]) if kind == 'free' else frozenset().union(*(p.frees for p in inner))
            node.tyvars = frozenset([node]) if kind == 'tyvar' else frozenset().union(*(p.tyvars for p in inner))
        return node


# Terms: the free and the constant have a name and a type, a bound variable the number of binders
# between it and its own, and a type. A lambda is ('lam', type of the variable, body).
TYPE_OF = {
    'free': lambda name, ty: ty, 'const': lambda name, ty: ty, 'bound': lambda index, ty: ty,
    'app': lambda f, x: f.type.parts[2], 'lam': lambda ty, body: fun(ty, body.type),
}
BOOL = Node('tyapp', 'bool')


def fun(a, b):
    return Node('tyapp', 'fun', a, b)


def app(f, x):
    need(f.type.parts[0] == 'fun' and f.type.kind == 'tyapp' and f.type.parts[1] is x.type)
    return Node('app', f, x)


def equation(left, right):
    need(left.type is right.type)
    eq = Node('const', '=', fun(left.type, fun(left.type, BOOL)))
    return Node('app', Node('app', eq, left), right)


def sides(term):
    need(term.kind == 'app' and term.parts[0].kind == 'app')
    eq = term.parts[0].parts[0]
    need(eq.kind == 'const' and eq.parts[0] == '=')
    return term.parts[0].parts[1], term.parts[1]


def bind(variable, body):
    """The lambda that binds the free variable in the body."""
    done = {}

    def go(t, depth):
        if t is variable:
            return Node('bound', depth, t.type)
        if variable not in t.frees:
            return t
        if (t, depth) not in done:
            done[t, depth] = (Node('app', go(t.parts[0], depth), go(t.parts[1], depth)) if t.kind == 'app'
                              else Node('lam', t.parts[0], go(t.parts[1], depth + 1)))
        return done[t, depth]
    return Node('lam', variable.type, go(body, 0))


def replace(term, by):
    """The term with each free variable of `by` replaced at once."""
    done = {}

    def go(t):
        if t.kind == 'free':
            return by.get(t, t)
        if t.kind not in ('app', 'lam') or not any(v in t.frees for v in by):
            return t
        if t not in done:
            done[t] = (Node('app', go(t.parts[0]), go(t.parts[1])) if t.kind == 'app'
                       else Node('lam', t.parts[0], go(t.parts[1])))
        return done[t]
    return go(term)


def retype(node, by):
    """The type or term with each type variable of `by` replaced at once."""
    done = {}

    def go(t):
        if not isinstance(t, Node) or not t.tyvars:
            return t
        if t.kind == 'tyvar':
            return by.get(t, t)
        if t not in done:
            done[t] = Node(t.kind, *map(go, t.parts))
        return done[t]
    return go(node)


def instance(general, ty, found):
    """Whether ty is an instance of the general type."""
    if general.kind == 'tyvar':
        return found.setdefault(general, ty) is ty
    return (ty.kind == 'tyapp' and ty.parts[0] == general.parts[0] and len(ty.parts) == len(general.parts)
            and all(instance(g, t, found) for g, t in zip(general.parts[1:], ty.parts[1:])))


# ---- the kernel ----------------------------------------------------------------

class Theorem:
    def __init__(self, hyps, concl, axioms=frozenset()):
        self.hyps, self.concl, self.axioms = frozenset(hyps), concl, axioms


class Theory:
    """Decides one record after the other. A record has the values of its operands."""

    def __init__(self):
        a = Node('tyvar', 'A')
        self.types = {'bool': 0, 'fun': 2}
        self.constants = {'=': fun(a, fun(a, BOOL))}

    def declare(self, name, ty):
        need(name not in self.constants)
        self.constants[name] = ty
        return Node('const', name, ty)

    def name(self, data):
        return data.decode()

    # Syntax. A term comes with the parts that it was written with: BETA asks for the variable of a lambda.
    def tyvar(self, name):
        return Node('tyvar', name)

    def tyapp(self, name, args):
        need(self.types.get(name) == len(args))
        return Node('tyapp', name, *args)

    def var(self, name, ty):
        return Node('free', name, ty), None

    def const(self, name, ty):
        need(name in self.constants and instance(self.constants[name], ty, {}))
        return Node('const', name, ty), None

    def comb(self, f, x):
        return app(f[0], x[0]), (f, x)

    def abs(self, v, body):
        need(v[0].kind == 'free')
        return bind(v[0], body[0]), (v, body)

    # The ten rules.
    def refl(self, t):
        return Theorem((), equation(t[0], t[0]))

    def trans(self, first, second):
        (left, middle), (other, right) = sides(first.concl), sides(second.concl)
        need(middle is other)
        return Theorem(first.hyps | second.hyps, equation(left, right), first.axioms | second.axioms)

    def mk_comb(self, functions, arguments):
        (f, g), (x, y) = sides(functions.concl), sides(arguments.concl)
        return Theorem(functions.hyps | arguments.hyps, equation(app(f, x), app(g, y)),
                       functions.axioms | arguments.axioms)

    def abs_rule(self, v, th):
        left, right = sides(th.concl)
        need(v[0].kind == 'free' and not any(v[0] in h.frees for h in th.hyps))
        return Theorem(th.hyps, equation(bind(v[0], left), bind(v[0], right)), th.axioms)

    def beta(self, t):
        # The redex applies a lambda to the very variable that it binds.
        need(t[0].kind == 'app')
        function, argument = t[1]
        need(function[0].kind == 'lam')
        v, body = function[1]
        need(v[0] is argument[0])
        return Theorem((), equation(t[0], body[0]))

    def assume(self, t):
        need(t[0].type is BOOL)
        return Theorem((t[0],), t[0])

    def eq_mp(self, eq, th):
        left, right = sides(eq.concl)
        need(left is th.concl)
        return Theorem(eq.hyps | th.hyps, right, eq.axioms | th.axioms)

    def deduct(self, first, second):
        return Theorem((first.hyps - {second.concl}) | (second.hyps - {first.concl}),
                       equation(first.concl, second.concl), first.axioms | second.axioms)

    def inst_type(self, pairs, th):
        # A key that is no variable has no effect. Of two pairs with one key the first counts.
        by = {key: new for new, key in reversed(pairs) if key.kind == 'tyvar'}
        return Theorem((retype(h, by) for h in th.hyps), retype(th.concl, by), th.axioms)

    def inst(self, pairs, th):
        need(all(x[0].kind == 'free' and x[0].type is t[0].type for t, x in pairs))
        by = {x[0]: t[0] for t, x in reversed(pairs)}
        return Theorem((replace(h, by) for h in th.hyps), replace(th.concl, by), th.axioms)

    # Extensions of the theory.
    def new_type(self, name, arity):
        need(name not in self.types)
        self.types[name] = arity

    def new_constant(self, name, ty):
        self.declare(name, ty)

    def new_axiom(self, t):
        need(t[0].type is BOOL)
        th = Theorem((), t[0])
        th.axioms = frozenset([th])
        return th

    def new_definition(self, t):
        left, right = sides(t[0])
        need(left.kind == 'free' and not right.frees and right.tyvars <= left.type.tyvars)
        return Theorem((), equation(self.declare(*left.parts), right))

    def new_typedef(self, name, to_new, to_old, th):
        need(not th.hyps and th.concl.kind == 'app' and name not in self.types)
        need(to_new != to_old and not {to_new, to_old} & set(self.constants))
        predicate, witness = th.concl.parts
        need(not predicate.frees)
        parameters = sorted(predicate.tyvars, key=lambda v: v.parts[0].encode())
        self.types[name] = len(parameters)
        old, new = witness.type, Node('tyapp', name, *parameters)
        make, take = self.declare(to_new, fun(old, new)), self.declare(to_old, fun(new, old))
        a, r = Node('free', 'a', new), Node('free', 'r', old)
        return (Theorem((), equation(app(make, app(take, a)), a), th.axioms),
                Theorem((), equation(app(predicate, r), equation(app(take, app(make, r)), r)), th.axioms))


DECIDE = {
    NAME: Theory.name, TYVAR: Theory.tyvar, TYAPP: Theory.tyapp, VAR: Theory.var, CONST: Theory.const,
    COMB: Theory.comb, ABS: Theory.abs, REFL: Theory.refl, TRANS: Theory.trans, MK_COMB: Theory.mk_comb,
    ABS_RULE: Theory.abs_rule, BETA: Theory.beta, ASSUME: Theory.assume, EQ_MP: Theory.eq_mp,
    DEDUCT: Theory.deduct, INST_TYPE: Theory.inst_type, INST: Theory.inst, NEW_TYPE: Theory.new_type,
    NEW_CONSTANT: Theory.new_constant, NEW_AXIOM: Theory.new_axiom,
    NEW_DEFINITION: Theory.new_definition, NEW_TYPEDEF: Theory.new_typedef,
}
# These always hold.
TOTAL = {NAME, TYVAR, VAR, REFL, DEDUCT, INST_TYPE}


# ---- streams -------------------------------------------------------------------

def number(n):
    out = bytearray()
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    return bytes([*out, n])


def read(data):
    """The header of a stream, and its records as (operation, operands)."""
    at = 40  # behind the magic word and the digest of the kernel's source

    def take():
        nonlocal at
        n = shift = 0
        while True:
            byte = data[at]
            at += 1
            n |= (byte & 127) << shift
            shift += 7
            if byte < 128:
                return n

    for _ in 'version', 'profile', 'policy', 'flags':
        take()
    header, records = data[:at], []
    while data[at] != END:
        op, operands = data[at], []
        at += 1
        kinds = iter(LAYOUT[op][0])
        for kind in kinds:
            if kind == 'b':
                size = take()
                operands.append(data[at:at + size])
                at += size
            elif kind == '*':
                next(kinds)
                operands.append([take() for _ in range(take())])
            elif kind == '%':
                next(kinds), next(kinds)
                operands.append([(take(), take()) for _ in range(take())])
            else:
                operands.append(take())
        records.append((op, operands))
    return header, records


def each(op, operands, change):
    """The operands of a record with change(space, id) in the place of every id."""
    out, kinds = [], iter(LAYOUT[op][0])
    for kind, x in zip(kinds, operands):
        if kind == '*':
            space = next(kinds)
            x = [change(space, i) for i in x]
        elif kind == '%':
            left, right = next(kinds), next(kinds)
            x = [(change(left, i), change(right, j)) for i, j in x]
        elif kind not in 'bu':
            x = change(kind, x)
        out.append(x)
    return out


def encode(op, operands):
    out = bytearray([op])
    for x in operands:
        if isinstance(x, int):
            out += number(x)
            continue
        out += number(len(x))
        if isinstance(x, bytes):
            out += x
        for item in x if isinstance(x, list) else ():
            out += b''.join(map(number, item)) if isinstance(item, tuple) else number(item)
    return bytes(out)


class Stream:
    """A proof that is written record by record. The first refusal ends its replay."""

    def __init__(self, header):
        self.data, self.sum, self.records = bytearray(), FNV_BASIS, 0
        flags = 0  # Replay goes on after a refusal if the lowest bit is set.
        self.append(header[:-1] + bytes([flags]))
        self.next, self.written, self.names = dict.fromkeys('NYTH', 0), {}, {}

    def append(self, data):
        self.data += data
        self.sum = checksum(self.sum, data)

    def finish(self, last=b''):
        """The whole stream, with one more record if there is one. This proof stays as it is."""
        end = bytes([END]) + number(self.records + bool(last)) + checksum(self.sum, last).to_bytes(8, 'little')
        return bytes(self.data) + last + end

    def add(self, op, *operands):
        """Write a record. Gives the id of its first result."""
        self.append(encode(op, operands))
        self.records += 1
        spaces = LAYOUT[op][1]
        if spaces:
            self.next[spaces[0]] += len(spaces)
            return self.next[spaces[0]] - len(spaces)

    def name(self, text):
        if text not in self.names:
            self.names[text] = self.add(NAME, text.encode())
        return self.names[text]

    def syntax(self, node):
        """The id of a type, or of a term whose bound variables all have their lambda in it."""
        if node not in self.written:
            kind, parts = node.kind, node.parts
            if kind == 'tyvar':
                made = self.add(TYVAR, self.name(parts[0]))
            elif kind == 'tyapp':
                name = self.name(parts[0])
                made = self.add(TYAPP, name, [self.syntax(p) for p in parts[1:]])
            elif kind in ('free', 'const'):
                name, ty = self.name(parts[0]), self.syntax(parts[1])
                made = self.add(VAR if kind == 'free' else CONST, name, ty)
            elif kind == 'app':
                f, x = self.syntax(parts[0]), self.syntax(parts[1])
                made = self.add(COMB, f, x)
            else:
                # The height tells this variable from those of the lambdas inside and around it. No
                # variable of a generated stream begins with an underscore.
                variable = Node('free', f'_{height(node)}', parts[0])
                v, body = self.syntax(variable), self.syntax(opened(parts[1], variable))
                made = self.add(ABS, v, body)
            self.written[node] = made
        return self.written[node]


FNV_BASIS = 0xcbf29ce484222325


def checksum(state, data):
    for byte in data:
        state = (state ^ byte) * 0x100000001b3 & 0xffffffffffffffff
    return state


HEIGHTS = {}


def height(term):
    if term.kind not in ('app', 'lam'):
        return 0
    if term not in HEIGHTS:
        HEIGHTS[term] = 1 + max(height(p) for p in term.parts if p.type is not None)
    return HEIGHTS[term]


def opened(body, variable):
    """The body of a lambda with the free variable in the place of the bound one."""
    done = {}

    def go(t, depth):
        if t.kind == 'bound' and t.parts[0] == depth:
            return variable
        if t.kind not in ('app', 'lam'):
            return t
        if (t, depth) not in done:
            done[t, depth] = (Node('app', go(t.parts[0], depth), go(t.parts[1], depth)) if t.kind == 'app'
                              else Node('lam', t.parts[0], go(t.parts[1], depth + 1)))
        return done[t, depth]
    return go(body, 0)


# ---- the comparison ------------------------------------------------------------

class Judge:
    """Decides the records of a stream and writes those that hold, with statements of their results."""

    def __init__(self, data):
        header, records = read(data)
        self.theory, self.proof = Theory(), Stream(header)
        # What an id of the given stream stands for: a value and its id in the proof. None if the
        # operation did not hold.
        self.known = {space: [] for space in 'NYTH'}
        self.axioms = {}   # the id in the proof of each axiom's theorem
        self.refused = []  # the number of records before an operation that does not hold, and the stream up to it
        self.counts = Counter()
        for op, operands in records:
            self.record(op, operands)

    def record(self, op, operands):
        results, used = LAYOUT[op][1], []
        each(op, operands, lambda space, i: used.append(self.known[space][i]))
        if None in used:
            return self.give(op, [None] * len(results), 'dependent')
        ids = each(op, operands, lambda space, i: self.known[space][i][1])
        try:
            made = DECIDE[op](self.theory, *each(op, operands, lambda space, i: self.known[space][i][0]))
        except Refused:
            self.refused.append((self.proof.records, self.proof.finish(encode(op, ids))))
            return self.give(op, [None] * len(results), 'refused')
        first = self.proof.add(op, *ids)
        values = made if op == NEW_TYPEDEF else [made][:len(results)]
        self.give(op, [(value, first + i) for i, value in enumerate(values)], 'accepted')
        if op == NEW_AXIOM:
            self.axioms[made] = first
        if 'H' in results:
            for i, theorem in enumerate(values):
                self.state(first + i, theorem)

    def give(self, op, results, verdict):
        for space, result in zip(LAYOUT[op][1], results, strict=True):
            self.known[space].append(result)
        self.counts[verdict, op] += 1

    def state(self, at, theorem):
        hyps, concl = [self.proof.syntax(h) for h in theorem.hyps], self.proof.syntax(theorem.concl)
        self.proof.add(EXPECT_ALPHA, at, hyps, concl)
        self.proof.add(EXPECT_AXIOMS, at, [self.axioms[a] for a in theorem.axioms])


def on_axioms(header):
    """What the generator leaves out: each rule, and a new type, from theorems that rest on different axioms."""
    s = Stream(header)
    a, b = Node('tyvar', 'A'), Node('tyvar', 'B')
    x, y, z, p = (Node('free', name, BOOL) for name in 'xyzp')
    f, g = (Node('free', name, fun(BOOL, a)) for name in 'fg')
    first, second, functions, premise, witness = (
        s.add(NEW_AXIOM, s.syntax(t))
        for t in (equation(x, y), equation(y, z), equation(f, g), x, app(bind(p, equation(p, p)), y)))
    joined = s.add(TRANS, first, second)
    s.add(MK_COMB, functions, joined)
    s.add(EQ_MP, first, premise)
    s.add(DEDUCT, functions, joined)
    s.add(ABS_RULE, s.syntax(p), joined)
    s.add(INST, [(s.syntax(p), s.syntax(x))], joined)
    s.add(INST_TYPE, [(s.syntax(b), s.syntax(a))], functions)
    s.add(NEW_TYPEDEF, s.name('new'), s.name('make'), s.name('take'), witness)
    return s.finish()


def compare(run, data):
    """Compare what run says of this stream. Gives how often each operation held and failed."""
    judge = Judge(data)

    def expect(what, stream, code, message):
        p = run(stream)
        if p.returncode != code or not (p.stderr.startswith(message) if message else p.stderr == b''):
            raise ValueError(f'{what}: exit {p.returncode}, {p.stderr[:200]!r}')
        return p.stderr.split()

    expect('the operations that hold', judge.proof.finish(), 0, b'')
    for before, stream in judge.refused:
        where = expect(f'the operation after {before} records', stream, 1, b'(hol:refused ')[-1]
        if where != b'%d)' % before:
            raise ValueError(f'the operation after {before} records: refused after {where[:-1].decode()}')
    if judge.refused:
        # The replay of the given stream goes on after a refusal, but it is no proof.
        expect('the whole stream', data, 1, b'(hol:refused "probe stream contains refused records")')
    return judge.counts


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('generator', type=Path)
    args = parser.parse_args()
    binary, generator = args.binary.resolve(strict=True), args.generator.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work:
        file = Path(work) / 'probe.hrs'

        def run(data):
            file.write_bytes(data)
            return subprocess.run([binary, '--lang', 'hol', '--profile', 'open', '--count-only', file],
                                  capture_output=True, timeout=60)

        total = Counter()
        for seed in range(1, 33):
            subprocess.run([generator, str(seed), '800', file], check=True)
            data = file.read_bytes()
            total.update(compare(run, data))
        total.update(compare(run, on_axioms(read(data)[0])))
    for op in DECIDE:
        for verdict in ('accepted',) if op in TOTAL else ('accepted', 'refused'):
            if not total[verdict, op]:
                raise ValueError(f'no operation {op:#04x} was {verdict}')
    sums = Counter()
    for (verdict, _), n in total.items():
        sums[verdict] += n
    print('PASS two HOL Light kernels on', ', '.join(f'{n} {verdict}' for verdict, n in sums.items()), 'operations')


if __name__ == '__main__':
    main()
