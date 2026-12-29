"""Round-trip Lean receipts between producer, consumer and the stock checker."""
import argparse
import csv
from collections import Counter
import json
import mmap
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import time

from perf_ladder import NDJSONBuilder

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_proof_documents import INPUTS, ROOT, digest, lean_cases
sys.path.insert(0, str(ROOT / 'tools'))
import nested_inductives as nested


# Receipt regressions are keyed by input identity. The verdict gate in
# check_proof_documents.py always covers all 140 positive inputs.
PERFORMANCE_RECEIPTS = {
    'args-before-unfold', 'church-numerals', 'discarded-argument', 'discarded-argument-match',
    'folded-constant-first', 'folded-constant-last', 'identical-nesting',
    'irrelevance-before-evaluation', 'irrelevance-refutes', 'let-fold', 'let-ladder',
    'proj-app-lazy-delta', 'proj-applied-struct', 'proj-cheap-struct', 'proj-lazy-struct',
    'proj-stuck-struct', 'repeated-subproblem', 'unfold-before-literal',
    'unfold-before-literal-fallback', 'unroll-versus-evaluate',
}


def receipt_cases(arena, extended):
    cases = list(lean_cases(arena))
    if digest((name, h) for name, _, _, h in cases) != INPUTS['lean']:
        raise ValueError('Arena input set changed')
    required = {'good/perf/' + name + '.ndjson' for name in PERFORMANCE_RECEIPTS}
    families = ('good/tutorial/', 'good/bugs/', 'good/other/', 'good/corner-cases/')
    selected = [row for row in cases if not row[2] or row[0].startswith('good/tutorial/') or
                extended and (row[0].startswith(families) or row[0] in required)]
    if sum(r[2] for r in selected) != (123 if extended else 94) or sum(not r[2] for r in selected) != 98:
        raise ValueError('receipt workload changed')
    return selected


def packets(data):
    pos, = struct.unpack_from('<I', data, 24)
    while data[pos]:
        width = (0, 1, 2, 4)[data[pos] >> 6]
        size = int.from_bytes(data[pos+1:pos+width+1], 'little')
        if not width or size <= width or pos + size + 5 > len(data):
            raise ValueError('bad packet')
        yield pos, data[pos] & 63
        pos += size


def cite_public(data):
    """Replace the second proof by a citation of the first identical public claim."""
    symbols = re.findall(r'^term (\w+)', (ROOT/'lib/proof/Lean.mm0').read_text(), re.M)
    term, ref, thm = 0x10, 0x12, 0x14

    def cmd(op, i):
        if not 0 <= i < 256:
            raise ValueError(i)
        return bytes([op | 64, i])

    def build(name, save=False):
        return cmd(term + save, symbols.index(name))

    # One world argument, then the claim eq E zero empty Prop Prop Type.
    first, = struct.unpack_from('<I', data, 12)
    body = (cmd(ref, 0) * 2 + build('zero') + build('empty') + build('base', True) +
            build('univ', True) + cmd(ref, 2) + cmd(ref, 1) + build('succ') +
            build('univ') + build('eq') + cmd(thm, first-2) + bytes(1))
    pos, tag = list(packets(data))[-1]
    if tag != 6:
        raise ValueError('expected theorem')
    return data[:pos] + cmd(tag, len(body)+2) + body + bytes(5)


def repeated(meta):
    rows = [{'il': 1, 'succ': 0}, {'ie': 0, 'sort': 1}, {'ie': 1, 'sort': 0}]
    for i, name in enumerate(('firstProp', 'secondProp'), 1):
        rows.extend([{'in': i, 'str': {'pre': 0, 'str': name}},
                     {'def': {'name': i, 'levelParams': [], 'hints': 'opaque', 'safety': 'safe',
                              'all': [i], 'type': 0, 'value': 1}}])
    return meta + b''.join(json.dumps(r).encode() + b'\n' for r in rows)


def returning_a_function(valid, *, inline=False):
    """The original binder prefix ends before the lambda supplied by the caller."""
    b = NDJSONBuilder()
    prop, x = b.sort(0), b.bvar(0)
    family = b.pi('P', prop, prop)
    identity = b.lam('X', prop, x)
    if inline:
        # Open two lambdas simultaneously. The returned function still
        # has to be applied to the last argument in the original scope.
        select = b.lam('f', family, b.lam('unused', prop, b.bvar(1)))
        fn = b.apps(select, identity, b.bvar(2))
    else:
        b.add_def('forward', b.pi('f', family, family), b.lam('f', family, x))
        fn = b.apps(b.const('forward'), identity)
    # Given Q P : Prop and h : P, return h at forward (fun X => X) P.
    # Changing P to Q must fail even though both variables have type Prop.
    claim = b.apps(fn, b.bvar(1 if valid else 2))
    b.add_thm('test', b.pi('Q', prop, b.pi('P', prop, b.pi('h', x, claim))),
              b.lam('Q', prop, b.lam('P', prop, b.lam('h', x, x))))
    return b.encode()


def closed_result(valid):
    """A closed global's function type can reuse the outer binder name."""
    b = NDJSONBuilder()
    prop, x = b.sort(0), b.bvar(0)
    family = b.pi('P', prop, prop)
    b.add_def('keep', family, b.lam('P', prop, x))
    b.add_def('drop', b.pi('Q', prop, family), b.lam('Q', prop, b.const('keep')))
    body = b.pi('h', x, b.bvar(1)) if valid else x
    b.add_def('testProp', prop, b.pi('P', prop, body))
    p = b.const('testProp')
    b.add_thm('test', b.apps(b.const('drop'), p, p), b.lam('P', prop, b.lam('h', x, x)))
    return b.encode()


def dependent_projection(valid):
    """The second projection of p must inhabit the family at p's first field."""
    import inductive_blocks as b

    d = b.Document()
    params = (b.TYPE, lambda a: b.arrow(a, b.TYPE))
    fields = [lambda a, _: a, lambda _, f, x: b.call(f, x)]
    d.family('Pack', b.TYPE, [('mk', fields)], params)
    scope = (*params, lambda a, f: b.call(b.const('Pack'), a, f))
    d.define('select', b.every(*scope, body=lambda _, f, p: b.call(f, b.project('Pack', 0, p))),
             b.fun(*scope, body=lambda _a, _f, p: b.project('Pack', 1 if valid else 0, p)))
    return d.encode()


def check_projection_motive(text):
    """Check the public equation independently of the producer and consumer."""
    def apply(head, *args):
        for arg in args:
            head = f'(app {head} {arg})'
        return head

    # x0 is the first parameter, x1 is a family over it and x2 is the
    # original pair. Inside the second motive the receiver is now x3.
    pack = name_term(('Pack',))
    rec = name_term(('Pack', 'rec'))
    carrier = apply(f'(constant {pack} nil)', 'x0', 'x1')
    first = apply(f'(constant {rec} (cons (succ base) nil))', 'x0', 'x1',
                  f'(lam x4 {carrier} x0)', '(lam x4 x0 (lam x5 (app x1 x4) x4))', 'x3')
    second = f'(lam x3 {carrier} (app x1 {first}))'
    if ' '.join(text.split()).count(second) != 1:
        raise AssertionError('the dependent motive lost its receiver or captured a parameter')


def recursive_major(valid=True, *, helper="hiddenCase", opaque=False, under_binder=False):
    """The constructor's proof field uses a helper outside the final claim's world."""
    import inductive_blocks as b

    d = b.Library().need("Eq", "Bool", "Nat", "False")
    d.lines[0] = json.dumps({"meta": {"format": {"version": "3.1.0"}, "lean": {"version": "4.37.1"}}})

    def at(i):
        return b.call(b.const("Down"), i)

    def field(i):
        return b.arrow(b.FALSE, at(i))

    d.family("Down", b.PROP, [("mk", [b.NAT, field], lambda i, _: [i])], indices=[b.NAT])
    d.theorem(helper, b.every(b.NAT, body=field), b.fun(b.NAT, b.FALSE,
        body=lambda i, x: b.call(b.const("False.rec", b.ZERO), b.fun(b.FALSE, body=lambda _: at(i)), x)))
    major = b.fun(b.NAT, body=lambda i: b.call(b.const("Down.mk"), i, b.call(b.const(helper), i)))
    (d.opaque if opaque else d.theorem)("evidence", b.every(b.NAT, body=at), major)
    motive = b.fun(b.NAT, at, body=lambda *_: b.BOOL)
    t = b.const("Bool.true")
    step = b.fun(b.NAT, field, b.arrow(b.FALSE, b.BOOL), body=lambda *_: t if valid else b.const("Bool.false"))

    def goal(i):
        value = b.call(b.const("Down.rec", b.ONE), motive, step, i, b.call(b.const("evidence"), i))
        return b.call(b.const("Eq", b.ONE), b.BOOL, value, t)

    refl = b.call(b.const("Eq.refl", b.ONE), b.BOOL, t)
    if under_binder:
        d.theorem("probe", b.every(b.NAT, body=goal), b.fun(b.NAT, body=lambda _: refl))
    else:
        d.theorem("probe", goal(b.const("Nat.zero")), refl)
    return d.encode()


def erased_annotation(valid):
    """Alias occurs only in a let type. Its own obligation must still check."""
    b = NDJSONBuilder()
    prop, x, y, z = b.sort(0), b.bvar(0), b.bvar(1), b.bvar(2)
    b.add_def('Alias', b.pi('P', prop, prop), b.lam('P', prop, x))
    annotation = b.app(b.const('Alias'), y if valid else z)
    let = b.let_e('v', annotation, x, b.app(b.lam('t', z, x), x))
    b.add_thm('test', b.pi('Q', prop, b.pi('P', prop, b.pi('h', x, y))),
              b.lam('Q', prop, b.lam('P', prop, b.lam('h', x, let))))
    return b.encode()


def typed_by_name(name, valid):
    """A proposition whose type is a definition with this name."""
    b = NDJSONBuilder()
    at = 0
    for part in name:
        b._emit({'in': b.next_n, **({'str': {'pre': at, 'str': part}} if isinstance(part, str) else {'num': {'i': part, 'pre': at}})})
        at, b.next_n = b.next_n, b.next_n + 1
    b.names['type'] = at
    one = b.lsucc(0)
    prop, kind = b.sort(0), b.sort(one)
    if valid:
        b.add_def('type', kind, prop)
    else:
        b.add_def('type', b.sort(b.lsucc(one)), kind)
    b.add_def('user', b.const('type'), b.pi('p', prop, b.bvar(0)))
    return b.encode()


def name_term(name):
    """How a claim says a name: the digits of a number to base 2, or a one and then the bytes of a string, the first bit innermost."""
    term = 'anon'
    for part in name:
        text = isinstance(part, str)
        bits = 'endBits'
        for bit in '1' + ''.join(f'{byte:08b}' for byte in part.encode()) if text else f'{part:b}' if part else '':
            bits = f'({"bitOne" if bit == "1" else "bitZero"} {bits})'
        term = f'({"strName" if text else "numName"} {term} {bits})'
    return term


def recursive_claims(path, helper):
    """Audit the final two statements independently of the MMB proof writer."""
    spec = path.read_text()
    base = (ROOT / 'lib/proof/Lean.mm0').read_text()
    if not spec.partition('\n')[2].startswith(base):
        raise AssertionError('unexpected receipt base theory')
    before, prop, proof = spec.rsplit('\ntheorem ', 2)
    if not prop.startswith('_dprobe__prop ') or not proof.startswith('_dprobe '):
        raise AssertionError('missing probe statements')
    private = name_term([helper])
    major = name_term(['evidence'])
    if private not in before:
        raise AssertionError('the proof-local helper was never checked')
    names = ('Eq', 'Eq.refl', 'Eq.rec', 'Bool', 'Bool.rec', 'Bool.false', 'Bool.true',
             'Nat', 'Nat.zero', 'Nat.succ', 'Nat.rec', 'False', 'False.rec',
             'Down', 'Down.mk', 'Down.rec', 'evidence')
    for statement in (prop, proof):
        rows = [s.strip() for s in statement.split('$')[1::2]]
        heads = Counter(row.split()[0] for row in rows)
        if heads != {'(has': len(names), '(equation': 6, '(structInfo': 2, '(natInduct': 1, '(eq': 1}:
            raise AssertionError(('unexpected probe assumptions', heads))
        for name in names:
            if statement.count(f'(has E {name_term(name.split("."))} ') != 1:
                raise AssertionError(('expected exactly one declaration', name))
        if private in statement or any(major in row for row in rows if row.startswith('(equation ')):
            raise AssertionError('a theorem body or its private dependency escaped')
    return prop, proof


def named_definitions(meta):
    """Exercise the pinned Lean encoder's examples through the actual export reader.

    They have no zero character and no large number."""
    rows = [{'il': 1, 'succ': 0}, {'ie': 0, 'sort': 1}, {'ie': 1, 'sort': 0}]
    with Path(__file__).with_name('receipt_labels.tsv').open(encoding='utf-8') as f:
        names = [(json.loads(r['components_json']), r['mm0_label']) for r in csv.DictReader(f, delimiter='\t')]
    names += [([['s', 'a\0b']], '_da_x00b'), ([['n', 2**63]], f'_n{2**63}'), ([['n', 2**64 + 1]], f'_n{2**64 + 1}')]
    prefixes = {}
    for parts, _ in names:
        parent = 0
        for kind, value in parts:
            key = parent, kind, value
            if key not in prefixes:
                n = len(prefixes) + 1
                if kind == 's':
                    rows.append({'in': n, 'str': {'pre': parent, 'str': value}})
                elif kind == 'n':
                    rows.append({'in': n, 'num': {'pre': parent, 'i': value}})
                else:
                    raise ValueError(kind)
                prefixes[key] = n
            parent = prefixes[key]
        rows.append({'def': {'name': parent, 'levelParams': [], 'hints': 'opaque',
                             'safety': 'safe', 'all': [parent], 'type': 0, 'value': 1}})
    labels = [label for _, label in names]
    if '_a' not in labels or len(set(labels)) != len(labels) or any('__' in name for name in labels):
        raise ValueError('missing or ambiguous receipt labels')
    return meta + encode(rows), labels


def encode(rows):
    return b''.join(json.dumps(r, ensure_ascii=False).encode() + b'\n' for r in rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--arena', type=Path)
    parser.add_argument('--extended', action='store_true',
                        help='include the larger receipt corpus in the Arena check')
    parser.add_argument('--fresh', action='store_true', help='also replay fresh nested and mutual blocks')
    parser.add_argument('--arithmetic', action='store_true',
                        help='also replay large recursive arithmetic certificates from source')
    parser.add_argument('--tools', type=Path, help='directory with lean and leanexport for fresh inputs')
    parser.add_argument('--stock', type=Path, help='also run stock mm0-c')
    parser.add_argument('--claims', type=Path, help='also reconstruct all public statements with arenaMM0')
    args = parser.parse_args()
    if args.extended and not args.arena:
        parser.error('--extended requires --arena')
    binary = args.binary.resolve(strict=True)
    env = dict(os.environ, PATH='')
    for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
        env.pop(key, None)
    if args.stock:
        args.stock = args.stock.resolve(strict=True)
    if args.claims:
        args.claims = args.claims.resolve(strict=True)
    outside = os.environ.copy()
    if args.stock:
        outside['PATH'] = str(args.stock.parent) + os.pathsep + outside.get('PATH', '')
    example = args.mettapedia / 'metta/mm0/lean/arena/013_thmProof.ndjson'
    source = example.read_bytes()
    lines = source.splitlines(keepends=True)
    stats = Counter()
    times = Counter()

    def run(what, flags, data=None, codes=(0,), external=False, stdin=None):
        start = time.monotonic_ns()
        p = subprocess.run(flags, input=data, stdin=stdin, capture_output=True,
                           env=outside if external else env)
        times[what] += time.monotonic_ns() - start
        if p.returncode not in codes:
            raise AssertionError((what, flags, p.returncode, p.stdout[:300], p.stderr[:300]))
        return p

    lean = [binary, '--lang', 'lean', '--profile', 'open']

    def external(receipt, doc):
        if args.stock:
            with receipt.with_suffix('.mm0').open('rb') as spec_file:
                run('stock', [args.stock, receipt], stdin=spec_file, external=True)
        if args.claims:
            p = run('claims', [args.claims, '--natops', '--replay-claims', receipt, doc], external=True)
            if b'VERIFIED:' not in p.stdout:
                raise AssertionError(p.stdout)

    def roundtrip(root, label, data, bad=None):
        doc = root / (label + '.ndjson')
        doc.write_bytes(data)
        target = root / (label + '.mmb')
        run(label, [*lean, '--emit-mmb', target, doc])
        run(label + ' replay', [*lean, '--check-mmb', target, doc])
        external(target, doc)
        if bad is not None:
            mismatch = root / 'mismatch.mmb'
            run('scope mismatch', [*lean, '--emit-mmb', mismatch, '-'], bad, (1,))
            if mismatch.exists() or mismatch.with_suffix('.mm0').exists():
                raise AssertionError('published a mismatched scope')

    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        basic = root / 'identity.mmb'
        run('identity', [*lean, '--emit-mmb', basic, '-'], source)
        external(basic, example)
        # A receipt is relative to the exact theory it proves claims in.
        # Even a declaration in the shared fragment cannot switch the
        # document's version while borrowing the old receipt basis.
        header = json.loads(lines[0])
        header['meta']['format']['version'] = '3.2.0'
        newer = encode([header, *map(json.loads, lines[1:])])
        target = root / 'different-version.mmb'
        run('updated format', [*lean, '--emit-mmb', target, '-'], newer, (2,))
        if target.exists() or target.with_suffix('.mm0').exists():
            raise AssertionError('published a receipt for a different theory')
        run('old receipt', [*lean, '--check-mmb', basic, '-'], newer, (2,))
        spec, proof = basic.with_suffix('.mm0').read_bytes(), basic.read_bytes()
        if spec.count(b'\ntheorem ') != 4:
            raise AssertionError('missing formation claim')
        run('separate inputs', [*lean, '--check-mmb', '-', '-'], source, (3,))
        names, expected = named_definitions(lines[0])
        doc = root / 'labels.ndjson'
        doc.write_bytes(names)
        labels = root / 'labels.mmb'
        run('labels', [*lean, '--emit-mmb', labels, doc])
        actual = re.findall(r'^theorem (\w+)', labels.with_suffix('.mm0').read_text(), re.M)
        if actual != expected:
            raise AssertionError(('receipt labels', actual, expected))
        external(labels, doc)
        for i, name in enumerate([(), ('a',), ('',), ('a\0b',), ('é', 0), (5,), (2**63 - 1,), (2**63,), (2**64 + 5, 'x'), (10**100,)]):
            roundtrip(root, f'name{i}', typed_by_name(name, True), typed_by_name(name, False))
            if f'(constant {name_term(name)} nil)' not in ' '.join((root / f'name{i}.mm0').read_text().split()):
                raise AssertionError(('name in a claim', name))
        roundtrip(root, 'forward', returning_a_function(True), returning_a_function(False))
        roundtrip(root, 'lambda prefix', returning_a_function(True, inline=True),
                  returning_a_function(False, inline=True))
        roundtrip(root, 'closed', closed_result(True), closed_result(False))
        roundtrip(root, 'dependent', dependent_projection(True), dependent_projection(False))
        check_projection_motive((root / 'dependent.mm0').read_text())
        roundtrip(root, 'annotation', erased_annotation(True), erased_annotation(False))
        text = (root / 'annotation.mm0').read_text()
        if text.count('\ntheorem ') != 4 or text.count('__let0 ') != 1:
            raise AssertionError('missing or duplicated let obligation')
        roundtrip(root, 'recursive', recursive_major(), recursive_major(False))
        roundtrip(root, 'under-binder', recursive_major(under_binder=True),
                  recursive_major(under_binder=True, opaque=True))
        roundtrip(root, 'renamed', recursive_major(helper='otherWitness'))
        claims = recursive_claims(root / 'recursive.mm0', 'hiddenCase')
        recursive_claims(root / 'under-binder.mm0', 'hiddenCase')
        if claims != recursive_claims(root / 'renamed.mm0', 'otherWitness'):
            raise AssertionError('private helper name changed public claims')
        if args.stock:
            # Exchange the last claim's licensed major for the private helper.
            # A matching proof and companion were checked in roundtrip above.
            prefix, last = (root / 'recursive.mm0').read_text().rsplit('\ntheorem ', 1)
            wrong = last.replace('(has E ' + name_term(['evidence']), '(has E ' + name_term(['hiddenCase']), 1)
            run('wrong major in companion', [args.stock, root / 'recursive.mmb'],
                (prefix + '\ntheorem ' + wrong).encode(), (1, 255), external=True)
        run('sealed replay', [binary, '--lang', 'lean', '--profile', 'sealed', '--check-mmb',
                              root / 'recursive.mmb', root / 'recursive.ndjson'])
        run('changed earlier theorem', [*lean, '--check-mmb', root / 'recursive.mmb',
                                         root / 'renamed.ndjson'], codes=(1,))
        alt = root / 'alpha.mmb'
        run('alpha', [*lean, '--emit-mmb', alt, '-'], source.replace(b'"p"', '"π"'.encode()))
        if alt.read_bytes() != proof or alt.with_suffix('.mm0').read_bytes() != spec:
            raise AssertionError('a display label changed the certificate')
        run('replay', [*lean, '--check-mmb', alt, '-'], source)
        run('proof stream', [*lean, '--check-mmb', '-', example], proof)
        run('truncated proof stream', [*lean, '--check-mmb', '-', example], proof[:-1], (1,))
        run('foreign claims', [*lean, '--check-mmb', alt, '-'], b''.join(lines[:12]), (1,))
        run('occupied', [*lean, '--emit-mmb', alt, '-'], source, (3,))
        if alt.read_bytes() != proof or alt.with_suffix('.mm0').read_bytes() != spec:
            raise AssertionError('overwrote a prior receipt')
        broken = root / 'broken.mmb'
        at, _ = list(packets(proof))[-1]
        for body in (proof[:at+1], proof[:at] + bytes([2]) + proof[at+1:], proof[:-6]):
            broken.write_bytes(body)
            run('damaged', [*lean, '--check-mmb', broken, '-'], source, (1,))
        for data in (source + b'{"ie":', source.replace(b'"body":1,"name":3', b'"body":2,"name":3'),
                     b''.join(lines[:11] + lines[12:] + lines[11:12])):
            missing = root / 'incomplete.mmb'
            run('invalid', [*lean, '--emit-mmb', missing, '-'], data, (1, 2))
            if missing.exists() or missing.with_suffix('.mm0').exists():
                raise AssertionError('published an incomplete pair')
        # An admissible MM0 proof can violate the declaration protocol.
        twice = repeated(lines[0])
        copy = root / 'twice.mmb'
        run('repeat', [*lean, '--emit-mmb', copy, '-'], twice)
        copy.write_bytes(cite_public(copy.read_bytes()))
        run('public reference', [binary, '--lang', 'mm0', copy, copy.with_suffix('.mm0')])
        run('public reference', [*lean, '--check-mmb', copy, '-'], twice, (1,))
        if args.fresh or args.arithmetic:
            from check_kernel import ARITHMETIC_ROOTS, evaluation_export, compile_module

            project = args.mettapedia.resolve() / 'lean/mettapedia'
            tools = args.tools or Path(subprocess.check_output(
                ['lean', '--print-prefix'], cwd=project, text=True).strip()) / 'bin'
            compile_module('Evaluation', project, root, tools.resolve())
            if args.arithmetic:
                data = evaluation_export(project, root, tools.resolve(), *ARITHMETIC_ROOTS)
                roundtrip(root, 'arithmetic', data)
        if args.fresh:
            pair = subprocess.check_output(
                [tools.resolve() / 'leanexport', 'Evaluation', '--', 'Evaluation.dependentPair'],
                cwd=project, env=dict(os.environ, LEAN_PATH=str(root)))
            roundtrip(root, 'dependentPair', pair)
            for name, rows in nested.examples(project, root / 'nested', tools.resolve()):
                original = root / 'nested' / (name + '.ndjson')
                changed = root / (name + '-permuted.ndjson')
                changed.write_bytes(encode(nested.permuted(rows)))
                receipts = []
                for doc in (original, changed):
                    pair = root / (doc.stem + '.mmb')
                    run('nested', [*lean, '--emit-mmb', pair, doc])
                    run('nested replay', [*lean, '--check-mmb', pair, original])
                    external(pair, doc)
                    receipts.append((pair.read_bytes(), pair.with_suffix('.mm0').read_bytes()))
                if receipts[0] != receipts[1]:
                    raise AssertionError((name, 'permuted record order changed receipt'))
                stats['nested'] += 1
                if name == 'Rose':
                    for label, bad, _ in nested.rose_controls(rows):
                        dest = root / 'wrong.mmb'
                        run('nested negative', [*lean, '--emit-mmb', dest, '-'], encode(bad), (1, 2))
                        if dest.exists() or dest.with_suffix('.mm0').exists():
                            raise AssertionError((label, 'published a receipt'))
        if args.arena:
            cases = receipt_cases(args.arena, args.extended)
            for index, (name, flags, ok, _) in enumerate(cases):
                doc = flags[-1]
                pair = root / f'{index}.mmb'
                key = 'valid' if ok else 'invalid'
                if ok:
                    run('verdict', [*lean, doc])
                run('emit ' + key, [*lean, '--emit-mmb', pair, doc], codes=(0,) if ok else (1, 2, 4))
                if pair.exists() != ok or pair.with_suffix('.mm0').exists() != ok:
                    raise AssertionError((name, 'incomplete pair'))
                if ok:
                    run('replay', [*lean, '--check-mmb', pair, doc])
                    external(pair, doc)
                    stats['bytes'] += pair.stat().st_size
                    with pair.open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
                        counts = Counter(tag for _, tag in packets(data))
                    stats['private lemmas'] += counts[14]
                    stats['public'] += counts[6]
                    pair.unlink()
                    pair.with_suffix('.mm0').unlink()
                stats[key] += 1
    print('PASS Lean receipt controls', dict(stats))
    print('seconds', {k: round(v / 1e9, 3) for k, v in times.items()})


if __name__ == '__main__':
    main()
