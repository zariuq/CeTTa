"""Small Lean documents separating conversion search and explicit equality.

Every proof alternative for a given statement is encoded in the same
expression table. Only the proof selected by the final declaration changes.
This permits comparisons both within an environment and across releases.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

import inductive_blocks as b


@dataclass(frozen=True)
class Case:
    family: str
    claim: str
    proof: str
    data: bytes


def variants(family, doc, name, claims, release):
    """Emit the same declarations, name, types and proof terms in each variant."""
    key = doc.name(name)
    entries = [(claim, doc.term(goal), label, doc.term(proof))
               for claim, goal, proofs in claims for label, proof in proofs.items()]
    header, *body = doc.lines
    meta = json.loads(header)
    meta['meta']['lean'] = {'version': release}
    prefix = json.dumps(meta, separators=(',', ':')) + '\n' + '\n'.join(body) + '\n'
    for claim, ty, label, value in entries:
        last = {'thm': {'name': key, 'levelParams': [], 'type': ty, 'value': value, 'all': [key]}}
        yield Case(family, claim, label, (prefix + json.dumps(last, separators=(',', ':')) + '\n').encode())


def equality(ty, left, right, level=b.ONE):
    return b.call(b.const('Eq', level), ty, left, right)


def reflexive(ty, value, level=b.ONE):
    return b.call(b.const('Eq.refl', level), ty, value)


def transport(ty, left, predicate, base, right, step, level=b.ONE):
    """From P(left) and left = right, derive P(right) by the declared Eq recursor."""
    motive = b.fun(ty, lambda y: equality(ty, left, y, level), body=lambda y, _: predicate(y))
    return b.call(b.const('Eq.rec', b.ZERO, level), ty, left, motive, base, right, step)


def comparisons(ty, points):
    for pair in ('AB', 'BC', 'AC', 'BA', 'CB', 'CA'):
        x, y = (points[k] for k in pair)
        yield pair, equality(ty, x, y), {'left': reflexive(ty, x), 'right': reflexive(ty, y)}


def indexed(release, form, wrapped):
    """A proof exposes a number fixed independently by its type's index."""
    doc = b.Library().need('Nat', 'Eq')
    doc.family('PointAt', b.PROP, [('at', [b.NAT], lambda i: [i])], indices=[b.NAT])
    zero = b.const('Nat.zero')
    family = b.const('PointAt')
    prop = b.call(family, zero)
    visible = b.call(b.const('PointAt.at'), zero)
    if form in ('definition', 'theorem', 'opaque', 'literal'):
        put = {'definition': doc.define, 'theorem': doc.theorem, 'opaque': doc.opaque,
               'literal': doc.define}[form]
        put('stored', prop, visible)
        hidden = b.const('stored')
    elif form == 'beta':
        hidden = b.call(b.fun(prop, body=lambda x: x), visible)
    elif form == 'let':
        hidden = b.let(prop, visible, lambda x: x)
    else:
        raise ValueError(form)
    motive = b.fun(b.NAT, lambda i: b.call(family, i), body=lambda *_: b.NAT)
    consumer = b.call(b.const('PointAt.rec', b.ONE), motive, b.fun(b.NAT, body=lambda i: i), zero)
    if wrapped:
        doc.define('read', b.arrow(prop, b.NAT), b.fun(prop, body=lambda h: b.call(consumer, h)))
        consumer = b.const('read')
    result = b.numeral(0) if form == 'literal' else zero
    points = {'A': b.call(consumer, hidden), 'B': b.call(consumer, visible), 'C': result}
    cases = list(comparisons(b.NAT, points))
    # Eliminate a proof of equality between two inhabitants of PointAt 0.
    # This never asks for a reduction of the hidden proof.
    def via(target):
        return transport(prop, visible, lambda h: equality(b.NAT, b.call(consumer, h), target),
                         reflexive(b.NAT, result), hidden, reflexive(prop, visible, b.ZERO), b.ZERO)
    cases[2][2]['transport'] = via(result)
    wrong = b.call(b.const('Nat.succ'), zero)
    cases.append(('wrong', equality(b.NAT, points['A'], wrong), {'transport': via(wrong)}))
    key = ('wrapped-' if wrapped else 'indexed-') + form
    yield from variants(key, doc, 'observe', cases, release)


def under_binder(ty, result, points, via):
    for pair in ('AB', 'BC', 'AC', 'BA', 'CB', 'CA'):
        a, c = pair
        goal = b.every(ty, body=lambda x: equality(result, points(x)[a], points(x)[c]))
        proofs = {label: b.fun(ty, body=lambda x: reflexive(result, points(x)[side]))
                  for label, side in [('left', a), ('right', c)]}
        if pair == 'AC':
            proofs['transport'] = b.fun(ty, body=via)
        yield pair, goal, proofs


def neutral(release):
    doc = b.Library().need('Nat', 'Eq', 'True', 'And')
    true, intro, zero = b.const('True'), b.const('True.intro'), b.const('Nat.zero')
    both = b.call(b.const('And'), true, true)
    visible = b.call(b.const('And.intro'), true, true, intro, intro)
    observe = b.call(b.const('And.rec', b.ONE), true, true,
                     b.fun(both, body=lambda _: b.NAT), b.fun(true, true, body=lambda *_: zero))

    def points(h):
        return {'A': b.call(observe, h), 'B': b.call(observe, visible), 'C': zero}

    def via(h):
        return transport(both, visible, lambda w: equality(b.NAT, b.call(observe, w), zero),
                         reflexive(b.NAT, zero), h, reflexive(both, visible, b.ZERO), b.ZERO)

    yield from variants('conjunction', doc, 'neutral', under_binder(both, b.NAT, points, via), release)


def partial(release):
    doc = b.Library().need('Nat', 'Eq')
    doc.family('Point', b.TYPE, [('unit', [])])
    point = b.const('Point')
    doc.family('Pair', b.TYPE, [('mk', [point, point])])
    ty = b.arrow(point, b.const('Pair'))
    partial = b.call(b.const('Pair.mk'), b.const('Point.unit'))
    expanded = b.fun(point, body=lambda x: b.call(partial, x))

    def points(f):
        return {'A': f, 'B': expanded, 'C': partial}

    def via(f):
        return transport(ty, expanded, lambda g: equality(ty, f, g), reflexive(ty, f),
                         partial, reflexive(ty, expanded))

    yield from variants('partial', doc, 'partialPair', under_binder(ty, ty, points, via), release)


def cases(release):
    for form in ('definition', 'theorem', 'opaque', 'beta', 'let', 'literal'):
        yield from indexed(release, form, False)
        yield from indexed(release, form, True)
    yield from neutral(release)
    yield from partial(release)


def stock_accepts(release, case):
    """Regression predictions for the historical algorithm, never a proof rule."""
    if case.claim == 'wrong':
        return False
    if case.proof == 'transport':
        return True
    if case.family in ('conjunction', 'partial'):
        if release != '4.36.0':
            return True
        if case.family == 'partial':
            return set(case.claim) != {'A', 'C'}
        return 'A' not in case.claim
    if release == '4.36.0' and not case.family.endswith('-opaque'):
        return True
    if case.family.startswith('wrapped-'):
        return set(case.claim) != {'A', 'C'}
    return 'A' not in case.claim


def check(program, arguments, source, timeout, *, cwd=None):
    run = subprocess.run([program, *arguments], cwd=cwd, capture_output=True, timeout=timeout)
    if run.returncode not in (0, 1, 2):
        raise RuntimeError((source.name, run.returncode, run.stdout[-240:], run.stderr[-240:]))
    return run


def historical(program, release, case, source, timeout):
    run = check(program, ['--from-export', source], source, timeout)
    output = run.stdout + run.stderr
    if run.returncode == 0 and b'accepts the solution' in output:
        return 'accepted'
    declaration = {'conjunction': 'neutral', 'partial': 'partialPair'}.get(case.family, 'observe')
    reason = b'application type mismatch' if case.claim == 'wrong' else b'declaration type mismatch'
    if (run.returncode == 1 and f"while replaying declaration '{declaration}'".encode() in output and
            reason in output):
        return 'rejected'
    raise ValueError((release, case.family, source.name, output[-320:]))


def native(program, case, source, timeout):
    run = check(program, ['--lang', 'lean', '--profile', 'open', '--explain', source], source, timeout)
    reply = json.loads(run.stdout)
    if reply['verdict'] != ('accepted', 'rejected', 'declined')[run.returncode]:
        raise ValueError((source.name, 'inconsistent verdict'))
    if run.returncode == 0 and reply['input_sha256'] != hashlib.sha256(case.data).hexdigest():
        raise ValueError((source.name, 'wrong input'))
    return reply['verdict']


def invalid_line(source, line, position):
    record = source.read_bytes().splitlines()[line - 1].decode()
    return f'(Invalid {position} {json.dumps(record, ensure_ascii=False)})'.encode()


def authored(program, source, timeout, root, work, *, policy='open'):
    """Run the finder and a separate process with only the witness reader."""
    def invoke(library, goal):
        form = f'!(import! &self "lib/{library}.metta") !({goal})'
        return check(program, ['--lang', 'petta', '--no-results', '-e', form], source, timeout, cwd=root)

    path = json.dumps(str(source), ensure_ascii=False)
    if policy not in ('open', 'standard', 'sealed'):
        raise ValueError(f'unknown axiom policy {policy}')
    mode = json.dumps(policy)
    producer = invoke('lean_search', f'search:main-with {mode} {path} {work} true')
    last = producer.stdout.splitlines()[-1:] or [b'']
    if producer.returncode == 0 and re.fullmatch(rb'\(Verified [1-9][0-9]*\)', last[0]):
        witness = source.with_suffix('.witness')
        witness.write_bytes(producer.stdout)
        reply = invoke('lean_check', f'check:main-with {mode} {path} {json.dumps(str(witness), ensure_ascii=False)}')
        if reply.returncode or reply.stdout.splitlines() != last:
            raise ValueError((source.name, 'independent replay differed', reply.stdout[-240:]))
        return 'verified'
    if producer.returncode == 1:
        # The preceding library is shared with the positive controls.
        # An invalid result must name the final theorem or definition and replay at that record.
        lines = source.read_bytes().splitlines()
        records = [json.loads(line) for line in lines]
        # The quotient package is installed once by its type record.
        # Its three companion records only confirm stored signatures.
        kinds = {'axiom', 'def', 'thm', 'opaque', 'inductive'}
        position = sum(bool(kinds.intersection(r)) or r.get('quot', {}).get('kind') == 'type'
                       for r in records[:-1])
        if {'thm', 'def'}.intersection(records[-1]) and last == [invalid_line(source, len(lines), position)]:
            witness = source.with_suffix('.witness')
            witness.write_bytes(producer.stdout)
            reply = invoke('lean_check', f'check:main-with {mode} {path} {json.dumps(str(witness), ensure_ascii=False)}')
            if reply.returncode == 1 and reply.stdout.splitlines() == last:
                return 'invalid'
            raise ValueError((source.name, 'independent invalid result differed', reply.stdout[-240:]))
    if producer.returncode == 2 and last[0].startswith(b'(Unproved '):
        return 'unproved'
    raise ValueError((source.name, 'unexpected finder outcome', last, producer.stderr[-240:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--release', choices=['4.36.0', '4.37.0', '4.37.1'], required=True)
    parser.add_argument('--stock', type=Path, help='leanchecker from the selected release')
    parser.add_argument('--native', type=Path, help='CeTTa executable for native checking')
    parser.add_argument('--petta', type=Path, help='CeTTa executable for authored checking')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2],
                        help='checkout providing the authored kernel and finder')
    parser.add_argument('--timeout', type=float, default=90, help='timeout per command in seconds')
    parser.add_argument('--work', type=int, default=155000, help='finder allowance per question')
    parser.add_argument('--output', type=Path, help='write input hashes and observations as JSON')
    args = parser.parse_args()
    if not any((args.stock, args.native, args.petta)):
        parser.error('select a checker with --stock, --native or --petta')
    if not 0 < args.timeout < float('inf') or args.work <= 0:
        parser.error('limits must be positive and finite')
    report = []
    prefixes = {}
    seen = set()
    totals = Counter()
    with tempfile.TemporaryDirectory(prefix='lean-conversion-') as tmp:
        for case in cases(args.release):
            stem = '-'.join([case.family, case.claim, case.proof])
            if stem in seen:
                raise ValueError(('duplicate case', stem))
            seen.add(stem)
            prefix, last = case.data.rstrip(b'\n').rsplit(b'\n', 1)
            final = json.loads(last)['thm']
            del final['value']
            key = case.family, case.claim
            if prefixes.setdefault(key, (prefix, final)) != (prefix, final):
                raise ValueError(('statement changed', key))
            path = Path(tmp).resolve() / (stem + '.ndjson')
            path.write_bytes(case.data)
            results = {}
            positive = case.claim != 'wrong'
            if args.stock:
                actual = historical(args.stock.resolve(), args.release, case, path, args.timeout)
                expected = 'accepted' if stock_accepts(args.release, case) else 'rejected'
                results['stock'] = (actual, expected)
            if args.native:
                actual = native(args.native.resolve(), case, path, args.timeout)
                results['native'] = (actual, 'accepted' if positive else 'rejected')
            if args.petta:
                actual = authored(args.petta.resolve(), path, args.timeout, args.root.resolve(), args.work)
                results['petta'] = (actual, 'verified' if positive else 'invalid')
            for engine, (actual, expected) in results.items():
                if actual != expected:
                    raise ValueError((stem, engine, actual, expected))
                totals[engine, actual] += 1
            if path.read_bytes() != case.data:
                raise ValueError(('changed input', stem))
            report.append({'case': stem, 'sha256': hashlib.sha256(case.data).hexdigest(),
                           'results': {name: result for name, (result, _) in results.items()}})
    if len(report) != 194:
        raise ValueError(('incomplete inventory', len(report)))
    if args.output:
        args.output.write_text(json.dumps({'release': args.release, 'observations': report}, indent=2) + '\n')
    print(args.release, len(report), 'documents', dict(totals))


if __name__ == '__main__':
    main()
