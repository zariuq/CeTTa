"""Round-trip Lean receipts across producers, consumers and the stock checker."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_proof_engines import ENGINES, INPUTS, ROOT, digest, lean_cases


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--arena', type=Path)
    parser.add_argument('--engine', choices=ENGINES, action='append')
    parser.add_argument('--stock', type=Path, help='also run stock mm0-c')
    parser.add_argument('--claims', type=Path, help='also reconstruct all public statements with arenaMM0')
    args = parser.parse_args()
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

    def run(what, flags, data=None, codes=(0,), external=False):
        start = time.monotonic_ns()
        p = subprocess.run(flags, input=data, capture_output=True, env=outside if external else env)
        times[what] += time.monotonic_ns() - start
        if p.returncode not in codes:
            raise AssertionError((what, flags, p.returncode, p.stdout[:300], p.stderr[:300]))
        return p

    def lean(engine):
        return [binary, '--lang', 'lean', '--engine', engine, '--profile', 'open']

    def external(receipt, doc):
        if args.stock:
            run('stock', [args.stock, receipt], receipt.with_suffix('.mm0').read_bytes(), external=True)
        if args.claims:
            p = run('claims', [args.claims, '--strlit', '--replay-claims', receipt, doc], external=True)
            if b'VERIFIED:' not in p.stdout:
                raise AssertionError(p.stdout)

    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        basic = root / 'identity.mmb'
        run('identity', [*lean('native'), '--emit-mmb', basic, '-'], source)
        external(basic, example)
        spec, proof = basic.with_suffix('.mm0').read_bytes(), basic.read_bytes()
        if spec.count(b'\ntheorem ') != 4:
            raise AssertionError('missing formation claim')
        for engine in ENGINES:
            alt = root / (engine + '.mmb')
            run('alpha', [*lean(engine), '--emit-mmb', alt, '-'], source.replace(b'"p"', '"π"'.encode()))
            if alt.read_bytes() != proof or alt.with_suffix('.mm0').read_bytes() != spec:
                raise AssertionError('a display label changed the certificate')
            run('replay', [*lean(engine), '--check-mmb', alt, '-'], source)
            run('foreign claims', [*lean(engine), '--check-mmb', alt, '-'], b''.join(lines[:12]), (1,))
            run('occupied', [*lean(engine), '--emit-mmb', alt, '-'], source, (3,))
            if alt.read_bytes() != proof or alt.with_suffix('.mm0').read_bytes() != spec:
                raise AssertionError('overwrote a prior receipt')
            broken = root / 'broken.mmb'
            at, _ = list(packets(proof))[-1]
            for body in (proof[:at+1], proof[:at] + bytes([2]) + proof[at+1:], proof[:-6]):
                broken.write_bytes(body)
                run('damaged', [*lean(engine), '--check-mmb', broken, '-'], source, (1,))
            for data in (source + b'{"ie":', source.replace(b'"body":1,"name":3', b'"body":2,"name":3'),
                         b''.join(lines[:11] + lines[12:] + lines[11:12])):
                missing = root / 'incomplete.mmb'
                run('invalid', [*lean(engine), '--emit-mmb', missing, '-'], data, (1, 2))
                if missing.exists() or missing.with_suffix('.mm0').exists():
                    raise AssertionError('published an incomplete pair')
        # An admissible MM0 proof can violate the declaration protocol.
        twice = repeated(lines[0])
        copy = root / 'twice.mmb'
        run('repeat', [*lean('native'), '--emit-mmb', copy, '-'], twice)
        copy.write_bytes(cite_public(copy.read_bytes()))
        run('public reference', [binary, '--lang', 'mm0', '--engine', 'native', copy, copy.with_suffix('.mm0')])
        run('public reference', [*lean('native'), '--check-mmb', copy, '-'], twice, (1,))
        if args.arena:
            cases = list(lean_cases(args.arena))
            if digest((name, h) for name, _, _, h in cases) != INPUTS['lean']:
                raise ValueError('Arena input set changed')
            for engine in args.engine or ENGINES:
                peer = ENGINES[(ENGINES.index(engine)+1) % len(ENGINES)]
                for index, (name, flags, ok, _) in enumerate(cases):
                    if ok and not name.startswith('good/tutorial/'):
                        continue
                    doc = flags[-1]
                    pair = root / f'{engine}-{index}.mmb'
                    key = engine + (' valid' if ok else ' invalid')
                    if ok:
                        run('verdict ' + engine, [*lean(engine), doc])
                    run('emit ' + key, [*lean(engine), '--emit-mmb', pair, doc],
                        codes=(0,) if ok else (1, 2, 4))
                    if pair.exists() != ok or pair.with_suffix('.mm0').exists() != ok:
                        raise AssertionError((name, 'incomplete pair'))
                    if ok:
                        run('replay ' + peer, [*lean(peer), '--check-mmb', pair, doc])
                        external(pair, doc)
                        stats[engine+' bytes'] += pair.stat().st_size
                        stats[engine+' private lemmas'] += sum(tag == 14 for _, tag in packets(pair.read_bytes()))
                        stats[engine+' public'] += sum(tag == 6 for _, tag in packets(pair.read_bytes()))
                    stats[key] += 1
    print('PASS Lean receipt controls', dict(stats))
    print('seconds', {k: round(v / 1e9, 3) for k, v in times.items()})


if __name__ == '__main__':
    main()
