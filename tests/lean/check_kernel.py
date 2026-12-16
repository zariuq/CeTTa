"""Check an engine on complete documents, malformed prefixes and fresh exports."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import inductive_telescope_controls as telescopes
import literal_operations as literals
import nested_inductives as nested
import perf_ladder as workloads
import quotient_controls as quotients


def encode(rows):
    return b''.join(json.dumps(row, separators=(',', ':')).encode() + b'\n' for row in rows)


def extra_exports(project, work, tools):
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
    parser.add_argument('--engine', choices=('native', 'metta', 'derived', 'auto'), default='native')
    parser.add_argument('--compare', choices=('native', 'metta', 'derived'))
    parser.add_argument('--fresh', action='store_true', help='also run leanexport for nested and computed families')
    parser.add_argument('--tools', type=Path, help='directory containing lean and leanexport for --fresh')
    args = parser.parse_args()
    base = [args.binary.resolve(strict=True), '--lang', 'lean', '--engine', args.engine, '--explain']
    if args.compare:
        base += ['--check', 'kernel.lean=checked:' + args.engine + '+' + args.compare]
    env = dict(os.environ, PATH='')
    env.pop('CETTA_CHECK', None)
    env.pop('CETTA_CHECK_REPORT', None)
    count = 0

    def check(label, data, good, *flags, profile='open', verdict=None):
        nonlocal count
        cmd = [*base, '--profile', profile, *flags, '-']
        p = subprocess.run(cmd, input=data, capture_output=True, env=env)
        states = ('accepted', 'refused', 'declined', 'error', 'resource')
        if not p.stdout or p.stderr or p.returncode not in range(len(states)):
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        row = json.loads(p.stdout)
        if row['verdict'] != states[p.returncode] or (p.returncode == 0) != good or (
            verdict and row['verdict'] != verdict) or (not verdict and p.returncode > 2):
            raise AssertionError((label, row))
        count += 1
        return row

    source = (args.mettapedia / 'metta/mm0/lean/arena/013_thmProof.ndjson').read_bytes()
    lines = source.splitlines(keepends=True)
    first = b''.join(lines[:12])
    control = check('identity and citation', source, True, '--root', 'thmProof', profile='sealed')
    if control['checked'] != 2 or not control['proofs']:
        raise AssertionError(control)
    check('prefix', first, True)
    check('missing root', first, False, '--root', 'thmProof', verdict='error')
    check('work', source, False, '--steps', '0', verdict='resource')
    check('malformed last line', first + b'{"thm":', False)
    check('redefinition', first + lines[11], False)
    check('field duplication', first.replace(b'"value":6', b'"value":6,"value":6'), False)
    check('captured binder', first.replace(b'"body":1,"name":3', b'"body":2,"name":3'), False)
    check('alpha', source.replace(b'"p"', '"π"'.encode()), True)
    check('unlicensed citation', b''.join(lines[:11] + lines[12:]), False)
    check('premise after use', b''.join(lines[:11] + lines[12:] + lines[11:12]), False)
    check('incorrect theorem type', first.replace(b'"type":4', b'"type":0'), False)
    check('forward reference', source.replace(b'"fn":11', b'"fn":12'), False)
    check('syntax version', source.replace(b'"3.1.0"', b'"0.0.0"'), False, verdict='declined')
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
        check('axiom policy', axiom, policy == 'open', profile=policy)
    for name, data, result, *_ in quotients._cases():
        check(name, quotients._encode(data), result == 'accepted')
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
    for generate in (workloads.gen_a1_irrel, workloads.gen_a2_discard,
                     workloads.gen_a3_nat_lit_add, workloads.gen_a4_let_chain):
        for size in (8, 100, 1000):
            check(generate.__name__, generate(size), True)
    if args.fresh:
        project = args.mettapedia.resolve() / 'lean/mettapedia'
        tools = args.tools or Path(subprocess.check_output(
            ['lean', '--print-prefix'], cwd=project, text=True).strip()) / 'bin'
        with tempfile.TemporaryDirectory() as work:
            for label, data, good in extra_exports(project, Path(work), tools.resolve()):
                check(label, data, good)
    print(f'PASS {args.engine} on {count} Lean exports and an interrupted pipe')


if __name__ == '__main__':
    main()
