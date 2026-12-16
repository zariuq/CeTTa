"""Check an engine on complete documents, malformed prefixes and fresh exports."""
import argparse
import hashlib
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


def evaluation_cases(project, work, tools):
    compile_module('Evaluation', project, work, tools)
    for key in ('returnsFunction', 'storedOperation', 'emptyBytes', 'commonOffset'):
        # Include the literal's interpretation even though it is implicit
        # in the exported string atom.
        extra = ['String.ofList'] if key == 'emptyBytes' else []
        data = subprocess.check_output([tools / 'leanexport', 'Evaluation', '--', *extra,
                                        'Evaluation.' + key], cwd=project,
                                       env=dict(os.environ, LEAN_PATH=str(work)))
        yield key, data, True
        rows = [json.loads(line) for line in data.splitlines()]
        if key in ('returnsFunction', 'commonOffset'):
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
        else:
            literal, = [r for r in rows if r.get('strVal') == '']
            literal['strVal'] = 'a'
        yield key + ' wrong result', encode(rows), False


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
    parser.add_argument('--engine', choices=('native', 'metta', 'derived', 'auto'), default='native')
    parser.add_argument('--compare', choices=('native', 'metta', 'derived'))
    parser.add_argument('--arena', type=Path, help='extracted Arena corpus for arithmetic controls')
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
        states = ('accepted', 'rejected', 'declined', 'fault', 'resource')
        if not p.stdout or p.stderr or p.returncode not in range(len(states)):
            raise AssertionError((label, p.returncode, p.stdout, p.stderr))
        row = json.loads(p.stdout)
        if row['verdict'] != states[p.returncode] or (p.returncode == 0) != good or (
            verdict and row['verdict'] != verdict) or (not verdict and p.returncode > 2):
            raise AssertionError((label, row))
        if good and row.get('input_sha256') != hashlib.sha256(data).hexdigest():
            raise AssertionError((label, 'input digest', row))
        count += 1
        return row

    source = (args.mettapedia / 'metta/mm0/lean/arena/013_thmProof.ndjson').read_bytes()
    lines = source.splitlines(keepends=True)
    first = b''.join(lines[:12])
    control = check('identity and citation', source, True, '--root', 'thmProof', profile='sealed')
    if control['checked'] != 2 or not control['proofs']:
        raise AssertionError(control)
    prefix = check('prefix', first, True)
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
        cases = list(scaling_cases(args.arena))
        if len(cases) != 16:
            raise AssertionError('missing scaling examples')
        for label, data, good in cases:
            check(label, data, good)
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
            for label, data, good in extra_exports(project, Path(work), tools.resolve()):
                check(label, data, good)
    print(f'PASS {args.engine} on {count} Lean exports and an interrupted pipe')


if __name__ == '__main__':
    main()
