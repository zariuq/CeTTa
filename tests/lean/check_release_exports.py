"""Compile and replay indexed, nested and quotient exports with each selected Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import sys

import conversion_paths

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
from lean_gslt import Reader
SOURCE = HERE / 'ReleaseFamilies.lean'
DATA = """import ReleaseFamilies
namespace Edition
noncomputable def read {i : Nat} (h : PointAt i) : Nat :=
  @PointAt.rec (fun _ _ => Nat) (fun n => n) i h
end Edition
"""
FORMATS = {'4.36.0': '3.1.0', '4.37.0': '3.1.0', '4.37.1': '3.1.0',
           '4.38.0-rc1': '3.2.0'}


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def name_index(rows, parent, label):
    indices = [r['in'] for r in rows if 'in' in r and
               r.get('str') == {'pre': parent, 'str': label}]
    require(len(indices) == 1, 'unique name expected', label, indices)
    return indices[0]


def check_records(source, release, revision, historical):
    """Check the indexed telescope and change exactly the first theorem body."""
    lines = source.read_bytes().splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    meta = records[0]['meta']
    require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
            and meta['format']['version'] == FORMATS[release], 'export/toolchain mismatch', meta)
    ns = name_index(records, 0, 'Edition')
    family = name_index(records, ns, 'PointAt')
    project = name_index(records, ns, 'project')
    [(ty, rec)] = [(ty, rec) for row in records if 'inductive' in row
                   for ty in row['inductive']['types'] if ty['name'] == family
                   for rec in row['inductive']['recs'] if rec['all'] == [family]]
    require(ty['numParams'] == 0 and ty['numIndices'] == 1 and not rec['k']
            and len(rec['levelParams']) == int(historical), 'changed recursor', ty, rec)
    if not historical:
        require(ty['hasLargeElim'] is False, 'unexpected permission', ty)
    return change_proof(source, lines, records, project)


def change_proof(source, lines, records, target):
    [index] = [i for i, record in enumerate(records)
               if record.get('thm', {}).get('name') == target]
    theorem = records[index]['thm']
    require(theorem['value'] != theorem['type'], 'missing proof')
    theorem['value'] = theorem['type']
    lines[index] = json.dumps(records[index], separators=(',', ':')).encode() + b'\n'
    bad = source.with_suffix('.bad.ndjson')
    bad.write_bytes(b''.join(lines))
    return bad, index + 1


def linked(args, path, raw, accept, line):
    """Check all embedded implementations under the same sealed policy."""
    digest = hashlib.sha256(raw).hexdigest()
    outputs = {}
    for engine in ('native', 'metta', 'derived'):
        cmd = ['--lang', 'lean', '--engine', engine, '--profile', 'sealed', '--explain', path]
        proc = conversion_paths.check(args.linked.resolve(), cmd, path, args.timeout)
        reply = json.loads(proc.stdout)
        require(proc.returncode == (0 if accept else 1) and reply['checker_backend'] == engine
                and reply['verdict'] == ('accepted' if accept else 'rejected')
                and reply['line'] == line, engine, reply)
        if accept:
            require(reply['input_sha256'] == digest and not reply['axioms']
                    and not reply['has_sorryAx'] and not reply['has_trustCompiler'], reply)
        output = {key: reply.get(key) for key in ('verdict', 'checked', 'line', 'root',
                                                   'root_type_hash', 'root_proof_hash', 'attempted')}
        require(not outputs or output == outputs['native'], engine, output, outputs)
        outputs[engine] = output
    return outputs


def transport(tool, args, release, revision, work):
    """Share one expression table between transport and direct conversion."""
    test = HERE / 'ReleaseTransport.lean'
    (work / test.name).write_bytes(test.read_bytes())
    proof = tool('lean', '-DwarningAsError=true', '-o', 'ReleaseTransport.olean', test.name)
    require(b"'Eliminate.via' does not depend on any axioms" in proof, proof)
    data = tool('leanexport', 'ReleaseTransport', '--', 'Eliminate.via')
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    meta = records[0]['meta']
    require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
            and meta['format']['version'] == '3.1.0', 'wrong transport release', meta)
    theorem = records[-1]['thm']
    require(theorem['name'] == name_index(records, name_index(records, 0, 'Eliminate'), 'via'),
            'wrong final theorem')
    terms = {r['ie']: r for r in records if 'ie' in r}

    def spine(index):
        arguments = []
        while 'app' in terms[index]:
            app = terms[index]['app']
            arguments.append(app['arg'])
            index = app['fn']
        return terms[index]['const']['name'], arguments[::-1]

    eq = name_index(records, 0, 'Eq')
    head, arguments = spine(theorem['value'])
    require(head == name_index(records, eq, 'rec') and len(arguments) == 6, 'expected Eq.rec')
    base = arguments[3]
    reflexivity, point = spine(base)
    goal, endpoints = spine(theorem['type'])
    require(reflexivity == name_index(records, eq, 'refl') and goal == eq
            and len(point) == 2 and len(endpoints) == 3 and
            point == [endpoints[0], endpoints[2]], 'wrong transport base')
    # Only the last proof reference changes. Reuse the reflexivity term
    # already present as the base case of the explicit equality eliminator.
    theorem['value'] = base
    lines[-1] = json.dumps(records[-1], separators=(',', ':')).encode() + b'\n'
    direct = b''.join(lines)
    [index] = [i for i, record in enumerate(records) if record.get('natVal') == '27']
    records[index]['natVal'] = '26'
    lines[index] = json.dumps(records[index], separators=(',', ':')).encode() + b'\n'
    wrong = b''.join(lines)
    observations = {}
    for kind, raw in (('via', data), ('direct', direct), ('wrong', wrong)):
        path = work / (kind + '.ndjson')
        path.write_bytes(raw)
        accept = kind != 'wrong'
        stock = accept and (kind == 'via' or release == '4.36.0')
        replay = tool('leanchecker', '--from-export', path, status=0 if stock else 1)
        if stock:
            require(b'accepts the solution' in replay, kind, replay[-200:])
        else:
            require(b"while replaying declaration 'Eliminate.via'" in replay and
                    b'declaration type mismatch' in replay, kind, replay[-280:])
        if args.native:
            case = conversion_paths.Case('accessibility', 'claim', kind, raw)
            result = conversion_paths.native(args.native.resolve(), case, path, args.timeout)
            require(result == ('accepted' if accept else 'rejected'), kind, result)
        if args.petta:
            result = conversion_paths.authored(args.petta.resolve(), path, args.timeout,
                                               args.root.resolve(), args.work)
            require(result == ('verified' if accept else 'unproved'), kind, result)
        observations[kind] = dict(sha256=hashlib.sha256(raw).hexdigest(),
                                  stock_accepted=stock, derivable=accept)
        if args.linked:
            observations[kind]['linked'] = linked(args, path, raw, accept, len(lines))
        if args.gslt:
            try:
                reply = args.reader.check_file(path, timeout=args.timeout, policy='sealed',
                                               work=args.gslt_work)
                ok = (reply.status == ('accepted' if accept else 'refused') and
                      reply.line == len(lines) and not reply.assumptions and
                      (accept or reply.reason == 'value-check'))
                observations[kind]['gslt'] = dict(status=reply.status, reason=reply.reason,
                                                  line=reply.line, work=reply.work, passed=ok)
            except subprocess.TimeoutExpired:
                observations[kind]['gslt'] = dict(status='timeout', passed=False)
            print(release, kind, observations[kind]['gslt'], flush=True)
        require(path.read_bytes() == raw, 'input changed', kind)
    return observations


def check_pair(tool, args, source, data, bad, line, *, final, count, changed, position):
    """Both the independent checker and the original witness must detect the changed body."""
    require(b'accepts the solution' in tool('leanchecker', '--from-export', source),
            'stock did not confirm acceptance')
    refusal = tool('leanchecker', '--from-export', bad, status=1)
    require(f"while replaying declaration '{changed}'".encode() in refusal and
            b'declaration type mismatch' in refusal, 'unexpected rejection', refusal[-360:])
    digest = hashlib.sha256(data).hexdigest()
    if args.native:
        for path, status in ((source, 0), (bad, 1)):
            cmd = ['--lang', 'lean', '--engine', 'native', '--profile', 'open', '--explain', path]
            proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
            reply = json.loads(proc.stdout)
            require(proc.returncode == status and reply['checker_backend'] == 'native', reply)
            if status:
                require(reply['verdict'] == 'rejected' and reply['line'] == line and
                        reply.get('attempted') == changed, reply)
            else:
                require(reply['verdict'] == 'accepted' and reply['checked'] == count and
                        reply['input_sha256'] == digest and reply['root'] == final and
                        not reply['axioms'] and not reply['has_sorryAx'] and
                        not reply['has_trustCompiler'], reply)
    result = dict(declarations=count, sha256=digest, records=len(data.splitlines()))
    if args.linked:
        good = linked(args, source, data, True, result['records'])
        changed_proof = linked(args, bad, bad.read_bytes(), False, line)
        require(good['native']['checked'] == count and good['native']['root'] == final
                and changed_proof['native']['attempted'] == changed
                and changed_proof['native']['checked'] == position, good, changed_proof)
        result['linked'] = dict(original=good, altered=changed_proof)
    if args.gslt:
        initial = args.reader.check_file(source, timeout=args.timeout, policy='sealed', work=args.gslt_work)
        require(initial.status == 'accepted' and initial.declarations == count and
                initial.line == result['records'] and not initial.assumptions, final, initial)
        altered = args.reader.check_file(bad, timeout=args.timeout, policy='sealed', work=args.gslt_work)
        require(altered.status == 'refused' and altered.reason == 'value-check' and
                altered.line == line and altered.declarations == position, changed, altered)
        result['gslt'] = dict(work=initial.work, altered_line=altered.line)
    if args.petta:
        binary, root = args.petta.resolve(), args.root.resolve()
        answer = conversion_paths.authored(binary, source, args.timeout, root, args.work)
        witness = source.with_suffix('.witness')
        require(answer == 'verified' and witness.read_bytes().splitlines()[-1] ==
                f'(Verified {count})'.encode(), 'incomplete replay', answer)
        result['evidence_sha256'] = hashlib.sha256(witness.read_bytes()).hexdigest()
        # The old proof must fail at the changed theorem, even though its type still matches.
        path, proof = (json.dumps(str(p), ensure_ascii=False) for p in (bad, witness))
        form = f'!(import! &self "lib/lean_check.metta") !(check:main {path} {proof})'
        stale = conversion_paths.check(binary, ['--lang', 'petta', '--no-results', '-e', form],
                                       bad, args.timeout, cwd=root)
        ns, name = changed.split('.')
        expected = f'(Unproved {position} "thm" ("{ns}" "{name}"))'.encode()
        require(stale.returncode == 2 and stale.stdout.splitlines() == [expected],
                'unexpected stale replay', stale.returncode, stale.stdout[-300:])
    require(source.read_bytes() == data, 'modified input')
    return result


def quotient(tool, args, release, revision, work):
    names = ['ReadQuot.roundTrip', 'ReadQuot.underLambda', 'ReadQuot.underApplication']
    data = tool('leanexport', 'ReleaseFamilies', '--', *names)
    source = work / 'quotient.ndjson'
    source.write_bytes(data)
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    meta = records[0]['meta']
    require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
            and meta['format']['version'] == FORMATS[release], 'wrong quotient release', meta)
    ns = name_index(records, 0, 'ReadQuot')
    target = name_index(records, ns, 'underApplication')
    bad, line = change_proof(source, lines, records, target)
    return check_pair(tool, args, source, data, bad, line, final=names[-1], count=8,
                      changed=names[-1], position=7)


def exercise(directory, args, work):
    env = dict(os.environ, PATH=str(directory) + os.pathsep + os.environ['PATH'],
               LEAN_SYSROOT=str(directory.parent), LEAN_PATH=str(work))

    def tool(name, *argv, status=0):
        proc = subprocess.run([directory / name, *argv], env=env, cwd=work,
                              timeout=args.timeout, capture_output=True)
        require(proc.returncode == status, name, argv, proc.returncode,
                proc.stdout[-340:], proc.stderr[-340:])
        return proc.stdout if not status else proc.stdout + proc.stderr

    version = tool('lean', '--version').decode()
    match = re.search(r'\bversion ([^,]+),', version)
    require(match and match[1] in FORMATS, 'unqualified Lean version', version)
    release = match[1]
    revision = tool('lean', '--githash').decode().strip()
    historical = FORMATS[release] == '3.1.0'
    (work / SOURCE.name).write_bytes(SOURCE.read_bytes())
    (work / 'Read.lean').write_text(DATA)
    tool('lean', '-DwarningAsError=true', '-o', 'ReleaseFamilies.olean', SOURCE.name)
    observation = tool('lean', '-DwarningAsError=true', '-o', 'Read.olean', 'Read.lean',
                       status=0 if historical else 1)
    names = ['Edition.project', 'Edition.root', 'Edition.canEliminate']
    if historical:
        names.append('Edition.read')
    else:
        require(b'Read.lean:4:' in observation and b'Type mismatch' in observation and
                b'Nat' in observation and b'Prop' in observation, 'unexpected refusal', observation)
    source = work / 'export.ndjson'
    data = tool('leanexport', 'Read' if historical else 'ReleaseFamilies', '--', *names)
    source.write_bytes(data)
    bad, line = check_records(source, release, revision, historical)
    result = dict(release=release, format=FORMATS[release], revision=revision)
    result.update(check_pair(tool, args, source, data, bad, line, final=names[-1],
                             count=13 if historical else 12, changed='Edition.project', position=4))
    result['quotient'] = quotient(tool, args, release, revision, work)
    if historical:
        result['accessibility'] = transport(tool, args, release, revision, work)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', type=Path, action='append', required=True,
                        help='Lean toolchain bin directory, repeat for each release')
    parser.add_argument('--native', type=Path, help='executable for native verification')
    parser.add_argument('--linked', type=Path, help='compare native, metta and derived with sealed policy')
    parser.add_argument('--gslt', type=Path, help='CeTTa executable for the Transform checker')
    parser.add_argument('--gslt-work', type=int, default=160000000, help='Transform work per declaration')
    parser.add_argument('--mettapedia', type=Path, help='checkout providing the GSLT sources')
    parser.add_argument('--petta', type=Path, help='executable for authored verification')
    parser.add_argument('--root', type=Path, default=HERE.parents[1],
                        help='checkout with PeTTa sources')
    parser.add_argument('--work', type=int, default=155000)
    parser.add_argument('--timeout', type=float, default=120, help='seconds per command')
    parser.add_argument('--output', type=Path, help='write observations as JSON')
    args = parser.parse_args()
    if not 0 < args.timeout < float('inf') or min(args.work, args.gslt_work) <= 0:
        parser.error('limits must be positive and finite')
    if args.gslt and not args.mettapedia:
        parser.error('--gslt requires --mettapedia')
    with tempfile.TemporaryDirectory(prefix='lean-presentations-') as tmp:
        if args.gslt:
            args.reader = Reader(args.gslt.resolve(strict=True),
                                 args.mettapedia.resolve(strict=True) / 'metta/gslt/module',
                                 Path(tmp), cache=HERE.parents[1] / 'runtime/lean/gslt-cache')
        qualify(args)


def qualify(args):
    results = {}
    for directory in args.bin:
        with tempfile.TemporaryDirectory(prefix='lean-release-') as tmp:
            row = exercise(directory.resolve(), args, Path(tmp).resolve())
        release = row['release']
        require(release not in results, 'duplicate release', release)
        results[release] = row
        print(release, row['format'], row['records'], 'records,', row['declarations'],
              'declarations and', row['quotient']['declarations'],
              'quotient declarations, changed proofs refused')
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + '\n')
    if args.gslt:
        failures = [(release, kind, test['gslt']) for release, row in results.items()
                    for kind, test in row.get('accessibility', {}).items() if not test['gslt']['passed']]
        require(not failures, failures)


if __name__ == '__main__':
    main()
