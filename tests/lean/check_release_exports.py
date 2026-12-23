"""Compile and replay a real indexed and nested export with each selected Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import conversion_paths

HERE = Path(__file__).resolve().parent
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
    [index] = [i for i, record in enumerate(records)
               if record.get('thm', {}).get('name') == project]
    theorem = records[index]['thm']
    require(theorem['value'] != theorem['type'], 'missing proof')
    theorem['value'] = theorem['type']
    lines[index] = json.dumps(records[index], separators=(',', ':')).encode() + b'\n'
    bad = source.with_suffix('.bad.ndjson')
    bad.write_bytes(b''.join(lines))
    return bad, index + 1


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
        require(path.read_bytes() == raw, 'input changed', kind)
        observations[kind] = dict(sha256=hashlib.sha256(raw).hexdigest(),
                                  stock_accepted=stock, derivable=accept)
    return observations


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
    require(b'accepts the solution' in tool('leanchecker', '--from-export', source),
            'stock did not confirm acceptance')
    refusal = tool('leanchecker', '--from-export', bad, status=1)
    require(b"while replaying declaration 'Edition.project'" in refusal and
            b'declaration type mismatch' in refusal, 'unexpected rejection', refusal[-360:])
    count = 13 if historical else 12
    digest = hashlib.sha256(data).hexdigest()
    if args.native:
        for path, status in ((source, 0), (bad, 1)):
            cmd = ['--lang', 'lean', '--engine', 'native', '--profile', 'open', '--explain', path]
            proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
            reply = json.loads(proc.stdout)
            require(proc.returncode == status and reply['checker_backend'] == 'native', reply)
            if status:
                require(reply['verdict'] == 'rejected' and reply['line'] == line and
                        reply.get('attempted') == 'Edition.project', reply)
            else:
                require(reply['verdict'] == 'accepted' and reply['checked'] == count and
                        reply['input_sha256'] == digest and reply['root'] == names[-1] and
                        not reply['axioms'] and not reply['has_sorryAx'] and
                        not reply['has_trustCompiler'], reply)
    result = dict(release=release, format=FORMATS[release], revision=revision,
                  declarations=count, sha256=digest, records=len(data.splitlines()))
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
        require(stale.returncode == 2 and
                stale.stdout.splitlines() == [b'(Unproved 4 "thm" ("Edition" "project"))'],
                'unexpected stale replay', stale.returncode, stale.stdout[-300:])
    if historical:
        result['accessibility'] = transport(tool, args, release, revision, work)
    require(source.read_bytes() == data, 'modified input')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', type=Path, action='append', required=True,
                        help='Lean toolchain bin directory, repeat for each release')
    parser.add_argument('--native', type=Path, help='executable for native verification')
    parser.add_argument('--petta', type=Path, help='executable for authored verification')
    parser.add_argument('--root', type=Path, default=HERE.parents[1],
                        help='checkout with PeTTa sources')
    parser.add_argument('--work', type=int, default=155000)
    parser.add_argument('--timeout', type=float, default=120, help='seconds per command')
    parser.add_argument('--output', type=Path, help='write observations as JSON')
    args = parser.parse_args()
    if not 0 < args.timeout < float('inf') or args.work <= 0:
        parser.error('limits must be positive and finite')
    results = {}
    for directory in args.bin:
        with tempfile.TemporaryDirectory(prefix='lean-release-') as tmp:
            row = exercise(directory.resolve(), args, Path(tmp).resolve())
        release = row['release']
        require(release not in results, 'duplicate release', release)
        results[release] = row
        print(release, row['format'], row['records'], 'records,', row['declarations'],
              'declarations, changed proof refused')
    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
