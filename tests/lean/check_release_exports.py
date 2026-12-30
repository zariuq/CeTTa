"""Compile and replay indexed, nested and quotient exports with each selected Lean."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import conversion_paths
from lean_test_support import ROOT, Reader, command, result as transform_result

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'ReleaseFamilies.lean'
DATA = """import ReleaseFamilies
namespace Edition
noncomputable def read {i : Nat} (h : PointAt i) : Nat :=
  @PointAt.rec (fun _ _ => Nat) (fun n => n) i h
end Edition
"""
FORMATS = {'4.36.0': '3.1.0', '4.37.0': '3.1.0', '4.37.1': '3.1.0',
           '4.38.0-rc1': '3.2.0', '4.38.0-rc2': '3.2.0'}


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


def sealed(args, path, raw, accept, line):
    """The native checker under the policy that admits no axiom."""
    cmd = ['--lang', 'lean', '--profile', 'sealed', '--explain', path]
    proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
    reply = json.loads(proc.stdout)
    require(proc.returncode == (0 if accept else 1)
            and reply['verdict'] == ('accepted' if accept else 'rejected')
            and reply['line'] == line, reply)
    if accept:
        require(reply['input_sha256'] == hashlib.sha256(raw).hexdigest() and not reply['axioms']
                and not reply['has_sorryAx'] and not reply['has_trustCompiler'], reply)
    return {key: reply.get(key) for key in ('verdict', 'checked', 'line', 'root',
                                            'root_type_hash', 'root_proof_hash', 'attempted')}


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
            require(result == ('verified' if accept else 'refused'), kind, result)
        observations[kind] = dict(sha256=hashlib.sha256(raw).hexdigest(),
                                  stock_accepted=stock, derivable=accept)
        if args.petta:
            observations[kind]['petta'] = result
        if args.native:
            observations[kind]['native'] = sealed(args, path, raw, accept, len(lines))
        if args.gslt:
            try:
                reply = args.reader.check_file(path, timeout=args.timeout, work=args.gslt_work)
                ok = (reply.status == ('accepted' if accept else 'refused') and
                      not reply.axioms and not reply.aside and
                      (accept or (reply.line == len(lines) and reply.reason in ('NotAdmitted', 'Disproved'))))
                observations[kind]['gslt'] = dict(status=reply.status, reason=reply.reason,
                                                  line=reply.line, asked=reply.asked, passed=ok)
            except subprocess.TimeoutExpired:
                observations[kind]['gslt'] = dict(status='timeout', passed=False)
            print(release, kind, observations[kind]['gslt'], flush=True)
        require(path.read_bytes() == raw, 'input changed', kind)
    return observations


def nested_propositions(tool, args, work, release, revision):
    """Keep the original container's structure distinct from permissions of its new block."""
    test = HERE / 'ReleaseNested.lean'
    (work / test.name).write_bytes(test.read_bytes())
    tool('lean', '-DwarningAsError=true', '-o', 'ReleaseNested.olean', test.name)
    final = 'NestedProof.okTwist'
    raw = tool('leanexport', 'ReleaseNested', '--', 'NestedProof.ok', final)
    source = work / 'nested-props.ndjson'
    source.write_bytes(raw)
    lines = raw.splitlines(keepends=True)
    rows = list(map(json.loads, lines))
    meta = rows[0]['meta']
    require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
            and meta['format']['version'] == FORMATS[release], 'wrong nested export', meta)
    ns = name_index(rows, 0, 'NestedProof')
    cycle = name_index(rows, ns, 'Cycle')
    nested = [(i, t) for i, r in enumerate(rows) if 'inductive' in r
              for t in r['inductive']['types'] if t['numNested']]
    require([t['numNested'] for _, t in nested] == [1, 3] and nested[0][1]['name'] == cycle,
            'expected a nested conjunction and a nested disjunction', nested)
    first, last = [r['thm'] for r in rows if 'thm' in r]
    require(first['name'] == name_index(rows, ns, 'ok') and last['name'] == name_index(rows, ns, 'okTwist')
            and rows[-1]['thm'] == last and first['type'] != last['type'], 'unexpected nested proofs')
    # Both propositions have inhabitants. The proof of one cannot be used for the other.
    wrong = work / 'nested-wrong.ndjson'
    body = dict(last, value=first['value'])
    wrong.write_bytes(b''.join(lines[:-1]) + json.dumps({'thm': body}, separators=(',', ':')).encode() + b'\n')
    checked = check_pair(tool, args, source, raw, wrong, len(lines), final=final,
                         count=7, changed=final, position=6)
    if FORMATS[release] == '3.2.0':
        # A copied structure in an explicitly impredicative block is forbidden.
        index, row = nested[0]
        require(not row['isImpredicative'] and not row['hasLargeElim'] and not row['hasProjections'],
                'expected small elimination without projections', row)
        row['isImpredicative'] = True
        bad = work / 'nested-features.ndjson'
        data = b''.join(lines[:index]) + json.dumps(rows[index], separators=(',', ':')).encode() + b'\n'
        bad.write_bytes(data)
        why = tool('leanchecker', '--from-export', bad, status=1)
        require(b'impredicative types cannot have projections' in why, why[-360:])
        if args.native:
            response = sealed(args, bad, data, False, index + 1)
            require(response['checked'] == 2 and response['attempted'] == 'NestedProof.Cycle', response)
        if args.gslt:
            reply = args.reader.check_file(bad, timeout=args.timeout, work=args.gslt_work)
            require(reply.status == 'refused' and reply.reason == 'NotAdmitted' and
                    reply.line == index + 1 and reply.declarations == 2, reply)
        checked['impredicative_line'] = index + 1
    return checked


def indexed_recursion(tool, args, work, revision):
    """Keep the accessibility proof and vary the input, result and submitted witness."""
    test = HERE / 'ReleaseIndexed.lean'
    (work / test.name).write_bytes(test.read_bytes())
    tool('lean', '-DwarningAsError=true', '-o', 'ReleaseIndexed.olean', test.name)
    lines = tool('leanexport', 'ReleaseIndexed', '--', 'Indexed.result').splitlines(keepends=True)
    rows = [json.loads(line) for line in lines]
    require(rows[0]['meta']['lean']['githash'] == revision
            and rows[-1]['thm']['name'] == name_index(rows, name_index(rows, 0, 'Indexed'), 'result'),
            'wrong indexed export')
    [idx] = [i for i, row in enumerate(rows) if row.get('natVal') == '80']
    [out] = [i for i, row in enumerate(rows) if row.get('natVal') == '7']
    require(idx < out and all('ie' in row or 'in' in row for row in rows[idx:-1]),
            'the changed numeral would affect an earlier declaration')
    observations = []
    probes = [(80, 7), (80, 6), (80, 8), (96, 7)]
    # The larger probes test the generated observation against integer
    # division. They are separate from the stock kernel comparison.
    if args.gslt:
        probes.extend([(1_000_000, 20), (1_000_000, 19), (1_000_000, 21)])
    # Keep a true statement and independently vary the endpoint in
    # Eq.refl. A fresh let-bound seven is convertible, eight is not.
    # Comparing the endpoints of the statement alone cannot tell.
    expressions = {r['ie']: r for r in rows if 'ie' in r}
    witness = expressions[rows[-1]['thm']['value']]['app']
    target = expressions[rows[-1]['thm']['type']]['app']
    require(witness['arg'] == target['arg'], 'unexpected reflexivity witness', witness)
    nat = expressions[witness['fn']]['app']['arg']
    bound = next(i for i, e in expressions.items() if e.get('bvar') == 0)
    fresh = max(expressions) + 1
    trials = [(n, v, None) for n, v in probes] + [(80, 7, 7), (80, 7, 8)]
    if args.gslt:
        trials.append((1000, 10, 11))
    for n, value, endpoint in trials:
        valid = value == n.bit_length() and endpoint in (None, value)
        data = list(lines)
        for i, v in ((idx, n), (out, value)):
            if rows[i]['natVal'] != str(v):
                record = dict(rows[i], natVal=str(v))
                data[i] = json.dumps(record, separators=(',', ':')).encode() + b'\n'
        if endpoint is not None:
            changed = [
                {'ie': fresh, 'natVal': str(endpoint)},
                {'ie': fresh + 1, 'letE': {'name': 0, 'nondep': False, 'type': nat,
                                           'value': fresh, 'body': bound}},
                {'ie': fresh + 2, 'app': dict(witness, arg=fresh + 1)},
                {'thm': dict(rows[-1]['thm'], value=fresh + 2)},
            ]
            data[-1:] = [json.dumps(r, separators=(',', ':')).encode() + b'\n' for r in changed]
        suffix = '' if endpoint is None else f'-at-{endpoint}'
        path = work / f'index-{n}-{value}{suffix}.ndjson'
        path.write_bytes(b''.join(data))
        observed = dict(index=n, result=value, expected=valid, endpoint=endpoint)
        if n < 100:
            replay = tool('leanchecker', '--from-export', path, status=int(not valid))
            require((b'accepts the solution' in replay) if valid else
                    (b"while replaying declaration 'Indexed.result'" in replay and
                     b'declaration type mismatch' in replay), n, value, replay[-250:])
            observed['stock'] = valid
            if args.native:
                cmd = ['--lang', 'lean', '--profile', 'open', '--explain', path]
                proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
                reply = json.loads(proc.stdout)
                require(proc.returncode == int(not valid) and reply['line'] == len(data)
                        and reply['verdict'] == ('accepted' if valid else 'rejected'), n, value, reply)
                observed['native'] = reply['verdict']
        if args.gslt:
            cmd = command(args.reader.binary, args.reader.program, path, args.gslt_work, reader='json')
            proc = subprocess.run(cmd, cwd=ROOT, timeout=args.timeout, capture_output=True)
            reply = transform_result(proc.returncode, proc.stdout, proc.stderr)
            require(reply.status == ('accepted' if valid else 'refused') and not reply.aside and
                    (valid or (reply.line == len(data) and reply.reason in ('TypeMismatch', 'Disproved'))),
                    n, value, reply)
            if not valid and endpoint is not None:
                require(reply.reason == 'TypeMismatch', 'true statement, wrong witness', reply)
            observed['gslt'] = reply.status
        observations.append(observed)
    return observations


def check_pair(tool, args, source, data, bad, line, *, final, count, changed, position,
               kind='thm', diagnostic=b'declaration type mismatch'):
    """Both the independent checker and the original witness must detect the changed body."""
    require(b'accepts the solution' in tool('leanchecker', '--from-export', source),
            'stock did not confirm acceptance')
    refusal = tool('leanchecker', '--from-export', bad, status=1)
    require(f"while replaying declaration '{changed}'".encode() in refusal and
            diagnostic in refusal, 'unexpected rejection', refusal[-360:])
    require(kind in ('thm', 'def') and kind in json.loads(bad.read_bytes().splitlines()[line - 1]),
            'wrong kind of altered declaration', changed, kind)
    digest = hashlib.sha256(data).hexdigest()
    if args.native:
        for path, status in ((source, 0), (bad, 1)):
            cmd = ['--lang', 'lean', '--profile', 'open', '--explain', path]
            proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
            reply = json.loads(proc.stdout)
            require(proc.returncode == status, reply)
            if status:
                require(reply['verdict'] == 'rejected' and reply['line'] == line and
                        reply.get('attempted') == changed, reply)
            else:
                require(reply['verdict'] == 'accepted' and reply['checked'] == count and
                        reply['input_sha256'] == digest and reply['root'] == final and
                        not reply['axioms'] and not reply['has_sorryAx'] and
                        not reply['has_trustCompiler'], reply)
    result = dict(declarations=count, sha256=digest, records=len(data.splitlines()))
    if args.native:
        good = sealed(args, source, data, True, result['records'])
        changed_proof = sealed(args, bad, bad.read_bytes(), False, line)
        require(good['checked'] == count and good['root'] == final
                and changed_proof['attempted'] == changed
                and changed_proof['checked'] == position, good, changed_proof)
        result['native'] = dict(original=good, altered=changed_proof)
    if args.gslt:
        initial = args.reader.check_file(source, timeout=args.timeout, work=args.gslt_work)
        # One quotient package contributes four statements in the computed logic.
        extra = 3 * sum('quot' in r and r['quot']['kind'] == 'type'
                        for r in map(json.loads, data.splitlines()))
        require(initial.status == 'accepted' and initial.declarations == count + extra
                and not initial.axioms and not initial.aside, final, initial)
        altered = args.reader.check_file(bad, timeout=args.timeout, work=args.gslt_work)
        require(altered.status == 'refused' and altered.reason == 'NotAdmitted' and
                altered.line == line and altered.declarations == position + extra, changed, altered)
        result['gslt'] = dict(asked=initial.asked, statements=initial.declarations, altered_line=altered.line)
    if args.petta:
        binary, root = args.petta.resolve(), args.root.resolve()
        answer = conversion_paths.authored(binary, source, args.timeout, root, args.work)
        witness = source.with_suffix('.witness')
        require(answer == 'verified' and witness.read_bytes().splitlines()[-1] ==
                f'(Verified {count})'.encode(), 'incomplete replay', answer)
        result['evidence_sha256'] = hashlib.sha256(witness.read_bytes()).hexdigest()
        result['stale_witness'] = stale_witness(binary, root, args.timeout, bad, witness,
                                                  changed, kind, line, position)
    require(source.read_bytes() == data, 'modified input')
    return result


def stale_witness(binary, root, timeout, bad, witness, changed, kind, line, position):
    # The old proof must fail at the changed declaration, even though its type still matches.
    path, proof = (json.dumps(str(p), ensure_ascii=False) for p in (bad, witness))
    form = f'!(import! &self "lib/lean_check.metta") !(check:main {path} {proof})'
    stale = conversion_paths.check(binary, ['--lang', 'petta', '--no-results', '-e', form],
                                   bad, timeout, cwd=root)
    parts = ' '.join(json.dumps(part, ensure_ascii=False) for part in changed.split('.'))
    expected = f'(Unproved {position} "{kind}" ({parts}))'.encode()
    # A structural contradiction can now be found before reading a
    # witness. Only a refusal of this exact altered record qualifies.
    refused = conversion_paths.refusal_line(bad, line, position)
    require((stale.returncode == 2 and stale.stdout.splitlines() == [expected]) or
            (stale.returncode == 1 and stale.stdout.splitlines() == [refused]),
            'unexpected stale replay', stale.returncode, stale.stdout[-300:], stale.stderr[-300:])
    return 'refused' if stale.returncode == 1 else 'unproved'


def altered_choice(records, lines, name, choice):
    """Change one level or one applied argument, leaving the requested theorem intact."""
    expressions = {r['ie']: (i, r) for i, r in enumerate(records) if 'ie' in r}
    theorem = records[-1]['thm']
    require(theorem['name'] == name_index(records, name_index(records, 0, 'Relay'), name)
            and not theorem['levelParams'], 'unexpected root', theorem)

    def line(record):
        return json.dumps(record, separators=(',', ':')).encode() + b'\n'

    def node(i):
        return expressions[i][1]

    body = theorem['value']
    head = {'name': choice, 'us': [0]}
    if name == 'inhabitedProp':
        position, value = expressions[body]
        require(value['const'] == head, 'expected choice at Prop', value)
        # A closed successor distinguishes a wrong level from a scope error.
        higher = 1 + max(r.get('il', 0) for r in records)
        changed = lines.copy()
        changed[position:position + 1] = [
            line({'il': higher, 'succ': 0}), line(dict(value, const={'name': choice, 'us': [higher]}))]
        yield 'higher', changed, b'declaration type mismatch'
        return

    # Under P, h, w the body is w P (w (Nonempty P) h). All three
    # corruptions remain well scoped. Two of them change a different
    # occurrence of the argument while leading to the same bad call.
    require(name == 'twice', name)
    redex = node(node(node(body)['lam']['body'])['lam']['body'])['app']
    require(node(redex['arg'])['const'] == head, redex)
    outer = node(redex['fn'])['lam']['body']
    step = node(outer)['app']
    wp = node(step['fn'])['app']
    inner = node(step['arg'])['app']
    wnp = node(inner['fn'])['app']
    ne = node(wnp['arg'])['app']
    require(wp['fn'] == wnp['fn'] and wp['arg'] == ne['arg'] and
            node(ne['fn'])['const'] == {'name': name_index(records, 0, 'Nonempty'), 'us': [0]} and
            [node(i)['bvar'] for i in (wp['fn'], inner['arg'], wp['arg'])] == [0, 1, 2],
            'expected a dependent chain of two applications', wp, wnp, inner, ne)
    for label, place, arg in (('inner', inner['fn'], wp['arg']),
                              ('capture', step['arg'], wp['fn']),
                              ('outer', outer, inner['arg'])):
        index, original = expressions[place]
        changed = lines.copy()
        changed[index] = line(dict(original, app=dict(original['app'], arg=arg)))
        yield label, changed, b'application type mismatch'


def choice_instance(tool, args, release, revision, work):
    """A closed name and a proof assembled in a dependent context."""
    source = HERE / 'ReleaseChoice.lean'
    (work / source.name).write_bytes(source.read_bytes())
    proof = tool('lean', '-DwarningAsError=true', '-o', 'ReleaseChoice.olean', source.name)
    results = {}
    for label in ('inhabitedProp', 'twice'):
        name = f'Relay.{label}'
        require(f"'{name}' depends on axioms: [Classical.choice]".encode() in proof, proof)
        data = tool('leanexport', source.stem, '--', name)
        lines = data.splitlines(keepends=True)
        records = list(map(json.loads, lines))
        meta = records[0]['meta']
        require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
                and meta['format']['version'] == FORMATS[release], 'wrong choice release', meta)
        choice = name_index(records, name_index(records, 0, 'Classical'), 'choice')
        [issue] = [i + 1 for i, r in enumerate(records) if r.get('axiom', {}).get('name') == choice]
        original = work / f'{label}.ndjson'
        original.write_bytes(data)
        require(b'accepts the solution' in tool('leanchecker', '--from-export', original), name)
        changes = {}
        for fault, changed, diagnostic in altered_choice(records, lines, label, choice):
            altered = work / f'{label}-{fault}.ndjson'
            altered.write_bytes(b''.join(changed))
            refusal = tool('leanchecker', '--from-export', altered, status=1)
            require(f"while replaying declaration '{name}'".encode() in refusal and
                    diagnostic in refusal, fault, refusal[-360:])
            changes[fault] = (altered, len(changed))
        results[label] = check_choice(args, original, changes, name, issue)
    return results


def check_choice(args, original, changes, name, issue):
    result = dict(axiom_line=issue, sha256=hashlib.sha256(original.read_bytes()).hexdigest(),
                  altered_lines={fault: line for fault, (_, line) in changes.items()})
    if args.native:
        def read(path, policy):
            cmd = ['--lang', 'lean', '--profile', policy, '--explain', path]
            proc = conversion_paths.check(args.native.resolve(), cmd, path, args.timeout)
            reply = json.loads(proc.stdout)
            require(reply['verdict'] == ('accepted', 'rejected', 'declined')[proc.returncode], reply)
            return reply

        good = read(original, 'standard')
        require(good['verdict'] == 'accepted' and good['checked'] == 3 and good['root'] == name
                and good['input_sha256'] == result['sha256'] and good['axioms'] == ['Classical.choice']
                and not good['has_sorryAx'] and not good['has_trustCompiler'], good)
        declined = read(original, 'sealed')
        require(declined['verdict'] == 'declined' and declined['attempted'] == 'Classical.choice'
                and declined['line'] == issue and declined['checked'] == 1, declined)
        reasons = {}
        for fault, (altered, line) in changes.items():
            bad = read(altered, 'standard')
            require(bad['verdict'] == 'rejected' and bad['attempted'] == name and bad['checked'] == 2
                    and bad['line'] == line, fault, bad)
            reasons[fault] = bad['reason']
        result['native'] = dict(axioms=good['axioms'], declined=declined['line'], reasons=reasons)
    if args.gslt:
        def selected(path, policy):
            return args.reader.check_file(path, timeout=args.timeout, work=args.gslt_work, policy=policy)

        good = selected(original, 'standard')
        require(good.status == 'accepted' and good.declarations == 3 and not good.aside
                and list(map(json.loads, good.axioms)) == ['Classical.choice'], good)
        declined = selected(original, 'sealed')
        require(declined.status == 'declined' and declined.reason == 'AxiomPolicy'
                and declined.declarations == 1 and declined.line == issue, declined)
        for fault, (altered, line) in changes.items():
            bad = selected(altered, 'standard')
            require(bad.status == 'refused' and bad.line == line and bad.declarations == 2
                    and bad.reason == 'NotAdmitted', fault, bad)
        result['gslt'] = dict(asked=good.asked, declined=declined.line, refused=list(changes))
    if args.petta:
        binary, root = args.petta.resolve(), args.root.resolve()
        answer = conversion_paths.authored(binary, original, args.timeout, root, args.work, policy='standard')
        require(answer == 'verified', original.name, answer)
        witness = original.with_suffix('.witness')
        require(witness.read_bytes().splitlines()[-1] == b'(Verified 3)', 'incomplete choice replay')
        # Reuse the valid witness under strictly less authority. The
        # declaration must be refused publication before the theorem,
        # regardless of whether the evidence is old or freshly found.
        path, evidence = (json.dumps(str(p), ensure_ascii=False) for p in (original, witness))
        decline = b'(Declined 1 (AxiomPolicy ("Classical" "choice")))'
        for library, goal in (('lean_check', f'check:main-with "sealed" {path} {evidence}'),
                              ('lean_search', f'search:main-with "sealed" {path} {args.work} false')):
            form = f'!(import! &self "lib/{library}.metta") !({goal})'
            run = conversion_paths.check(binary, ['--lang', 'petta', '--no-results', '-e', form],
                                         original, args.timeout, cwd=root)
            require(run.returncode == 2 and run.stdout.splitlines() == [decline],
                    'sealed choice admission', library, run.returncode, run.stdout[-240:])
        stale = {}
        for fault, (altered, line) in changes.items():
            answer = conversion_paths.authored(binary, altered, args.timeout, root, args.work, policy='standard')
            require(answer == 'refused', altered.name, answer)
            stale[fault] = stale_witness(binary, root, args.timeout, altered, witness, name, 'thm', line, 2)
        result['petta'] = dict(original='verified', standard=True, sealed=decline.decode(),
                               refused=list(changes), stale=stale)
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


def altered_projection_evidence(args, source, historical):
    """The projection table must account for each required earlier field exactly once."""
    binary, root = args.petta.resolve(), args.root.resolve()
    text = source.with_suffix('.witness').read_bytes()
    field = re.compile(rb'^\(Step \(Field 1 (\d+) (\d+) (\([\d ]*\)) (\d+)\)\)$', re.M)
    [match] = field.finditer(text)
    receiver, obj, previous, sort = match.groups()
    if historical:
        require(re.fullmatch(rb'\(\d+\)', previous), 'expected an earlier field', previous)
        changed = [(b'()', sort), (b'(' + sort + b')', sort),
                   (previous[:-1] + b' ' + previous[1:], sort)]
        expected = b'(Unproved 3 "def" ("Guard" "second"))'
    else:
        require(previous == b'()', 'expected declared field permissions', previous)
        changed = [(b'(' + receiver + b')', sort)]
        expected = b'(Unproved 5 "def" ("Guard" "Fiber" "value"))'
    changed.append((previous, receiver))
    witnesses = source.with_suffix('.changed')
    path, evidence = (json.dumps(str(p), ensure_ascii=False) for p in (source, witnesses))
    form = f'!(import! &self "lib/lean_check.metta") !(check:main {path} {evidence})'
    for earlier, result in changed:
        replacement = b'(Step (Field 1 ' + b' '.join((receiver, obj, earlier, result)) + b'))'
        require(replacement != match[0], 'unchanged field premise')
        witnesses.write_bytes(text[:match.start()] + replacement + text[match.end():])
        replay = conversion_paths.check(binary, ['--lang', 'petta', '--no-results', '-e', form],
                                       source, args.timeout, cwd=root)
        require(replay.returncode == 2 and replay.stdout.splitlines() == [expected],
                'altered evidence must leave exactly its own declaration open',
                replay.returncode, replay.stdout[-200:], replay.stderr[-200:])
    return len(changed)


def projection(tool, args, release, revision, work, historical):
    """The result and the receiver become propositions together."""
    test = HERE / ('ReleaseProjectionEarlier.lean' if historical else 'ReleaseProjection.lean')
    (work / test.name).write_bytes(test.read_bytes())
    tool('lean', '-DwarningAsError=true', '-o', test.with_suffix('.olean').name, test.name)
    source = work / 'fields.ndjson'
    names = ['Guard.unbox', 'Guard.second', 'Guard.take']
    data = tool('leanexport', test.stem, '--', *names)
    source.write_bytes(data)
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    meta = records[0]['meta']
    require(meta['lean']['version'] == release and meta['lean']['githash'] == revision
            and meta['format']['version'] == FORMATS[release], 'export/toolchain mismatch', meta)
    ns = name_index(records, 0, 'Guard')
    fiber = name_index(records, ns, 'Fiber')
    require({r['proj']['idx'] for r in records if r.get('proj', {}).get('typeName') == fiber} == {0, 1},
            'expected a dependent second projection')
    take = name_index(records, ns, 'take')
    bad, line = change_proof(source, lines, records, take)
    count = 5 if historical else 8
    result = check_pair(tool, args, source, data, bad, line, final=names[-1], count=count,
                        changed=names[-1], position=count - 1)
    if args.petta:
        result['altered_field_premises'] = altered_projection_evidence(args, source, historical)
    return result


def dependent_pair(tool, args, work, historical):
    """The two independent universes may both become Prop."""
    module = 'ReleaseProjectionEarlier' if historical else 'ReleaseProjection'
    names = ['Guard.unpack', 'Guard.computePair']
    data = tool('leanexport', module, '--', *names)
    source = work / 'pair.ndjson'
    source.write_bytes(data)
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    ns = name_index(records, 0, 'Guard')
    owner = name_index(records, ns, 'Pack')
    [ty] = [t for r in records if 'inductive' in r
            for t in r['inductive']['types'] if t['name'] == owner]
    require(ty['numParams'] == 2 and ty['numIndices'] == 0 and
            len(set(ty['levelParams'])) == 2, 'two distinct universe parameters required', ty)
    count = 4 if historical else 6
    bad, line = change_proof(source, list(lines), records,
                             name_index(records, ns, 'computePair'))
    result = check_pair(tool, args, source, data, bad, line, final=names[-1],
                        count=count, changed=names[-1], position=count - 1)

    # Keep exactly the declarations through the second projection. Change its
    # index to the first, which has type A where the result must have type B p.1.
    [slot] = [i for i, r in enumerate(records)
              if r.get('proj', {}).get('typeName') == owner and r['proj']['idx'] == 1]
    end = next(i for i, r in enumerate(records[slot:], slot) if 'def' in r)
    target = 'Guard.unpack' if historical else 'Guard.Pack.value'
    key = name_index(records, ns, 'unpack') if historical else name_index(records, owner, 'value')
    require(records[end]['def']['name'] == key, 'unexpected projection owner', records[end])
    body = records[end]['def']['value']
    terms = {r['ie']: r for r in records[:end] if 'ie' in r}
    for _ in range(3):
        body = terms[body]['lam']['body']
    require(body == records[slot]['ie'], 'projection not in the supplied body')
    portion = work / 'pair-second.ndjson'
    prefix = b''.join(lines[:end + 1])
    portion.write_bytes(prefix)
    bad = portion.with_suffix('.bad.ndjson')
    changed = dict(records[slot], proj=dict(records[slot]['proj'], idx=0))
    lines[slot] = json.dumps(changed, separators=(',', ':')).encode() + b'\n'
    bad.write_bytes(b''.join(lines[:end + 1]))
    position = 1 if historical else 2
    check = check_pair(tool, args, portion, prefix, bad, end + 1, final=target,
                       count=position + 1, changed=target, position=position, kind='def')
    if args.petta:
        reply = conversion_paths.authored(args.petta.resolve(), bad, args.timeout,
                                          args.root.resolve(), args.work)
        require(reply == 'refused', 'wrong dependent projection', reply)
        check['altered'] = reply
    result['second'] = check
    return result


def indexed_fields(tool, args, work):
    """Test a shared field and index, at an arbitrary universe and at Prop."""
    names = ['Guard.point', 'Guard.pick', 'Guard.compute']
    source = work / 'indexed-fields.ndjson'
    data = tool('leanexport', 'ReleaseProjectionEarlier', '--', *names)
    source.write_bytes(data)
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    ns = name_index(records, 0, 'Guard')
    point = name_index(records, ns, 'Point')
    [ty] = [t for r in records if 'inductive' in r
            for t in r['inductive']['types'] if t['name'] == point]
    require(ty['numIndices'] == 1 and ty['numParams'] == 1 and len(ty['levelParams']) == 1
            and any(r.get('proj', {}).get('typeName') == point for r in records),
            'expected an indexed projection', ty)
    bad, line = change_proof(source, lines, records, name_index(records, ns, 'compute'))
    return check_pair(tool, args, source, data, bad, line, final=names[-1],
                      count=5, changed=names[-1], position=4)


def protected_field(tool, args, work):
    """Replace the explicit index by the forbidden data projection of a proof."""
    source = work / 'protected.ndjson'
    data = tool('leanexport', 'ReleaseProjectionEarlier', '--', 'Guard.keep')
    source.write_bytes(data)
    rows = [json.loads(line) for line in data.splitlines()]
    ns = name_index(rows, 0, 'Guard')
    owner = name_index(rows, ns, 'Protected')
    target = rows.pop()
    require(target['def']['name'] == name_index(rows, ns, 'keep'), 'expected Guard.keep')
    return replace_argument(tool, args, source, data, rows, target, owner, 3, 'Guard.keep', 2)


def replace_argument(tool, args, source, data, rows, target, owner, depth, name, count):
    """Replace a returned variable by the first projection under the same binders."""
    terms = {r['ie']: r for r in rows if 'ie' in r}
    [obj] = [i for i, t in terms.items() if t.get('bvar') == 0]
    value = target['def']['value']
    binders = []
    for _ in range(depth):
        part = terms[value]['lam']
        binders.append(part)
        value = part['body']
    require(terms[value]['bvar'] == 1, 'expected the argument under the proof binder')
    # Preserve the exported expression table. Rebuild only the enclosing binders
    # over a new projection, in dependency order.
    child = max(terms) + 1
    rows.append(dict(ie=child, proj=dict(idx=0, typeName=owner, struct=obj)))
    for part in reversed(binders):
        rows.append(dict(ie=child + 1, lam=dict(part, body=child)))
        child += 1
    target['def']['value'] = child
    rows.append(target)
    bad = source.with_suffix('.bad.ndjson')
    bad.write_bytes(b''.join(json.dumps(r, separators=(',', ':')).encode() + b'\n' for r in rows))
    result = check_pair(tool, args, source, data, bad, len(rows), final=name, count=count,
                        changed=name, position=count - 1, kind='def', diagnostic=b'invalid projection')
    if args.petta:
        reply = conversion_paths.authored(args.petta.resolve(), bad, args.timeout,
                                           args.root.resolve(), args.work)
        require(reply == 'refused', 'forbidden field', reply)
        result['fresh_replay'] = reply
    return result


def hidden_field(tool, args, work):
    """The second field is a proof. The first would reveal data of the requested type."""
    source = work / 'hidden.ndjson'
    names = ['Guard.revealProof', 'Guard.keepProp']
    data = tool('leanexport', 'ReleaseProjectionEarlier', '--', *names)
    source.write_bytes(data)
    rows = [json.loads(line) for line in data.splitlines()]
    ns = name_index(rows, 0, 'Guard')
    owner = name_index(rows, ns, 'Hidden')
    target = rows.pop()
    require(target['def']['name'] == name_index(rows, ns, 'keepProp'), 'expected Guard.keepProp')
    require([r['proj']['idx'] for r in rows if r.get('proj', {}).get('typeName') == owner] == [1],
            'expected a projection past the unused data field')
    terms = {r['ie']: r for r in rows if 'ie' in r}
    out = terms[target['def']['type']]['forallE']['body']
    prop = terms[terms[out]['forallE']['body']]
    require(prop.get('sort') == 0, 'the result must already be Prop', prop)
    result = replace_argument(tool, args, source, data, list(rows), target, owner, 2, names[-1], 3)
    # Independently change only the slot of the proof projection.
    # Its original declaration is the last one in this prefix.
    first = work / 'visible.ndjson'
    lines = data.splitlines(keepends=True)
    reveal = name_index(rows, ns, 'revealProof')
    end = next(i for i, r in enumerate(rows) if r.get('def', {}).get('name') == reveal) + 1
    original = b''.join(lines[:end])
    first.write_bytes(original)
    [slot] = [i for i, r in enumerate(rows[:end]) if r.get('proj', {}).get('typeName') == owner]
    row = rows[slot]
    row['proj']['idx'] = 0
    lines[slot] = json.dumps(row, separators=(',', ':')).encode() + b'\n'
    changed = first.with_suffix('.bad.ndjson')
    changed.write_bytes(b''.join(lines[:end]))
    result['wrong_slot'] = check_pair(tool, args, first, original, changed, end, final=names[0],
                                      count=2, changed=names[0], position=1, kind='def',
                                      diagnostic=b'invalid projection')
    if args.petta:
        reply = conversion_paths.authored(args.petta.resolve(), changed, args.timeout,
                                           args.root.resolve(), args.work)
        require(reply == 'refused', 'wrong field position', reply)
        result['wrong_slot']['fresh_replay'] = reply
    return result


def universe_order(tool, args, work):
    """Check all four combinations of formal and actual universe order."""
    name = 'Edition.smaller'
    data = tool('leanexport', 'ReleaseFamilies', '--', name)
    lines = data.splitlines(keepends=True)
    records = [json.loads(line) for line in lines]
    ns = name_index(records, 0, 'Edition')
    family = name_index(records, ns, 'asymmetric')
    [definition, caller] = [i for i, row in enumerate(records) if 'def' in row]
    [call] = [i for i, row in enumerate(records) if row.get('const', {}).get('name') == family]
    body = records[definition]['def']
    actual = records[call]['const']['us']
    params = body['levelParams']
    require(body['name'] == family and records[caller]['def']['name'] == name_index(records, ns, 'smaller')
            and records[caller]['def']['value'] == records[call]['ie'] and caller == len(lines) - 1
            and len(params) == len(set(params)) == 2 and len(actual) == 2 and actual[1] == 0
            and any(row.get('il') == actual[0] and row.get('succ') == 0 for row in records),
            'expected a direct call with universe arguments one and zero')

    def replace(i):
        lines[i] = json.dumps(records[i], separators=(',', ':')).encode() + b'\n'

    result = {}
    # Reversing both restores the intended instantiation. In each pair
    # only the use site changes, so stale evidence must fail there.
    for order in ('original', 'reversed'):
        if order == 'reversed':
            params.reverse()
            replace(definition)
        path = work / f'levels-{order}.ndjson'
        good = b''.join(lines)
        path.write_bytes(good)
        actual.reverse()
        replace(call)
        bad = path.with_suffix('.bad.ndjson')
        bad.write_bytes(b''.join(lines))
        row = check_pair(tool, args, path, good, bad, caller + 1, final=name,
                         count=2, changed=name, position=1, kind='def')
        if args.petta:
            fresh = conversion_paths.authored(args.petta.resolve(), bad, args.timeout,
                                               args.root.resolve(), args.work)
            require(fresh == 'refused', 'wrong universe order', order, fresh)
            row['fresh_replay'] = fresh
        result[order] = row
    return result


def level_owners(tool, args, work):
    """Distinguish a fixed motive from a first or second result universe."""
    cases = (('small', 'Nonempty', 'rec', (1,)), ('large', 'Option', 'rec', (0, 1)),
             ('classes', 'Quot', 'lift', (1, 0)), ('casesOnClass', 'Quot', 'ind', (1,)))
    results = {}
    for case, owner, member, levels in cases:
        name = f'LevelOwners.{case}'
        data = tool('leanexport', 'ReleaseFamilies', '--', name)
        lines = data.splitlines(keepends=True)
        rows = list(map(json.loads, lines))
        root = rows[-1]['thm']
        require(root['name'] == name_index(rows, name_index(rows, 0, 'LevelOwners'), case)
                and not root['levelParams'], 'unexpected universe control', name, root)
        [pos] = [i for i, row in enumerate(rows) if row.get('ie') == root['value']]
        head = rows[pos]['const']
        require(head['name'] == name_index(rows, name_index(rows, 0, owner), member),
                'expected direct reference', name, head)
        [one] = [row['il'] for row in rows if row.get('succ') == 0]
        actual = head['us']
        require(actual == [one if level else 0 for level in levels], 'wrong level positions', name, actual)
        count = 3 if owner == 'Quot' else 2
        # A small recursor with an extra result level zero would look
        # like the original if only the result level were observed.
        changes = {'extra': [0, *actual]} if len(levels) == 1 else {
            'swap': actual[::-1], 'missing': actual[1:]}
        path = work / f'owner-{case}.ndjson'
        path.write_bytes(data)
        results[case] = {}
        for fault, arguments in changes.items():
            altered = lines.copy()
            changed = dict(rows[pos], const=dict(head, us=arguments))
            altered[pos] = json.dumps(changed, separators=(',', ':')).encode() + b'\n'
            bad = work / f'owner-{case}-{fault}.ndjson'
            bad.write_bytes(b''.join(altered))
            diagnostic = b'declaration type mismatch' if fault == 'swap' else b'incorrect number of universe'
            item = check_pair(tool, args, path, data, bad, len(lines), final=name, count=count,
                              position=count - 1, changed=name, diagnostic=diagnostic)
            if args.petta:
                fresh = conversion_paths.authored(args.petta.resolve(), bad, args.timeout,
                                                   args.root.resolve(), args.work)
                require(fresh == 'refused', case, fault, fresh)
                item['fresh_replay'] = fresh
            results[case][fault] = item
    return results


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
    result['choice'] = choice_instance(tool, args, release, revision, work)
    result['universe_order'] = universe_order(tool, args, work)
    result['level_owners'] = level_owners(tool, args, work)
    result['projection'] = projection(tool, args, release, revision, work, historical)
    result['dependent_pair'] = dependent_pair(tool, args, work, historical)
    result['nested_propositions'] = nested_propositions(tool, args, work, release, revision)
    if historical:
        result['indexed_fields'] = indexed_fields(tool, args, work)
        result['protected_field'] = protected_field(tool, args, work)
        result['hidden_field'] = hidden_field(tool, args, work)
        result['accessibility'] = transport(tool, args, release, revision, work)
    if release == '4.36.0':
        result['indexed_recursion'] = indexed_recursion(tool, args, work, revision)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin', type=Path, action='append', required=True,
                        help='Lean toolchain bin directory, repeat for each release')
    parser.add_argument('--native', type=Path,
                        help='executable for native verification, under the open and the sealed policy')
    parser.add_argument('--gslt', type=Path, help='CeTTa executable for the Transform checker')
    parser.add_argument('--gslt-work', type=int, default=10**12, help='Transform work per question')
    parser.add_argument('--petta', type=Path, help='executable for authored verification')
    parser.add_argument('--root', type=Path, default=HERE.parents[1],
                        help='checkout with PeTTa sources')
    parser.add_argument('--work', type=int, default=155000)
    parser.add_argument('--timeout', type=float, default=120, help='seconds per command')
    parser.add_argument('--output', type=Path, help='write observations as JSON')
    args = parser.parse_args()
    if not 0 < args.timeout < float('inf') or min(args.work, args.gslt_work) <= 0:
        parser.error('limits must be positive and finite')
    with tempfile.TemporaryDirectory(prefix='lean-presentations-') as tmp:
        if args.gslt:
            args.reader = Reader(args.gslt.resolve(strict=True), Path(tmp))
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
