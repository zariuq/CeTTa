#!/usr/bin/env python3
"""Check whole documents of the four proof languages, with their negative controls.

Run from the CeTTa checkout after building the CLI and the generator of
HOLR streams. Supply an extracted Lean Arena suite and Megalodon's examples.
The executable under test runs without access to any verifier on PATH.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE / 'megalodon'))
from compare_elab_rows import documents
from corpus_verdicts import SUMMARY
from mm0 import test_mmb, test_dummy_identity

# Hash names with contents (and Megalodon's signature import order).
# No case selection depends on the implementation being evaluated.
INPUTS = {
    'lean': 'b6f7e70bb287b19eb69cb8ae4a8e1aaaf98f3afa741e0acfae03047948dbfe9e',
    'mm0': '7981add622de43d68dbf661a7eece8791a42b81c11445dbbbea93d589de13e3d',
    'hol': 'fdc491fb6dd108431c4f622eb1cb19e89d83974e2f40b055a2008b49f535ea84',
    'mg': '018ff32bbff51d776b1e739613325ef0e7713d4b5ec23dd160c95210f44ebff9',
}
MG_RECIPES = '3712555c7272a6293aa5aaf856ecaf631626368175a1d293391080307a93e500'
# The reports on all Megalodon documents: every theorem with what it rests on.
MG_REPORTS = '9d779ef8d0bb0ddcb4ab7b47bba72c8baaecb8c2b1ddd4b5f99667893fc2e4f6'
# Number of documents and positive observations in the pinned distributions.
SIZES = {'lean': (238, 140), 'hol': (16, 9), 'mm0': (140, 34), 'mg': (1661, 1655)}
MG_THEOREMS = 9225
MG_VERDICTS = dict(line.split('\t') for line in (HERE / 'megalodon/corpus_verdicts.tsv').read_text().splitlines()
                   if not line.startswith('#'))
MM0_UNSUPPORTED = {name for name, _, status, _ in test_mmb.CASES if status == 'UNSUPPORTED'}


def digest(rows):
    return hashlib.sha256(''.join(f'{name}\0{h}\n' for name, h in sorted(rows)).encode()).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def lean_cases(root):
    for file in sorted(root.rglob('*.ndjson')):
        label = file.relative_to(root).as_posix()
        # Arena permits explicitly declared assumptions. The normal policy
        # and the axiom-free policy have separate controls.
        yield label, ['--profile', 'open', file], label.startswith('good/'), sha(file.read_bytes())


def hol_cases(work, generator):
    for kind in ('dag', 'deep', 'subst', 'hyps', 'history', 'd1'):
        file = work / (kind + '.hrs')
        subprocess.run([generator, kind, '100', file], check=True, capture_output=True)
        args = ['--profile', 'open', '--count-only', file]
        data = file.read_bytes()
        yield kind, args, True, sha(data)
        broken = file.with_suffix('.truncated')
        broken.write_bytes(data[:-1])
        yield kind + '-truncated', args[:-1] + [broken], False, sha(data[:-1])
    for file in sorted((HERE / 'hol_light/fixtures').glob('*.hrs')):
        yield file.name, ['--profile', 'open', '--count-only', file], file.stem != 'd1-s1132', sha(file.read_bytes())


def mm0_cases(work):
    def pair(name, data, spec, ok):
        binary, text = work / (name + '.mmb'), work / (name + '.mm0')
        binary.write_bytes(data)
        text.write_bytes(spec)
        return name, [binary, text], ok, sha(data) + sha(spec)

    for name in ('peano', 'hol'):
        base = HERE / 'mm0/fixtures' / name
        yield pair(name, base.with_suffix('.mmb').read_bytes(), base.with_suffix('.mm0').read_bytes(), True)
    for name, builder, status, _ in test_mmb.CASES:
        binary, text = builder()
        # Cases with no specification belong to the separate raw-VM suite.
        if text is not None:
            yield pair(name, binary, text.encode(), status == 'OK')
    for name, proof, text, reason in test_dummy_identity.examples(work):
        yield pair('dummy-' + name, proof.read_bytes(), text.encode(), reason is None)


def mg_cases(examples):
    if sha((HERE / 'megalodon/corpus_checks.tsv').read_bytes()) != MG_RECIPES:
        raise ValueError('Megalodon signature imports changed')
    for name, args in documents(examples, []):
        yield name, args, MG_VERDICTS.get(name) != 'refuse', sha(Path(args[-1]).read_bytes())


def mg_observation(proc, examples):
    output = proc.stdout.replace(os.fsencode(examples), b'<examples>')
    counts = SUMMARY.search(output.decode('utf-8', 'replace'))
    if proc.returncode not in (0, 1, 2) or not counts or b'ledger is incomplete' in output:
        return None
    return proc.returncode, tuple(map(int, counts.groups())), sha(output)


def classify(kernel, p):
    if p.returncode == 0:
        if kernel == 'hol':
            return 'accept' if p.stdout.strip().isdigit() else 'error'
        return 'accept' if re.fullmatch(rb'\(mm0:verified \d+ \d+ \d+\)\s*', p.stdout) else 'error'
    if kernel == 'mm0' and p.returncode == 2 and not p.stderr and p.stdout.strip() == b'(mm0:pending)':
        return 'pending'
    if p.stderr.startswith(f'({kernel}:resource '.encode()):
        return 'resource'
    if p.returncode == 1 and p.stderr.startswith(f'({kernel}:refused '.encode()):
        return 'refuse'
    if kernel == 'hol' and p.returncode == 2 and p.stderr.startswith(b'(hol:error "MALFORMED" '):
        return 'refuse'
    return 'error'


def expected_outcomes(kernel, name, positive):
    if kernel == 'mg':
        return (MG_VERDICTS.get(name, 'conditional'),)
    if positive:
        return ('accept',)
    if kernel == 'mm0' and name in MM0_UNSUPPORTED:
        return ('pending',)
    # Each pinned negative has a concrete refusal in the supported fragment.
    # Unsupported syntax and incomplete search have separate controls.
    return ('refuse',)


def matches_expectations(kernel, records, theorems, reports):
    size, positives = SIZES[kernel]
    return (len(records) == size and len({r['name'] for r in records}) == size
            and sum(r['positive'] for r in records) == positives
            and all(r['verdict'] in r['expected'] for r in records)
            and (kernel != 'mg' or (theorems, reports) == (MG_THEOREMS, MG_REPORTS)))


def lean_observation(p, digest):
    """The public judgment, regardless of the search that found it."""
    verdicts = ('accepted', 'rejected', 'declined', 'fault', 'resource')
    if p.returncode not in range(len(verdicts)) or p.stderr:
        return 'error', None
    try:
        row = json.loads(p.stdout)
        if row['verdict'] != verdicts[p.returncode]:
            return 'mismatch', None
        if not p.returncode and row['input_sha256'] != digest:
            return 'mismatch', None
        observed = [row[k] for k in ('line', 'checked', 'decl_count', 'root', 'root_type_hash',
                                      'root_proof_hash', 'axioms', 'has_sorryAx', 'has_trustCompiler')]
        if p.returncode == 1:
            if not row['reason'] or row['reason'] in ('checked', 'value typing', 'type formation'):
                return 'mismatch', None
            observed.append(row['reason'])
            observed.extend([row.get('attempted'), row.get('comparison_heads')])
    except (ValueError, KeyError, TypeError):
        return 'error', None
    return ('accept', 'refuse', 'decline', 'error', 'resource')[p.returncode], sha(json.dumps(observed).encode())


def outcome(args, kernel, p, digest):
    """The verdict, what else was observed, and how many theorems a Megalodon document proves."""
    if kernel == 'lean':
        return *lean_observation(p, digest), 0
    if kernel == 'mg':
        observed = mg_observation(p, args.examples)
        if observed is None:
            return 'decline' if b':declined ' in p.stderr else 'error', None, 0
        status, counts, report = observed
        return ('accept', 'conditional', 'refuse')[status], report, counts[1]
    verdict = classify(kernel, p)
    return verdict, sha(p.stdout) if verdict == 'accept' else None, 0


def run(args, kernel, cases, env):
    command = [args.binary, '--lang', kernel]
    if kernel == 'lean':
        command.append('--explain')
    records, theorems = [], 0
    for name, tail, want, digest in cases:
        allowed = expected_outcomes(kernel, name, want)
        try:
            p = subprocess.run(command + tail, capture_output=True, env=env, timeout=args.timeout)
        except subprocess.TimeoutExpired:
            verdict, observation = 'timeout', None
        else:
            verdict, observation, proved = outcome(args, kernel, p, digest)
            theorems += proved
            if verdict not in allowed:
                print(kernel, name, verdict, 'expected', allowed, (p.stderr or p.stdout)[:200], file=sys.stderr)
        records.append(dict(name=name, positive=want, verdict=verdict, expected=list(allowed),
                            observation=observation))
    return records, theorems


def summarize(kernel, records, theorems):
    counts = Counter(('positive' if r['positive'] else 'negative', r['verdict']) for r in records)
    reports = digest((r['name'], r['observation']) for r in records)
    matched = counts['positive', 'accept'] + counts['positive', 'conditional']
    positives = sum(r['positive'] for r in records)
    ok = matches_expectations(kernel, records, theorems, reports)
    if kernel == 'mg' and reports != MG_REPORTS:
        print('mg reports changed. --same-as shows where they differ from an earlier --json.', file=sys.stderr)
    print(kernel, f'{matched}/{positives}', sorted(counts.items()), *([theorems, 'theorems'] if kernel == 'mg' else []),
          ('MATCHED EXPECTATIONS' if any(r['verdict'] == 'pending' for r in records)
           else 'PASS') if ok else 'FAIL', flush=True)
    return ok


def same_judgments(left, right):
    return len(left) == len(right) and all(
        all(a[key] == b[key] for key in ('name', 'verdict', 'observation'))
        for a, b in zip(left, right))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--arena', type=Path)
    parser.add_argument('--examples', type=Path)
    parser.add_argument('--gen-streams', type=Path, default=ROOT / 'runtime/hol-light/gen_streams')
    parser.add_argument('--kernel', action='append', choices=tuple(INPUTS))
    parser.add_argument('--timeout', type=float)
    parser.add_argument('--json', type=Path, help='write the judgment on every document')
    parser.add_argument('--same-as', type=Path, help='require the judgments of an earlier --json')
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    kernels = args.kernel or list(INPUTS)
    if 'mg' in kernels:
        if not args.examples:
            parser.error('Megalodon needs --examples')
        args.examples = args.examples.resolve(strict=True)
    if 'lean' in kernels and not args.arena:
        parser.error('Lean needs --arena')
    earlier = json.loads(args.same_as.read_text()) if args.same_as else None
    results = dict(binary=sha(args.binary.read_bytes()), inputs={k: INPUTS[k] for k in kernels})
    success = True
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        env = dict(os.environ, PATH=str(work / 'empty'))
        env.pop('CETTA_CHECK', None)
        env.pop('CETTA_CHECK_REPORT', None)
        for kernel in kernels:
            source = {'hol': lambda: hol_cases(work, args.gen_streams),
                      'mm0': lambda: mm0_cases(work), 'mg': lambda: mg_cases(args.examples),
                      'lean': lambda: lean_cases(args.arena)}[kernel]
            cases = list(source())
            fingerprint = digest((n, h) for n, _, _, h in cases)
            if fingerprint != INPUTS[kernel]:
                raise ValueError(f'{kernel} inputs changed: {len(cases)} cases, {fingerprint}')
            records, theorems = run(args, kernel, cases, env)
            results[kernel] = records
            success &= summarize(kernel, records, theorems)
            if earlier is not None and not same_judgments(records, earlier[kernel]):
                changed = [a['name'] for a, b in zip(records, earlier[kernel]) if not same_judgments([a], [b])]
                print(kernel, 'judgments differ from', args.same_as, *changed[:10], file=sys.stderr)
                success = False
    if sha(args.binary.read_bytes()) != results['binary']:
        raise RuntimeError('binary changed during the run')
    if args.json:
        args.json.write_text(json.dumps(results, indent=2) + '\n')
    return 0 if success else 1


if __name__ == '__main__':
    sys.exit(main())
