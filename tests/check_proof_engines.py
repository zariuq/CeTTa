#!/usr/bin/env python3
"""Exercise proof frontends on pinned documents, including their negative controls.

Run from the CeTTa checkout after building the CLI and the HOLR workload
generator. Supply an extracted Lean Arena suite and Megalodon's examples.
The executable under test runs without access to any verifier on PATH.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import statistics
import subprocess
import sys
import tempfile
import time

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
    'mm0': '8941db3ea0c81b1d48c833dfcf9ef3a5f88d3aefe0d7faa8edd1725d791536ac',
    'hol': 'fdc491fb6dd108431c4f622eb1cb19e89d83974e2f40b055a2008b49f535ea84',
    'mg': '018ff32bbff51d776b1e739613325ef0e7713d4b5ec23dd160c95210f44ebff9',
}
MG_RECIPES = '3712555c7272a6293aa5aaf856ecaf631626368175a1d293391080307a93e500'
MG_REPORTS = '9d779ef8d0bb0ddcb4ab7b47bba72c8baaecb8c2b1ddd4b5f99667893fc2e4f6'
HOL_PROBES = 'f85171574b41ac3318f92c53f69a7eadc10423bf23ccea85106cb6f9e1d464a3'
ENGINES = ('native', 'metta', 'derived')
PAIRS = (('metta', 'native'), ('derived', 'metta'), ('native', 'derived'))
# Number of documents and positive observations in the pinned distributions.
SIZES = {'lean': (238, 140), 'hol': (16, 9), 'mm0': (136, 32), 'mg': (1661, 1655)}
MG_THEOREMS = 9225
HOL_OBSERVATIONS = 7927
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
        yield name, args, None, sha(Path(args[-1]).read_bytes())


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
    if kernel == 'mm0' and p.returncode == 2 and p.stderr.startswith(b'(mm0:declined '):
        return 'decline'
    if p.stderr.startswith(f'({kernel}:resource '.encode()):
        return 'resource'
    if p.returncode == 1 and p.stderr.startswith(f'({kernel}:refused '.encode()):
        return 'refuse'
    if kernel == 'hol' and p.returncode == 2 and p.stderr.startswith(b'(hol:error "MALFORMED" '):
        return 'refuse'
    return 'error'


def mg_reference(args, cases):
    observed = {}
    for name, tail, _, _ in cases:
        ref = subprocess.run([args.mg_check, '--check', 'kernel.mg=checked', *tail],
                             capture_output=True, timeout=args.timeout)
        expected = mg_observation(ref, args.examples)
        if expected is None:
            raise RuntimeError(f'{name}: incomplete reference')
        observed[name] = expected
    if digest((n, row[2]) for n, row in observed.items()) != MG_REPORTS:
        raise ValueError('Megalodon reference changed')
    return observed


def hol_probes(args, work, env):
    # Probe streams interleave positive and negative operations. Check
    # every observed theorem, including dependencies, before the final
    # refusal for a document containing a negative operation.
    cases = []
    for seed in range(1, 33):
        file = work / f'probe-{seed}.hrs'
        subprocess.run([args.hol_probes, str(seed), '800', file], check=True,
                       env=dict(os.environ, CETTA_CHECK='kernel.hol=fast'))
        cases.append((str(seed), file))
    if digest((name, sha(file.read_bytes())) for name, file in cases) != HOL_PROBES:
        raise ValueError('HOLR probe corpus changed')
    counts = Counter()
    for a, b in PAIRS:
        for seed, file in cases:
            report = work / f'{seed}-{a}-{b}.report'
            cmd = [args.binary, '--lang', 'hol', '--check', f'kernel.hol=checked:{a}+{b}',
                   '--profile', 'open', '--count-only', file]
            p = subprocess.run(cmd, capture_output=True, env=dict(env, CETTA_CHECK_REPORT=str(report)),
                               timeout=args.timeout)
            if p.returncode != 1 or b'probe stream contains refused records' not in p.stderr:
                raise ValueError((seed, a, b, p.returncode, p.stderr[:200]))
            data = report.read_text()
            match = re.search(r'operation agree (\d+)', data)
            if not match or not int(match[1]) or re.search(r'(?:disagree|not-covered \S+) [1-9]', data):
                raise ValueError((seed, a, b, data))
            counts[f'{a}+{b}'] += int(match[1])
    if len(counts) != len(PAIRS) or any(n != HOL_OBSERVATIONS for n in counts.values()):
        raise ValueError(counts)
    print('HOLR probe operations', dict(counts), flush=True)
    return counts


def expected_outcomes(kernel, name, positive, reference):
    if kernel == 'mg':
        return (('accept', 'conditional', 'refuse')[reference[name][0]],)
    if positive:
        return ('accept',)
    if kernel == 'mm0' and name in MM0_UNSUPPORTED:
        return ('decline',)
    # Each pinned negative has a concrete refusal in the supported fragment.
    # Unsupported syntax and incomplete search have separate controls.
    return ('refuse',)


def full_coverage(kernel, records, theorem_counts):
    size, positives = SIZES[kernel]
    return (len(records) == size and len({r['name'] for r in records}) == size
            and sum(r['positive'] for r in records) == positives
            and all(r['verdict'] in r['expected'] for r in records)
            and (kernel != 'mg' or theorem_counts['checked'] == theorem_counts['reference'] == MG_THEOREMS))


def lean_observation(p, engine, digest):
    """Compare the public judgment, regardless of the path used to derive it."""
    verdicts = ('accepted', 'rejected', 'declined', 'fault', 'resource')
    if p.returncode not in range(len(verdicts)) or p.stderr:
        return 'error', None
    try:
        row = json.loads(p.stdout)
        backend = row['checker_backend']
        if (row['verdict'] != verdicts[p.returncode] or backend not in ENGINES
                or engine != 'auto' and backend != engine):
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


def outcome(args, kernel, engine, p, expected, digest):
    if kernel == 'lean':
        return lean_observation(p, engine, digest)
    if kernel == 'mg':
        observed = mg_observation(p, args.examples)
        if observed == expected:
            return ('accept', 'conditional', 'refuse')[observed[0]], observed[2]
        if observed is None and b':declined ' in p.stderr:
            return 'decline', None
        return 'mismatch', None
    verdict = classify(kernel, p)
    return verdict, sha(p.stdout) if verdict == 'accept' else None


def schedule(routes, case, repeats):
    """Rotate who goes first, including across single-trial documents."""
    for trial in range(repeats):
        shift = (case + trial) % len(routes)
        yield from routes[shift:] + routes[:shift]


def child_cpu_ns():
    """Only one child runs at a time. Include both user and system work."""
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1_000_000_000)


def run(args, kernel, cases, env, reference, routes):
    commands = {}
    records = {}
    for engine, peer in routes:
        cmd = [args.binary, '--lang', kernel, '--engine', engine]
        if kernel == 'lean':
            cmd.append('--explain')
        if peer:
            cmd.extend(['--check', f'kernel.{kernel}=checked:{engine}+{peer}'])
        commands[engine, peer] = cmd
        records[engine, peer] = []
    for case, (name, tail, want, digest) in enumerate(cases):
        expected = reference[name] if kernel == 'mg' else None
        if expected is not None:
            want = expected[0] != 2
        allowed = expected_outcomes(kernel, name, want, reference)
        times = {route: [] for route in routes}
        cpu = {route: [] for route in routes}
        answers = {}
        for route in schedule(routes, case, args.repeat):
            before = child_cpu_ns()
            start = time.monotonic_ns()
            try:
                p = subprocess.run(commands[route] + tail, capture_output=True, env=env, timeout=args.timeout)
            except subprocess.TimeoutExpired:
                answer = ('timeout', None)
            else:
                times[route].append(time.monotonic_ns() - start)
                cpu[route].append(child_cpu_ns() - before)
                answer = outcome(args, kernel, route[0], p, expected, digest)
                if answer[0] not in allowed:
                    print(kernel, route, name, answer[0], 'expected', allowed,
                          (p.stderr or p.stdout)[:200], file=sys.stderr)
            if route in answers and answers[route] != answer:
                answer = ('mismatch', None)
            answers[route] = answer
        for route, (verdict, observation) in answers.items():
            samples = times[route]
            records[route].append(dict(name=name, positive=want, verdict=verdict, expected=allowed,
                                       observation=observation, samples_ns=samples,
                                       cpu_samples_ns=cpu[route],
                                       median_cpu_ns=statistics.median(cpu[route]) if samples else None,
                                       median_ns=statistics.median(samples) if samples else None))
    return records


def summarize(kernel, name, records, reference):
    counts, theorems = Counter(), Counter()
    for r in records:
        counts['positive' if r['positive'] else 'negative', r['verdict']] += 1
        if kernel == 'mg':
            n = reference[r['name']][1][1]
            theorems['reference'] += n
            if r['verdict'] in r['expected']:
                theorems['checked'] += n
    matched = counts['positive', 'accept'] + counts['positive', 'conditional']
    positives = sum(r['positive'] for r in records)
    ok = full_coverage(kernel, records, theorems)
    seconds = sum(r['median_ns'] or 0 for r in records) / 1e9
    cpu = sum(r['median_cpu_ns'] or 0 for r in records) / 1e9
    print(kernel, name, f'{matched}/{positives}', sorted(counts.items()), dict(theorems),
          f'{seconds:.3f}s wall {cpu:.3f}s CPU', 'PASS' if ok else 'FAIL', flush=True)
    return ok


def same_judgments(left, right):
    return len(left) == len(right) and all(
        all(a[key] == b[key] for key in ('name', 'verdict', 'observation'))
        for a, b in zip(left, right))


def ranking(runs, measure='median_ns'):
    totals = {engine: sum(r[measure] for r in runs[engine]) for engine in ENGINES}
    eligible = [e for e in ENGINES if e != 'derived' or totals[e] <= 1.5 * totals['native']]
    return min(eligible, key=totals.get), totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--arena', type=Path)
    parser.add_argument('--examples', type=Path)
    parser.add_argument('--gen-streams', type=Path, default=ROOT / 'runtime/hol-light/gen_streams')
    parser.add_argument('--hol-probes', type=Path, help='HOLR probe generator')
    parser.add_argument('--mg-check', type=Path, default=ROOT / 'runtime/megalodon/mg-check')
    parser.add_argument('--kernel', action='append', choices=tuple(INPUTS))
    select = parser.add_mutually_exclusive_group()
    select.add_argument('--engine', choices=('auto', *ENGINES), default='native')
    select.add_argument('--matrix', action='store_true', help='all three engines and all unordered pairs')
    parser.add_argument('--compare', choices=ENGINES)
    parser.add_argument('--timeout', type=float)
    parser.add_argument('--repeat', type=int, default=1)
    parser.add_argument('--json', type=Path)
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    kernels = args.kernel or list(INPUTS)
    if args.repeat < 1 or args.compare and (args.matrix or args.engine in ('auto', args.compare)):
        parser.error('use two distinct engines for comparison and a positive repeat count')
    if 'mg' in kernels:
        if not args.examples:
            parser.error('the Megalodon gate needs --examples')
        args.examples = args.examples.resolve(strict=True)
    if 'lean' in kernels and not args.arena:
        parser.error('the Lean gate needs --arena')
    results = dict(binary=sha(args.binary.read_bytes()), engine='matrix' if args.matrix else args.engine,
                   compare=args.compare, repeat=args.repeat, inputs={k: INPUTS[k] for k in kernels})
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
            reference = mg_reference(args, cases) if kernel == 'mg' else None
            if kernel == 'hol' and args.hol_probes:
                results['hol_probes'] = hol_probes(args, work, env)
            if not args.matrix:
                route = args.engine, args.compare
                records = run(args, kernel, cases, env, reference, [route])[route]
                success &= summarize(kernel, '+'.join(filter(None, route)), records, reference)
                results[kernel] = records
                continue
            runs = results[kernel] = {}
            qualified = True
            for routes in ([(e, None) for e in ENGINES], PAIRS):
                for (engine, peer), records in run(args, kernel, cases, env, reference, routes).items():
                    name = f'{engine}+{peer}' if peer else engine
                    runs[name] = records
                    qualified &= summarize(kernel, name, records, reference)
                    if not same_judgments(records, runs['native']):
                        print(kernel, name, 'public judgment differs from native', file=sys.stderr)
                        qualified = False
            success &= qualified
            if qualified:
                fastest, totals = ranking(runs)
                cpu, costs = ranking(runs, 'median_cpu_ns')
                print(kernel, 'fastest qualified', fastest, 'by wall time,', cpu, 'by CPU', flush=True)
                results.setdefault('fastest', {})[kernel] = fastest
                results.setdefault('total_ns', {})[kernel] = totals
                results.setdefault('fastest_cpu', {})[kernel] = cpu
                results.setdefault('total_cpu_ns', {})[kernel] = costs
    if sha(args.binary.read_bytes()) != results['binary']:
        raise RuntimeError('binary changed during qualification')
    if args.json:
        args.json.write_text(json.dumps(results, indent=2) + '\n')
    return 0 if success else 1


if __name__ == '__main__':
    sys.exit(main())
