#!/usr/bin/env python3
"""Compare ordinary Lean checks with the independently forced explanation path.

Explanations retain evidence and disable positive-history reuse. A test of
only that observer cannot detect a stale entry in an ordinary check. Match
the declaration count on success and the first line and reason on failure.
Proof node counts are measurements of actual work and may differ.

Run from the CeTTa checkout. For example, pass the binary and a MeTTapedia
checkout followed by --versions --conversions --hostile --bucket10.
Use --arena LABEL=DIRECTORY once per collection.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from qualify_gslt import arena, controls, conversions, require, versions


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def run(binary, path, workers, region, compact, timeout, explain=False):
    env = os.environ.copy()
    for key in ('CETTA_LEAN_THREADS', 'CETTA_LEAN_REGION', 'CETTA_TCALC_INDEX'):
        env.pop(key, None)
    if region:
        env['CETTA_LEAN_REGION'] = str(region)
    if compact:
        env['CETTA_TCALC_INDEX'] = 'bucket10'
    command = [binary, '--lang', 'lean', '--profile', 'open', '-j', str(workers)]
    if explain:
        command.append('--explain')
    return subprocess.run([*command, path], env=env, capture_output=True, timeout=timeout)


def observation(result, sha):
    require(not result.stderr, result.stderr[:300])
    row = json.loads(result.stdout)
    status = row['verdict']
    require(status in ('accepted', 'rejected', 'declined'), status)
    require(result.returncode == {'accepted': 0, 'rejected': 1, 'declined': 2}[status],
            ('explanation status', result.returncode, status))
    if status == 'accepted':
        require(row['input_sha256'] == sha, 'input fingerprint')
        require(type(row['checked']) is int and row['checked'] >= 0, row['checked'])
    return {k: row[k] for k in ('verdict', 'checked', 'line', 'reason')}


def compare(ref, result):
    if ref['verdict'] == 'accepted':
        # The proof count varies with sharing. It must still be a count.
        prefix = f"(lean:accepted {ref['checked']} ".encode()
        out = result.stdout
        return (result.returncode == 0 and not result.stderr and out.startswith(prefix)
                and out.endswith(b')\n') and out[len(prefix):-2].isdigit())
    code, label = {'rejected': (1, 'refused'), 'declined': (2, 'declined')}[ref['verdict']]
    expected = f'(lean:{label} "line {ref["line"]}: {ref["reason"]}")\n'.encode()
    return result.returncode == code and not result.stdout and result.stderr == expected


def check_case(args, case, modes):
    label, category, path = case
    sha = digest(path)
    ref = observation(run(args.binary, path, 1, 0, False, args.timeout, explain=True), sha)
    errors = []
    for workers, region, compact in modes:
        result = run(args.binary, path, workers, region, compact, args.timeout)
        if not compare(ref, result):
            errors.append(dict(workers=workers, region=region, compact=compact, exit=result.returncode,
                               output=(result.stdout + result.stderr)[:200].decode(errors='replace')))
    require(sha == digest(path), 'input changed during comparison')
    decided = ref['verdict'] in ('accepted', 'rejected')
    required = {'good': 'accepted', 'bad': 'rejected', 'either': None}[category]
    passed = decided and (required is None or ref['verdict'] == required) and not errors
    return dict(id=label, category=category, input_sha256=sha, reference=ref, differences=errors,
                passed=passed, comparisons=len(modes))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--arena', metavar='LABEL=DIRECTORY', action='append', default=[])
    parser.add_argument('--hostile', action='store_true')
    parser.add_argument('--conversions', action='store_true')
    parser.add_argument('--versions', action='store_true')
    parser.add_argument('--bucket10', action='store_true', help='also test the compact index')
    parser.add_argument('--region', type=int, action='append', help='additional one-worker batch sizes')
    parser.add_argument('--timeout', type=float, default=300)
    parser.add_argument('--output', type=Path, required=True, help='new JSON lines report')
    args = parser.parse_args()
    if not (args.arena or args.hostile or args.conversions or args.versions):
        parser.error('select one or more suites')
    regions = args.region or [32]
    if not 0 < args.timeout < float('inf') or any(r < 1 or r > 8192 for r in regions):
        parser.error('expected a finite positive timeout and region sizes between 1 and 8192')
    args.binary = args.binary.resolve(strict=True)
    identity = digest(args.binary)
    layouts = (False, True) if args.bucket10 else (False,)
    settings = [(w, 0) for w in (1, 2, 4, 8)] + [(1, r) for r in sorted(set(regions))]
    modes = [(w, r, b) for b in layouts for w, r in settings]
    results = Counter()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        cases = list(arena(args.arena))
        if args.hostile:
            cases.extend(controls(args.mettapedia.resolve(strict=True), tmp))
        if args.conversions:
            cases.extend(conversions(tmp))
        if args.versions:
            cases.extend(versions(tmp))
        require(cases and len({label for label, _, _ in cases}) == len(cases), 'empty or duplicate case')
        with args.output.open('x') as out:
            for case in cases:
                try:
                    row = check_case(args, case, modes)
                    status = row['reference']['verdict']
                except (AssertionError, KeyError, OSError, UnicodeError, TypeError, ValueError,
                        subprocess.TimeoutExpired) as exc:
                    status = 'timeout' if isinstance(exc, subprocess.TimeoutExpired) else 'fault'
                    row = dict(id=case[0], category=case[1], passed=False, status=status,
                               reason=str(exc)[-240:])
                results[case[1], status, row['passed']] += 1
                print(json.dumps(dict(binary=identity, modes=modes, **row)), file=out, flush=True)
                if not row['passed']:
                    print(case[0], status, row.get('differences', row.get('reason')), flush=True)
        require(identity == digest(args.binary), 'binary changed during comparison')
    print(dict(results))
    return int(any(not ok for _, _, ok in results))


if __name__ == '__main__':
    raise SystemExit(main())
