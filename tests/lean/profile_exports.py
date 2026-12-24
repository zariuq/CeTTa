"""Measure complete, successful library checks on fixed Lean exports.

Output is one JSON object per trial on stdout. GNU time measures the checker
process. Optional perf counts include the time wrapper. No certificates are
emitted.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def observations(result):
    """What an answer says about the export. Work, times and the order of the axioms are not part of it."""
    fields = ('input_sha256', 'verdict', 'decl_count', 'root', 'root_type_hash',
              'root_proof_hash', 'has_sorryAx', 'has_trustCompiler')
    missing = [key for key in (*fields, 'axioms') if key not in result]
    if missing:
        raise ValueError(f"incomplete declaration result: {', '.join(missing)}")
    axioms = result['axioms']
    if not isinstance(axioms, list) or not all(isinstance(name, str) for name in axioms):
        raise ValueError('expected a list of axiom names')
    return {**{key: result[key] for key in fields}, 'axioms': sorted(set(axioms))}


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def export_digest(path):
    value = digest(path)
    stats = path.with_suffix('.stats.json')
    if stats.is_file():
        pinned = json.loads(stats.read_text())
        if pinned['outcome'] != 'accept' or pinned['sha256'] != value or pinned['size'] != path.stat().st_size:
            raise ValueError(f'{path.name} disagrees with Arena metadata or is not a positive input')
    return value


def read_stats(data):
    match = re.fullmatch(r'\(LeanStats ([a-z0-9_= ]+) max_work_name=(.*)\)\n', data)
    if not match:
        raise ValueError(f'missing or malformed checker statistics {data[:240]!r}')
    numbers, name = match.groups()
    fields = {k: int(v) for k, v in (pair.split('=') for pair in numbers.split())}
    fields['max_work_name'] = json.loads(name)
    return fields


def instructions(path):
    with path.open() as f:
        value, = [r[0] for r in csv.reader(f) if len(r) >= 3 and r[2] == 'instructions:u']
        return int(value)


def measure(args, source, expected):
    with tempfile.TemporaryDirectory() as work:
        timing = Path(work) / 'usage'
        counters = Path(work) / 'counters'
        cmd = [args.time, '-q', '-f', '%e %U %S %M', '-o', timing, '--', args.binary,
               '--lang', 'lean', '--profile', args.profile,
               '--explain', '--emit-runtime-stats']
        if args.root:
            cmd.extend(['--root', args.root])
        cmd.append(source)
        if args.perf:
            cmd = [args.perf, 'stat', '--no-big-num', '-x,', '-e', 'instructions:u',
                   '-o', counters, '--', *cmd]
        env = dict(os.environ, PATH='', LC_ALL='C')
        for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
            env.pop(key, None)
        p = subprocess.run(cmd, capture_output=True, env=env, encoding='utf-8')
        if p.returncode:
            raise ValueError(f'{source.name} exited {p.returncode} {p.stdout[-800:]} {p.stderr[-400:]}')
        answer = json.loads(p.stdout)
        stats = read_stats(p.stderr)
        if (answer['verdict'] != 'accepted' or answer['input_sha256'] != expected
                or not answer['root']
                or answer['checked'] != answer['decl_count'] or answer['checked'] != stats['declarations']
                or answer['proofs'] != stats['proofs'] or answer['work'] != stats['work']
                or not (0 < stats['max_block_work'] <= stats['work'])
                or not (0 < stats['terms'] <= stats['peak_terms'])
                or not (0 < stats['max_work_line'] <= answer['line'])):
            raise ValueError((source.name, answer, stats))
        wall, user, system, rss = timing.read_text().split()
        return {'result': observations(answer), 'stats': stats,
                'wall_s': float(wall), 'cpu_s': round(float(user) + float(system), 2),
                'peak_rss_kib': int(rss), 'instructions': instructions(counters) if args.perf else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('inputs', nargs='+', type=Path)
    parser.add_argument('--profile', choices=('standard', 'open', 'sealed'), default='standard')
    parser.add_argument('--root', help='observe a specific declaration after checking the whole input')
    parser.add_argument('--repeat', type=int, default=1)
    parser.add_argument('--instructions', action='store_true', help='require Linux perf instructions:u')
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    args.time = shutil.which('time')
    args.perf = shutil.which('perf') if args.instructions else None
    if args.repeat < 1:
        parser.error('specify a positive trial count')
    if not args.time or (args.instructions and not args.perf):
        parser.error('GNU time and any requested perf counter must be available')
    binary_hash = digest(args.binary)
    for source in args.inputs:
        expected = export_digest(source)
        baseline = None
        for trial in range(args.repeat):
            row = measure(args, source, expected)
            if baseline is None:
                baseline = row['result']
            elif row['result'] != baseline:
                raise ValueError(f'a trial on {source.name} disagrees with {baseline!r}')
            if digest(args.binary) != binary_hash:
                raise ValueError('checker changed during the measurement')
            print(json.dumps(dict(binary_sha256=binary_hash, source=source.name, trial=trial + 1,
                                  profile=args.profile, **row)), flush=True)


if __name__ == '__main__':
    main()
