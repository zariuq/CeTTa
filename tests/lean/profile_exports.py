"""Measure complete, successful library checks on fixed Lean exports.

Run each engine separately, rotating the order between trials. Output is
one JSON object per trial on stdout. GNU time measures the checker process.
Optional perf counts include the time wrapper. No certificates are emitted.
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

from compare_checkers import observations


ENGINES = ('native', 'metta', 'derived')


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


def measure(args, engine, source, expected):
    with tempfile.TemporaryDirectory() as work:
        timing = Path(work) / 'usage'
        counters = Path(work) / 'counters'
        cmd = [args.time, '-q', '-f', '%e %U %S %M', '-o', timing, '--', args.binary,
               '--lang', 'lean', '--engine', engine, '--profile', args.profile,
               '--explain', '--emit-runtime-stats']
        if args.root:
            cmd.extend(['--root', args.root])
        cmd.append(source)
        if args.perf:
            cmd = [args.perf, 'stat', '--no-big-num', '-x,', '-e', 'instructions:u',
                   '-o', counters, '--', *cmd]
        env = dict(os.environ, PATH='', LC_ALL='C')
        for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT', 'CETTA_LEAN_RULES', 'CETTA_TCALC_MATCHER'):
            env.pop(key, None)
        p = subprocess.run(cmd, capture_output=True, env=env, encoding='utf-8')
        if p.returncode:
            raise ValueError(f'{source.name} {engine} exited {p.returncode} {p.stdout[-800:]} {p.stderr[-400:]}')
        answer = json.loads(p.stdout)
        stats = read_stats(p.stderr)
        if (answer['verdict'] != 'accepted' or answer['input_sha256'] != expected
                or answer['checker_backend'] != engine or not answer['root']
                or answer['checked'] != answer['decl_count'] or answer['checked'] != stats['declarations']
                or answer['proofs'] != stats['proofs'] or answer['work'] != stats['work']
                or not (0 < stats['max_block_work'] <= stats['work'])
                or not (0 < stats['terms'] <= stats['peak_terms'])
                or not (0 < stats['max_work_line'] <= answer['line'])):
            raise ValueError((source.name, engine, answer, stats))
        wall, user, system, rss = timing.read_text().split()
        return {'result': observations(answer, True), 'stats': stats, 'engine': engine,
                'wall_s': float(wall), 'cpu_s': round(float(user) + float(system), 2),
                'peak_rss_kib': int(rss), 'instructions': instructions(counters) if args.perf else None}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('inputs', nargs='+', type=Path)
    parser.add_argument('--profile', choices=('standard', 'open', 'sealed'), default='standard')
    parser.add_argument('--engine', choices=ENGINES, action='append', dest='engines')
    parser.add_argument('--root', help='observe a specific declaration after checking the whole input')
    parser.add_argument('--repeat', type=int, default=1)
    parser.add_argument('--instructions', action='store_true', help='require Linux perf instructions:u')
    args = parser.parse_args()
    args.binary = args.binary.resolve(strict=True)
    args.time = shutil.which('time')
    args.perf = shutil.which('perf') if args.instructions else None
    engines = args.engines or ENGINES
    if args.repeat < 1 or len(set(engines)) != len(engines):
        parser.error('specify a positive trial count and distinct engines')
    if not args.time or (args.instructions and not args.perf):
        parser.error('GNU time and any requested perf counter must be available')
    binary_hash = digest(args.binary)
    for index, source in enumerate(args.inputs):
        expected = export_digest(source)
        baseline = None
        for trial in range(args.repeat):
            first = (trial + index) % len(engines)
            for engine in engines[first:] + engines[:first]:
                row = measure(args, engine, source, expected)
                if baseline is None:
                    baseline = row['result']
                elif row['result'] != baseline:
                    raise ValueError(f'{engine} on {source.name} disagrees with {baseline!r}')
                if digest(args.binary) != binary_hash:
                    raise ValueError('checker changed during the measurement')
                print(json.dumps(dict(binary_sha256=binary_hash, source=source.name, trial=trial + 1,
                                      profile=args.profile, **row)), flush=True)


if __name__ == '__main__':
    main()
