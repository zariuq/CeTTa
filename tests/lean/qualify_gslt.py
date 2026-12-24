#!/usr/bin/env python3
"""Exercise the authored Transform checker with an empty history per input."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
from dataclasses import asdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import conversion_paths

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from lean_gslt import Reader, require


def arena(directories):
    seen = set()
    for spec in directories:
        label, path = spec.split('=', 1)
        require(label and label not in seen, ('duplicate or missing collection', label))
        seen.add(label)
        base = Path(path).resolve(strict=True)
        files = sorted(base.rglob('*.ndjson'))
        require(files, ('empty collection', label))
        for f in files:
            relative = f.relative_to(base)
            category = relative.parts[0]
            require(category in ('good', 'bad', 'either'), relative)
            yield label + '/' + str(relative), category, f


def controls(repository, tmp):
    source = repository / 'metta/lean-kernel/tests'
    sys.path.insert(0, str(source))
    import check_hostile_exports
    directory = tmp / 'controls'
    check_hostile_exports.unpack(directory)
    with (source / 'hostile-exports.tsv').open() as table:
        cases = list(csv.DictReader(table, delimiter='\t'))
    files = {str(f.relative_to(directory)) for f in directory.rglob('*.ndjson')}
    require(len(cases) == len(files) == 1204 and {r['file'] for r in cases} == files,
            'hostile corpus and manifest differ')
    labels = {'accept': 'good', 'refuse': 'bad', 'either': 'either'}
    for row in cases:
        yield 'control/' + row['file'], labels[row['expect']], directory / row['file']


def conversions(tmp):
    for release in ('4.36.0', '4.37.0', '4.37.1'):
        directory = tmp / release
        directory.mkdir()
        for case in conversion_paths.cases(release):
            name = '-'.join((case.family, case.claim, case.proof)) + '.ndjson'
            path = directory / name
            with path.open('xb') as f:
                f.write(case.data)
            yield release + '/' + name, 'bad' if case.claim == 'wrong' else 'good', path


def versions(tmp):
    from check_kernel import version_cases
    for i, (name, data, valid) in enumerate(version_cases(derivable=True)):
        path = tmp / f'version-{i}.ndjson'
        path.write_bytes(data)
        yield f'version/{i} {name}', 'good' if valid else 'bad', path


def linked(binary, path, digest, timeout):
    """Use the embedded Transform program. Check the report against the process exit."""
    run = subprocess.run([binary, '--quiet', '--lang', 'lean', '--engine', 'derived',
                          '--profile', 'open', '--explain', path],
                         cwd=ROOT, timeout=timeout, capture_output=True)
    data = json.loads(run.stdout)
    require(isinstance(data, dict) and data.get('checker_backend') == 'derived',
            ('wrong reader', run.returncode, run.stdout[:200]))
    status = data.get('verdict')
    if status == 'accepted':
        require(run.returncode == 0 and data.get('input_sha256') == digest, 'acceptance mismatch')
    elif status == 'rejected':
        require(run.returncode == 1, 'refusal mismatch')
    elif status in ('declined', 'fault', 'resource'):
        require(run.returncode == {'declined': 2, 'fault': 3, 'resource': 4}[status],
                'incomplete check mismatch')
    else:
        raise ValueError(('unexpected outcome', run.returncode, run.stdout[:200]))
    require(isinstance(data.get('reason'), str), 'missing diagnostic')
    return dict(status=status, reason=data['reason'], cli=data)


def observe(reader, case, args):
    label, category, path = case
    row = dict(id=label, cat=category, sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    start = time.monotonic()
    try:
        if args.linked:
            row.update(linked(reader, path, row['sha256'], args.timeout))
        else:
            row.update(asdict(reader.check_file(path, timeout=args.timeout, policy='open',
                                                fuel=args.fuel, work=args.work)))
    except subprocess.TimeoutExpired:
        row.update(status='timeout', reason='wall')
    except (AssertionError, UnicodeError, OSError, ValueError) as err:
        row.update(status='fault', reason=str(err)[-320:])
    row['elapsed'] = round(time.monotonic() - start, 4)
    # A missing premise, resource limit, or unimplemented feature never
    # supplies a decision, even for an input that permits either outcome.
    accepted = row['status'] == 'accepted'
    refused = row['status'] in ('rejected', 'refused')
    row['passed'] = ((accepted and category != 'bad') or (refused and category != 'good'))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--arena', metavar='LABEL=DIRECTORY', action='append', default=[])
    parser.add_argument('--hostile', action='store_true')
    parser.add_argument('--conversions', action='store_true')
    parser.add_argument('--versions', action='store_true')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--linked', action='store_true',
                        help='exercise --engine derived with its own admission limits')
    parser.add_argument('--work', type=int)
    parser.add_argument('--fuel', type=int)
    parser.add_argument('--timeout', type=float, default=120)
    parser.add_argument('--output', type=Path, required=True, help='new JSON lines report')
    args = parser.parse_args()
    if not (args.arena or args.hostile or args.conversions or args.versions):
        parser.error('select one or more suites')
    if args.linked and (args.work is not None or args.fuel is not None):
        parser.error('--work and --fuel are specific to the standalone reader')
    if args.work is None:
        args.work = 160000000
    if args.fuel is None:
        args.fuel = 160
    if args.jobs < 1 or min(args.work, args.fuel) < 0 or not 0 < args.timeout < float('inf'):
        parser.error('invalid job count or limits')
    repository = args.mettapedia.resolve(strict=True)
    binary = args.binary.resolve(strict=True)
    tally = Counter()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        cases = list(arena(args.arena))
        if args.arena:
            counts = Counter(cat for _, cat, _ in cases)
            print('Arena', dict(counts), flush=True)
            if len(args.arena) == 3:
                require(counts == Counter(good=390, bad=294, either=11), counts)
                require(sorted(Counter(label.split('/')[0] for label, _, _ in cases).values())
                        == [13, 238, 444], 'wrong Arena collections')
        if args.hostile:
            cases.extend(controls(repository, tmp))
        if args.conversions:
            cases.extend(conversions(tmp))
        if args.versions:
            cases.extend(versions(tmp))
        require(len({label for label, _, _ in cases}) == len(cases), 'duplicate case')
        identity = dict(binary=hashlib.sha256(binary.read_bytes()).hexdigest(), timeout=args.timeout)
        if args.linked:
            reader = binary
            identity.update(engine='derived', policy='open')
        else:
            start = time.monotonic()
            reader = Reader(binary, repository / 'metta/gslt/module', tmp,
                            cache=ROOT / 'runtime/lean/gslt-cache')
            print('Preparation seconds', round(time.monotonic() - start, 3), flush=True)
            identity.update(program=hashlib.sha256(reader.kernel.read_bytes()).hexdigest(),
                            fuel=args.fuel, allowance=args.work)
        with args.output.open('x') as out, ThreadPoolExecutor(args.jobs) as pool:
            pending = [pool.submit(observe, reader, case, args) for case in cases]
            for future in as_completed(pending):
                row = future.result()
                tally[row['cat'], row['status'], row['passed']] += 1
                print(json.dumps({**identity, **row}), file=out, flush=True)
                if not row['passed']:
                    print(row['id'], row['status'], row['reason'], flush=True)
    require(identity['binary'] == hashlib.sha256(binary.read_bytes()).hexdigest(),
            'checker changed during qualification')
    good = sum(n for (_, _, ok), n in tally.items() if ok)
    print(good, 'of', len(cases), dict(tally))
    return int(good != len(cases))


if __name__ == '__main__':
    sys.exit(main())
