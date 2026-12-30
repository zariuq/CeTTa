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
from lean_test_support import GRAMMAR, Reader, require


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


def argument_cases(kernel):
    """A variable can observe any data input. A constant function may discard it."""
    for arity in (1, 2, 3, 5, 7):
        for at in range(arity):
            for kind in ('same', 'distinct', 'beta', 'proof', 'discarded'):
                b = kernel.Counting()
                types = [b.nat] * arity
                left = [b.lit(j + 1) for j in range(arity)]
                right = left.copy()
                if kind == 'proof':
                    types[at] = b.ref('True')
                    b.add_thm('fact', b.arrow(b.nat, types[at])(0),
                              b.fun(b.nat, body=lambda _: b.ref('True.intro'))(0))
                    left[at] = b.call(b.ref('fact'), b.lit(at + 1))
                    right[at] = b.call(b.ref('fact'), b.lit(at + 2))
                elif kind == 'beta':
                    right[at] = b.call(b.fun(b.nat, body=lambda x: x), left[at])
                elif kind != 'same':
                    right[at] = b.lit(at + 2)
                ty = b.arrow(*types, b.nat)
                if kind == 'discarded':
                    f = b.define('discard', ty, b.fun(*types, body=lambda *_: b.lit(0)))
                    b.claim((), b.nat, lambda: b.call(f, *left), lambda: b.call(f, *right))
                else:
                    b.claim((ty,), b.nat, lambda f: b.call(f, *left), lambda f: b.call(f, *right))
                yield f'argument {at + 1} of {arity}, {kind}', b.encode(), kind != 'distinct'


def structural_cases():
    """Take the expected judgments from the fixtures, without querying a native checker."""
    import check_kernel as kernel
    from test_neutral_and_prop_args import let_assignment_controls, nested_proposition_controls
    for make in (kernel.metadata_indices, kernel.local_type_families, kernel.local_and_inductive_families,
                 kernel.indexed_fields, kernel.constant_cases, kernel.name_cases, kernel.component_cases,
                 kernel.level_name_cases, kernel.proof_name_cases, kernel.anonymous_cases,
                 kernel.nested_name_cases, kernel.changed_shift):
        yield from make()
    for make in (kernel.diagnosis_cases, kernel.position_cases, kernel.literal_type_cases, kernel.level_lists):
        for label, data, expected, *_ in make():
            # A native policy decline supplies no positive or negative reference judgment.
            if expected != 'declined':
                require(expected in ('accepted', 'rejected'), (label, expected))
                yield label, data, expected == 'accepted'
    for label, good, build in kernel.blocks.examples():
        for name in (('T',), ()):
            doc = kernel.spelled(T=name)
            build(doc)
            yield f'{label}, T is {name}', doc.encode(), good
    for label, data in kernel.blocks.contradictions():
        yield label, data, False
    yield from kernel.blocks.changed_records()
    for generate in (nested_proposition_controls, let_assignment_controls):
        for label, data, rc, _ in generate():
            yield label, data, rc == 0
    for label, data, good in kernel.comparison_cases(3):
        yield label, data, good
        for hint, changed in kernel.advice(data):
            yield f'{label}, {hint}', changed, good
    yield from argument_cases(kernel)


def structures(tmp):
    for i, (label, data, good) in enumerate(structural_cases()):
        path = tmp / f'structure-{i}.ndjson'
        path.write_bytes(data)
        yield f'structure/{i} {label}', 'good' if good else 'bad', path


def observe(reader, case, args):
    label, category, path = case
    with path.open('rb') as source:
        digest = hashlib.file_digest(source, 'sha256').hexdigest()
    row = dict(id=label, cat=category, sha256=digest)
    start = time.monotonic()
    try:
        row.update(asdict(reader.check_file(path, timeout=args.timeout, work=args.work, policy=args.policy,
                                            compact_input=args.compact_input,
                                            portable_core=args.portable_core)))
    except subprocess.TimeoutExpired:
        row.update(status='timeout', reason='wall')
    except (AssertionError, UnicodeError, OSError, TypeError, ValueError) as err:
        row.update(status='fault', reason=str(err)[-320:])
    row['elapsed'] = round(time.monotonic() - start, 4)
    # A missing premise, resource limit, or unimplemented feature never
    # supplies a decision, even for an input that permits either outcome.
    accepted = row['status'] == 'accepted'
    refused = row['status'] == 'refused'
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
    parser.add_argument('--structure', action='store_true',
                        help='check signed name, family, literal and conversion fixtures')
    parser.add_argument('--policy', choices=('open', 'standard', 'sealed'), default='open')
    parser.add_argument('--reader', choices=GRAMMAR, default='transform')
    parser.add_argument('--compact-input', action='store_true')
    parser.add_argument('--portable-core', action='store_true',
                        help='explicitly allow the pure dependent-function fragment under an unknown format')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--work', type=int, default=10**12)
    parser.add_argument('--timeout', type=float, default=120)
    parser.add_argument('--output', type=Path, required=True, help='new JSON lines report')
    args = parser.parse_args()
    if not (args.arena or args.hostile or args.conversions or args.versions or args.structure):
        parser.error('select one or more suites')
    if args.jobs < 1 or args.work <= 0 or not 0 < args.timeout < float('inf'):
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
        if args.structure:
            cases.extend(structures(tmp))
        require(len({label for label, _, _ in cases}) == len(cases), 'duplicate case')
        identity = dict(binary=hashlib.sha256(binary.read_bytes()).hexdigest(), timeout=args.timeout,
                        input_reader=args.reader, compact_input=args.compact_input,
                        portable_core=args.portable_core)
        start = time.monotonic()
        reader = Reader(binary, tmp, reader=args.reader)
        print('Preparation seconds', round(time.monotonic() - start, 3), flush=True)
        grammar = GRAMMAR[args.reader]
        identity.update(program=hashlib.sha256(reader.program.read_bytes()).hexdigest(),
                        reader=hashlib.sha256(reader.program.with_suffix(grammar).read_bytes()).hexdigest()
                        if grammar else None,
                        allowance=args.work, policy=args.policy)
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
