"""Check both encodings of variable positions against explicit lists of indices."""

import argparse
import json
import tempfile
from itertools import combinations
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[3]


def vector(items):
    return '(' + ' '.join(map(str, items)) + ')'


def packed(items):
    return f'(FirstSlots {len(items)})' if items and items == tuple(range(len(items))) else vector(items)


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def questions():
    # Keep both the order of the sources and the multiplicity of their
    # values. Local positions and universe names are separate namespaces.
    inputs = ('x', 'x', 'z', 't', 'y', 't')
    labels = ('u0', 'u1')
    readings = tuple(subsets(range(len(inputs))))
    for a in readings:
        left = packed(a)
        yield f'(indices:list {left})', vector(a)
        yield f'(indices:count {left})', str(len(a))
        yield f'(indices:inside {left})', packed((0, *(i + 1 for i in a)))
        yield f'(indices:outside {left})', packed(tuple(i - 1 for i in a if i))
        yield f'(indices:outside (indices:inside {left}))', left
        yield f'(indices:select {vector(inputs)} {left})', vector(inputs[i] for i in a)
        for i in range(len(inputs) + 1):
            yield f'(collapse (indices:rank {left} {i}))', vector([a.index(i)] if i in a else [])
        for b in readings:
            result = tuple(sorted(set(a).union(b)))
            yield f'(indices:union {left} {packed(b)})', packed(result)
        for uses in subsets(a):
            for levels in subsets(labels):
                # Include level-only terms, regions reading all variables
                # but no levels and regions with both kinds of dependency.
                env = vector([inputs[i] for i in a] + list(labels))
                site = f'(indices:projection {left} {vector(labels)} {packed(uses)} {vector(levels)})'
                expected = vector([inputs[i] for i in uses] + list(levels))
                yield f'(indices:select {env} {site})', expected
    yield '(indices:count (indices:union (FirstSlots 120000) (120000)))', '120001'
    yield '(indices:outside (indices:inside (FirstSlots 120000)))', '(FirstSlots 120000)'
    yield '(indices:projection (FirstSlots 120000) () (FirstSlots 119999) ())', '(FirstSlots 119999)'
    yield '(collapse (indices:projection (FirstSlots 2) () (2) ()))', '()'
    yield '(collapse (indices:select (a b) (FirstSlots 3)))', '()'


def run(binary, tasks):
    # Bound the amount of source sent in each invocation. Reuse a single
    # import and check that every question returned exactly one line.
    program = '!(import! &self "lib/system.metta")\n!(import! &self "lib/proof/BinderReads.metta")\n'
    program += ''.join(f'!(println! {call})\n' for call, _ in tasks)
    program += '!(system:exit 0)\n'
    result = subprocess.run([binary, '--lang', 'petta', '--no-results', '-e', program],
                            cwd=ROOT, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f'exit {result.returncode} after {len(result.stdout.splitlines())} answers. '
                           f'{result.stderr[:480]}')
    observed = result.stdout.splitlines()
    for (call, expected), actual in zip(tasks, observed):
        if expected != actual:
            raise ValueError(f'{call} expected {expected}, got {actual}')
    if len(observed) != len(tasks) or result.stderr:
        raise ValueError(f'{len(tasks)} questions returned {len(observed)} answers {result.stderr[:200]}')


def repeated_bindings(binary):
    """The same closed term many times, with each annotation retained."""
    # The body selects the outermost value. The last annotation is
    # therefore an independent obligation even though that value is unused.
    depth = 128
    start = [
        {"meta": {"format": {"version": "3.2.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "chain"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 0},
        {"ie": 1, "sort": 1},
        {"ie": 2, "bvar": depth - 1},
    ]
    body = [{"ie": k + 3, "letE": {"body": k + 2, "name": 1, "nondep": False,
                                   "type": 1, "value": 0}} for k in range(depth)]
    definition = {"def": {"name": 1, "all": [1], "hints": "abbrev", "levelParams": [],
                          "safety": "safe", "type": 1, "value": depth + 2}}

    with tempfile.TemporaryDirectory() as work:
        source, witness = Path(work) / 'bindings.ndjson', Path(work) / 'claims'
        search = (f'!(import! &self "lib/lean_search.metta") '
                  f'!(search:main {json.dumps(str(source))} 155000 true)')
        replay = (f'!(import! &self "lib/lean_check.metta") '
                  f'!(check:main {json.dumps(str(source))} {json.dumps(str(witness))})')

        def ask(form):
            result = subprocess.run([binary, '--lang', 'petta', '--no-results', '-e', form],
                                    cwd=ROOT, capture_output=True, text=True)
            if result.stderr:
                raise ValueError(f'checker diagnostics {result.stderr[:200]}')
            return result.returncode, result.stdout.splitlines()

        def write():
            source.write_text(''.join(json.dumps(r) + '\n' for r in [*start, *body, definition]))

        write()
        status, lines = ask(search)
        if status != 0 or lines[-1:] != ['(Verified 1)']:
            raise ValueError(f'valid chain stopped at {lines[-1:]}')
        witness.write_text('\n'.join(lines) + '\n')
        if ask(replay) != (0, ['(Verified 1)']):
            raise ValueError('fresh replay failed')
        for k in (0, depth // 2, depth - 1):
            body[k]['letE']['type'] = 0
            write()
            code, rejection = ask(replay)
            if code != 1 or len(rejection) != 1 or not rejection[0].startswith('(Invalid 0 '):
                raise ValueError(f'annotation {k} escaped independent replay')
            status, new = ask(search)
            if status != 1 or new[-1:] != rejection:
                raise ValueError(f'annotation {k} escaped fresh checking')
            body[k]['letE']['type'] = 1
        print(f'PASS {depth} closed bindings, unused, intermediate and used annotation changes')


def verify(binary):
    cases = list(questions())
    for i in range(0, len(cases), 256):
        run(binary, cases[i:i + 256])
    print(f'PASS {len(cases)} binder and environment comparisons')
    repeated_bindings(binary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    verify(binary)


if __name__ == '__main__':
    main()
