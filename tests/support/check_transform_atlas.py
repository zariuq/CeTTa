#!/usr/bin/env python3
"""Check the recursive lab example through the public HE and PeTTa operations."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def lark(n):
    term = '"X"'
    for i in range(1, n + 1):
        atom = f'"X{i}"'
        term = f'(fn ((param {atom} island)) (view {atom} {term}))'
    return f'(atlas lark (ticket {n}) (depth {n+1}) (journal {n} (free ("X")) {term}))'


def wren(n):
    term = ('sky', '(signal sky)', '(answer (signal sky))')[n]
    return f'(atlas wren (ticket {n}) (depth 2) (journal {n} (free ()) {term}))'


def check(binary, language, profile):
    example = ROOT / 'examples' / 'atlas.metta'
    source = example.read_text()
    extra = ''.join('!(atlas:advance &dock lark)\n' for _ in range(4))
    source += '\n' + extra + '!(atlas:inspect &dock lark)\n!(atlas:inspect &dock wren)\n'
    cmd = [binary, '--lang', language]
    if profile:
        cmd.extend(['--profile', profile])
    result = subprocess.run([*cmd, '-e', source], cwd=ROOT, capture_output=True, text=True, check=True)
    expected = [lark(0), '(1)', '(1)', '(1)', lark(3),
                wren(0), '(1)', wren(1), '(1)', wren(2), '()', wren(2), lark(3),
                '(1)', '(1)', '(1)', '(1)', lark(7), wren(2)]
    if language == 'he':
        expected = ['[()]'] * 5 + [f'[{value}]' for value in expected]
    else:
        expected = ['true'] * 4 + expected
    observed = result.stdout.splitlines()
    if observed != expected:
        first = next((i for i, (x, y) in enumerate(zip(observed, expected)) if x != y),
                     min(len(observed), len(expected)))
        raise RuntimeError((language, profile, first, expected[first:first+1],
                            observed[first:first+1], result.stderr))
    return len(expected)


if __name__ == '__main__':
    executable = str(Path(sys.argv[1]).resolve(strict=True))
    count = sum(check(executable, lang, profile)
                for lang in ('he', 'petta') for profile in (None, 'extended'))
    print(f'PASS: {count} atlas observations, fresh binders, new rules and spent permissions')
