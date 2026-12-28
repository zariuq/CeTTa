"""Cross-check recursion flags on written, mutual and nested constructors."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import inductive_blocks as blocks
from lean_test_support import ROOT, command, require, result
from metta_kernel.check_lean_kernel import check_export


def cases():
    examples = {name: write for name, valid, write in blocks.examples() if valid}
    for name in ('lists', 'mutual lists', 'a record', 'recursion through a function',
                 'one container of two is used'):
        doc = blocks.Library()
        examples[name](doc)
        raw = doc.encode()
        yield name, raw, True
        first, last = raw.rstrip(b'\n').rsplit(b'\n', 1)
        record = json.loads(last)
        # Keep the declarations, equations, field count and all other members fixed.
        for i, member in enumerate(record['inductive']['types']):
            for bit in ('isRec', 'isReflexive'):
                member[bit] = not member[bit]
                changed = json.dumps(record, separators=(',', ':')).encode()
                yield f'{name}, member {i}, flipped {bit}', first + b'\n' + changed + b'\n', False
                member[bit] = not member[bit]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('program', type=Path)
    parser.add_argument('--portable', type=Path, help='host for the independent PeTTa replay')
    parser.add_argument('--native', action='store_true', help='also check the native reader')
    args = parser.parse_args()
    binary, program = args.binary.resolve(strict=True), args.program.resolve(strict=True)
    portable = args.portable.resolve(strict=True) if args.portable else binary
    count = 0
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / 'block.ndjson'
        for name, data, valid in cases():
            path.write_bytes(data)
            if args.native:
                p = subprocess.run([binary, '--lang', 'lean', '--profile', 'open', '--explain', path],
                                   cwd=ROOT, capture_output=True)
                decision = json.loads(p.stdout)
                require(p.returncode == (0 if valid else 1) and
                        decision['verdict'] == ('accepted' if valid else 'rejected'), (name, decision))
            p = subprocess.run(command(binary, program, path, 2000000, 'json'),
                               cwd=ROOT, capture_output=True)
            answer = result(p.returncode, p.stdout, p.stderr)
            require(answer.status == ('accepted' if valid else 'refused'), (name, answer))
            if not valid:
                require(answer.reason == 'Flags' and answer.line == data.count(b'\n'), (name, answer))
            verdict, why, phase = check_export(portable, path, None, 155000)
            require(verdict == ('Verified' if valid else 'Refused'), (name, verdict, why, phase))
            count += 1
    print(f'PASS: {count} original and single-bit recursion flag controls')


if __name__ == '__main__':
    main()
