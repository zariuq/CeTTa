"""Pointwise reference-record arrays use their C extents and ordinary loans."""
import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path
from corpus import WORKSPACE
import subprocess

ROOT = Path(__file__).resolve().parent.parent

FIXTURES = ROOT / 'tests/ownership'
C_TYPES = (FIXTURES / 'array-types.h').read_text()
PRELUDE = (FIXTURES / 'arrays.cesta.in').read_text().rstrip('\n').replace('TYPES', C_TYPES)
# Each row contains the name, contract, C function, verdict and runtime assertions.
ROWS = json.loads((FIXTURES / 'arrays.json').read_text())
CASES = [(name, contract, source, accepted) for name, contract, source, accepted, _ in ROWS]
RUNTIME = {name: main for name, _, _, _, main in ROWS if main}


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--cesta', type=Path, required=True)
    ap.add_argument('--output', type=Path, default=ROOT / 'build/ownership-arrays')
    ap.add_argument('--runtime', action='store_true')
    ap.add_argument('--lean-root', type=Path); ap.add_argument('--admit', action='store_true'); args = ap.parse_args()
    if args.admit and args.lean_root is None: args.lean_root = WORKSPACE / 'Mettapedia/lean/mettapedia'
    w = args.output.resolve(); w.mkdir(parents=True, exist_ok=True); records = []; plans = {}
    for name, contract, body, accepted in CASES:
        text = PRELUDE.replace('CONTRACT', contract).replace('BODY', body.replace('"', '\\"'))
        source = w / (name + '.cesta'); source.write_text(text)
        for cc in ('gcc', 'clang'):
            out = w / (name + '-' + cc + '.c'); plan = out.with_suffix('.plan')
            result = subprocess.run([str(args.cesta.resolve()), 'export-c', str(source), '--cc', cc, '--std=c11', '-o', str(out), '--plan', str(plan)], capture_output=True)
            assert (result.returncode == 0) == accepted, (name, cc, result.stderr.decode()[-4000:])
            if accepted:
                subprocess.run([cc, '-std=c11', '-Wall', '-Wextra', '-Werror', '-fsyntax-only', str(out)], check=True)
                plans[hashlib.sha256(plan.read_bytes()).hexdigest()] = plan
            else: assert b'ownership' in result.stderr, (name, result.stderr)
            records.append(dict(case=name, compiler=cc, accepted=accepted,
                                plan_sha256=hashlib.sha256(plan.read_bytes()).hexdigest() if accepted else None))
    admission = []
    if args.lean_root:
        native = importlib.import_module('ownership_admission')
        for i, plan in enumerate(plans.values()):
            record, = native.parse(plan.read_bytes())
            admission.append(native.admit_record(record, w / f'Array{i}.lean', args.lean_root.resolve()))
    runtime = []
    if args.runtime:
        prefix = '#include <stddef.h>\n#include <stdlib.h>\n' + C_TYPES
        for name, contract, body, accepted in CASES:
            if not accepted: continue
            assert name in RUNTIME, name
            harness = '\nint main(void){' + RUNTIME[name] + '}\n'
            for cc in ('gcc', 'clang'):
                for label, flags in [('O0', ['-O0']), ('O2', ['-O2']), ('SAN', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-pie', '-no-pie'])]:
                    binaries = []
                    for route, text in [('plain', prefix + body + harness), ('checked', (w / (name + '-' + cc + '.c')).read_text() + harness)]:
                        directory = w / 'runtime' / name / cc / label / route; directory.mkdir(parents=True, exist_ok=True)
                        source = directory / 'unit.c'; source.write_text(text); binary = directory / 'run'
                        subprocess.run([cc, '-std=c11', *flags, str(source), '-o', str(binary)], check=True)
                        result = subprocess.run([str(binary)], capture_output=True,
                                                env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1:abort_on_error=1'})
                        assert result.returncode == 0, (name, cc, label, route, result.stderr.decode()[-3000:])
                        binaries.append(binary.read_bytes())
                    if label != 'SAN': assert binaries[0] == binaries[1], (name, cc, label, 'annotation erasure changed binary')
                    runtime.append(dict(case=name, compiler=cc, mode=label, routes=2, identical_binary=label != 'SAN'))
    (w / 'summary.json').write_text(json.dumps(dict(cases=records, admission=admission, runtime=runtime), indent=2) + '\n')
    print('Reference arrays:', sum(c[3] for c in CASES), 'positive cases;', sum(not c[3] for c in CASES), 'refusals; GCC and Clang')


if __name__ == '__main__': main()
