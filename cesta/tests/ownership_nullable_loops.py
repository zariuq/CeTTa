"""Non-null facts must be loop invariants; break exits retain their changes."""
import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path
from corpus import WORKSPACE
import subprocess

from oracles.pro_compact_cesta import parse

ROOT = Path(__file__).resolve().parent.parent
CASES = []
for tag, name, verdict, code, harness in parse((ROOT / 'tests/ownership/nullable-loops.metta').read_bytes()):
    assert tag == 'NullableLoop' and verdict in ('true', 'false')
    CASES.append((name.data.decode(), verdict == 'true', code.data.decode(), harness.data.decode()))
assert len(CASES) == 15 and sum(row[1] for row in CASES) == 7


def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--cesta', type=Path, default=ROOT / 'build/cesta')
    ap.add_argument('--output', type=Path, default=ROOT / 'build/ownership-nullable-loops')
    ap.add_argument('--lean-root', type=Path); ap.add_argument('--admit', action='store_true'); args = ap.parse_args()
    if args.admit and args.lean_root is None: args.lean_root = WORKSPACE / 'Mettapedia/lean/mettapedia'
    w = args.output.resolve(); w.mkdir(parents=True, exist_ok=True); records = []; plans = {}
    prefix = 'typedef struct Label {const char *text;} Label;\n'
    for name, accepted, body, harness in CASES:
        contract = '(function clear (stores 0 static))' if 'int clear(' in body else ''
        authored = '(cesta native-c/1 compact-c/2 (unit (ownership (check-all) (record Label (field text (static nullable))) ' + contract + ') (native "' + (prefix + body).replace('"', '\\"') + '")))\n'
        source = w / (name + '.cesta'); source.write_text(authored)
        for cc in ('gcc', 'clang'):
            c = w / (name + '-' + cc + '.c')
            plan = c.with_suffix('.plan')
            result = subprocess.run([str(args.cesta.resolve()), 'export-c', str(source), '--std=c11', '--cc', cc, '-o', str(c), '--plan', str(plan)], capture_output=True)
            assert (result.returncode == 0) == accepted, (name, cc, result.stderr.decode()[-4000:])
            if not accepted:
                assert b'ownership' in result.stderr and (b'non-null' in result.stderr or b'nullable' in result.stderr), (name, result.stderr)
                continue
            plans[hashlib.sha256(plan.read_bytes()).hexdigest()] = plan
            unit = w / (name + '-' + cc + '-run.c'); unit.write_text(c.read_text() + '\nint main(void){' + harness + '}\n')
            for mode, flags in [('O0', ['-O0']), ('O2', ['-O2']), ('SAN', ['-O1', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-pie', '-no-pie'])]:
                binary = w / (name + '-' + cc + '-' + mode)
                subprocess.run([cc, '-std=c11', '-Wall', '-Wextra', '-Wpedantic', '-Werror', *flags, str(unit), '-o', str(binary)], check=True)
                observed = subprocess.run([str(binary)], capture_output=True, env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1:abort_on_error=1'})
                assert observed.returncode == 0, (name, cc, mode, observed.stderr.decode()[-3000:])
                records.append(dict(case=name, compiler=cc, mode=mode))
    admission = []
    if args.lean_root:
        native = importlib.import_module('ownership_admission')
        for i, plan in enumerate(plans.values()):
            record, = native.parse(plan.read_bytes())
            admission.append(native.admit_record(record, w / f'Loop{i}.lean', args.lean_root.resolve()))
    (w / 'summary.json').write_text(json.dumps(dict(accepted=sum(c[1] for c in CASES), refused=sum(not c[1] for c in CASES), runtime=records, admission=admission), indent=2) + '\n')
    print('Loop nullability:', sum(c[1] for c in CASES), 'positive;', sum(not c[1] for c in CASES), 'refusals; GCC/Clang/SAN')


if __name__ == '__main__': main()
