"""Plain .c files opting into ownership checks via adjacent FILE.c.ownership."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from ownership_core import ROOT, BINARY


def run(args, accepted=True, cwd=None):
    result = subprocess.run(list(map(str, args)), capture_output=True, text=True, cwd=cwd)
    assert (result.returncode == 0) == accepted, (
        args, result.returncode, result.stdout[-2000:], result.stderr[-4000:]
    )
    return result


FIXTURES = ROOT / 'tests/sidecar'
API_H = (FIXTURES / 'project/include/acc.h').read_text()
API_H_OWN = (FIXTURES / 'project/include/acc.h.ownership').read_text()
ACC_C = (FIXTURES / 'project/src/acc.c').read_text()
ACC_C_OWN = (FIXTURES / 'project/src/acc.c.ownership').read_text()
MAIN_C = (FIXTURES / 'project/src/main.c').read_text()
MAIN_C_OWN = (FIXTURES / 'project/src/main.c.ownership').read_text()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    work = Path(tempfile.mkdtemp(prefix='plain-c-sidecar-', dir=ROOT / 'build'))
    try:
        # 1. Pure plain .c project with .c.ownership sidecars builds, checks, audits,
        #    and also compiles untouched with plain gcc directly.
        proj = work / 'pure-c'
        files = {
            'include/acc.h': API_H,
            'include/acc.h.ownership': API_H_OWN,
            'src/acc.c': ACC_C,
            'src/acc.c.ownership': ACC_C_OWN,
            'src/main.c': MAIN_C,
            'src/main.c.ownership': MAIN_C_OWN,
        }
        for rel, text in files.items():
            (proj / rel).parent.mkdir(parents=True, exist_ok=True)
            (proj / rel).write_text(text)
        (proj / 'cesta.project').write_text((FIXTURES / 'project/cesta.project').read_text())

        # Plain GCC still compiles untouched .c files ("C stays valid").
        run(['gcc', '-std=c11', '-O2', '-Wall', '-Werror', '-Iinclude',
             'src/acc.c', 'src/main.c', '-o', str(work / 'plain-gcc-app')], cwd=proj)
        run([work / 'plain-gcc-app'])

        # cesta build checks both plain .c files, writes .contracts, link-checks, and runs.
        for cc in ('gcc', 'clang'):
            bres = run([cesta, 'build', '--cc', cc], accepted=True, cwd=proj)
            assert 'contracts: 2 units; 2 calls into other units meet checked definitions' in bres.stderr, bres.stderr
            run([proj / 'out/app/app'])

        # cesta check --json sees 2 checked units, 0 unannotated, 2 verified cross-unit calls.
        cres = run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        cdoc = json.loads(cres.stdout)
        assert cdoc['ok'] is True, cdoc
        assert cdoc['targets'][0]['checked_units'] == 2, cdoc
        assert cdoc['targets'][0]['unannotated_sources'] == 0, cdoc
        assert cdoc['targets'][0]['checked_calls'] == 2, cdoc

        # cesta audit --json lists checked functions (including internal clamp_next) and 0 unannotated.
        ares = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        adoc = json.loads(ares.stdout)
        assert adoc['ok'] is True, adoc
        t = adoc['targets'][0]
        assert t['unannotated'] == [], t
        names = {(c['name'], c['linkage']) for c in t['checked']}
        assert ('clamp_next', 'internal') in names and ('acc_peek', 'external') in names, names

        # 2. Borrow conflict inside plain .c is rejected with structured JSON diagnostic.
        bad_c = work / 'bad_borrow.c'
        bad_c.write_text('int bad(int *x) { const int *r = x; *x = 9; return *r; }\n')
        (work / 'bad_borrow.c.ownership').write_text('(cesta ownership-unit/1 (check-all))\n')
        jres = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                    '-fsyntax-only', str(bad_c)], accepted=False)
        d = json.loads(jres.stderr.strip().splitlines()[0])
        assert d['kind'] == 'loan-conflict' and d['function'] == 'bad', d
        assert d['file'].endswith('bad_borrow.c') and d['permission'] == 'exclusive', d

        # 3. Malformed .c.ownership sidecar is refused with contract-error pointing at sidecar.
        malf_c = work / 'malf.c'
        malf_c.write_text('int ok_fn(int x) { return x + 1; }\n')
        (work / 'malf.c.ownership').write_text('(cesta ownership-unit/1\n  (bogus-form ok_fn))\n')
        mres = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                    '-fsyntax-only', str(malf_c)], accepted=False)
        d = json.loads(mres.stderr.strip().splitlines()[0])
        assert d['kind'] == 'contract-error' and d['file'].endswith('malf.c.ownership'), d

        # 4. Dependency freshness: editing .c.ownership triggers rebuild in cesta build.
        (proj / 'src/acc.c.ownership').write_text('(cesta ownership-unit/1\n  (check-all)\n  (bogus))\n')
        run([cesta, 'build', '--cc', 'gcc'], accepted=False, cwd=proj)
        (proj / 'src/acc.c.ownership').write_text(ACC_C_OWN)
        run([cesta, 'build', '--cc', 'gcc'], accepted=True, cwd=proj)

        # 5. Plain .c WITHOUT .c.ownership still compiles untouched as plain C.
        plain_c = work / 'unannotated.c'
        plain_c.write_text('int bad_alias(int *x) { const int *r = x; *x = 9; return *r; }\n')
        run([cesta, 'cc', '--cc', 'gcc', '-std=c11', '-fsyntax-only', str(plain_c)], accepted=True)

        # 6. (check-unit): checks all bodies physically in the .c file while ignoring
        #    uncalled static inline helpers in included headers; never trusts called
        #    header inlines without a contract and cannot be bypassed via #line.
        cu = work / 'check-unit'
        cu.mkdir()
        (cu / 'hdr.h').write_text((FIXTURES / 'unit/hdr.h').read_text())
        (cu / 'hdr.h.ownership').write_text((FIXTURES / 'unit/hdr.h.ownership').read_text())
        (cu / 'ok_unit.c').write_text((FIXTURES / 'unit/ok_unit.c').read_text())
        (cu / 'ok_unit.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        run([cesta, 'cc', '--cc', 'gcc', '-std=c11', f'-I{cu}', '-fsyntax-only',
             str(cu / 'ok_unit.c')], accepted=True)

        # Calling the unmarked header inline from checked code is still refused!
        (cu / 'calls_unmarked.c').write_text((FIXTURES / 'unit/calls_unmarked.c').read_text())
        (cu / 'calls_unmarked.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        ures = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{cu}',
                    '-fsyntax-only', str(cu / 'calls_unmarked.c')], accepted=False)
        ud = json.loads(ures.stderr.strip().splitlines()[0])
        assert ud['kind'] == 'unchecked-call' and ud['symbol'] == 'unused_hdr_inline', ud

        # #line spoofing inside the .c file cannot hide a body from (check-unit)!
        (cu / 'spoof.c').write_text((FIXTURES / 'unit/spoof.c').read_text())
        (cu / 'spoof.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        sres = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                    '-fsyntax-only', str(cu / 'spoof.c')], accepted=False)
        sd = json.loads(sres.stderr.strip().splitlines()[0])
        assert sd['kind'] == 'loan-conflict' and sd['function'] == 'hidden_bad', sd

        # Macro return types (<stdbool.h> bool) and header-macro-generated functions
        # expanded inside the .c file are STILL checked by (check-unit)!
        (cu / 'macro_hdr.h').write_text((FIXTURES / 'unit/macro_hdr.h').read_text())
        (cu / 'bool_ret.c').write_text((FIXTURES / 'unit/bool_ret.c').read_text())
        (cu / 'bool_ret.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        bres = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                    '-fsyntax-only', str(cu / 'bool_ret.c')], accepted=False)
        bd = json.loads(bres.stderr.strip().splitlines()[0])
        assert bd['kind'] == 'loan-conflict' and bd['function'] == 'bad_bool', bd

        (cu / 'macro_gen.c').write_text((FIXTURES / 'unit/macro_gen.c').read_text())
        (cu / 'macro_gen.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        mgres = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{cu}',
                     '-fsyntax-only', str(cu / 'macro_gen.c')], accepted=False)
        mgd = json.loads(mgres.stderr.strip().splitlines()[0])
        assert mgd['kind'] == 'loan-conflict' and mgd['function'] == 'generated_bad', mgd

        # 7. Last-use loan ending for local non-owning borrowed records (positive + negative controls).
        rec = work / 'record-nll'
        rec.mkdir()
        (rec / 'view.h').write_text((FIXTURES / 'views/view.h').read_text())
        (rec / 'view.h.ownership').write_text((FIXTURES / 'views/view.h.ownership').read_text())
        # Positive: view's last use precedes store_write -> accepted.
        (rec / 'ok_nll.c').write_text((FIXTURES / 'views/ok_nll.c').read_text())
        (rec / 'ok_nll.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        run([cesta, 'cc', '--cc', 'gcc', '-std=c11', f'-I{rec}', '-fsyntax-only',
             str(rec / 'ok_nll.c')], accepted=True)

        # Negative 1: reusing view after store_write -> loan-conflict.
        (rec / 'bad_reuse.c').write_text((FIXTURES / 'views/bad_reuse.c').read_text())
        (rec / 'bad_reuse.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        r1 = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{rec}',
                  '-fsyntax-only', str(rec / 'bad_reuse.c')], accepted=False)
        d1 = json.loads(r1.stderr.strip().splitlines()[0])
        assert d1['kind'] == 'loan-conflict' and d1['function'] == 'bad_reuse', d1

        # Negative 2: live pointer to the view struct (&v) held across store_write -> loan-conflict.
        (rec / 'bad_addr.c').write_text((FIXTURES / 'views/bad_addr.c').read_text())
        (rec / 'bad_addr.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        r2 = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{rec}',
                  '-fsyntax-only', str(rec / 'bad_addr.c')], accepted=False)
        d2 = json.loads(r2.stderr.strip().splitlines()[0])
        assert d2['kind'] == 'loan-conflict' and d2['function'] == 'bad_addr', d2

        # Negative 3: copied borrowed field pointer held across store_write -> loan-conflict.
        (rec / 'bad_copy.c').write_text((FIXTURES / 'views/bad_copy.c').read_text())
        (rec / 'bad_copy.c.ownership').write_text('(cesta ownership-unit/1\n  (check-unit))\n')
        r3 = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{rec}',
                  '-fsyntax-only', str(rec / 'bad_copy.c')], accepted=False)
        d3 = json.loads(r3.stderr.strip().splitlines()[0])
        assert d3['kind'] == 'loan-conflict' and d3['function'] == 'bad_copy', d3

        # Negative 4: borrowed record outliving local Store -> lifetime-escape.
        (rec / 'bad_escape.c').write_text((FIXTURES / 'views/bad_escape.c').read_text())
        (rec / 'bad_escape.c.ownership').write_text((FIXTURES / 'views/bad_escape.c.ownership').read_text())
        r4 = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11', f'-I{rec}',
                  '-fsyntax-only', str(rec / 'bad_escape.c')], accepted=False)
        d4 = json.loads(r4.stderr.strip().splitlines()[0])
        assert d4['kind'] == 'lifetime-escape' and d4['function'] == 'bad_escape', d4

        print('plain C sidecar: .c.ownership opt-in, (check-unit), record NLL, build, check, audit, JSON diagnostics and freshness passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
