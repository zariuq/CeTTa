"""Structured JSON diagnostics across ownership, checked-c/1 and link-check."""

import argparse
import json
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


def parse_json_lines(text):
    lines = [line for line in text.splitlines() if line.strip()]
    assert lines, f"expected at least one JSON line, got: {text!r}"
    return [json.loads(line) for line in lines]


def native_unit(body, contracts='', include=''):
    inc = f'    (include "{include}")\n' if include else ''
    extra = ''.join(f'\n      {line}' for line in contracts.splitlines() if line.strip())
    return (
        '(cesta native-c/1 compact-c/2\n'
        '  (unit\n'
        f'    (ownership (check-all){extra})\n'
        f'{inc}'
        f'    (native {json.dumps(body)})))\n'
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    work = Path(tempfile.mkdtemp(prefix='json-diagnostics-', dir=ROOT / 'build'))
    try:
        # 1. Loan conflict: exclusive write while a shared loan is live.
        conflict = work / 'conflict.cesta'
        conflict.write_text(native_unit(
            'int mutate(int *x) {\n'
            '    const int *r = x;\n'
            '    *x = 7;\n'
            '    return *r;\n'
            '}\n'
        ))
        res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                   '-fsyntax-only', str(conflict)], accepted=False)
        diags = parse_json_lines(res.stderr)
        d = diags[0]
        assert d['severity'] == 'error', d
        assert d['kind'] == 'loan-conflict', d
        assert d['function'] == 'mutate', d
        assert d['permission'] == 'exclusive', d
        assert isinstance(d['loan'], int), d
        assert isinstance(d['range'], dict) and set(d['range']) == {'root', 'first', 'count'}, d
        assert isinstance(d['conflict'], dict), d
        assert isinstance(d['conflict']['loan'], int), d
        assert d['conflict']['permission'] == 'shared', d
        assert d['conflict']['file'].endswith('conflict.cesta'), d
        assert d['conflict']['line'] > 0, d
        assert isinstance(d['region'], int), d
        assert d['file'].endswith('conflict.cesta') and d['line'] > 0, d

        # 2. Unchecked foreign call from a checked body.
        foreign = work / 'unchecked_call.cesta'
        foreign.write_text(native_unit(
            'extern int mystery(int v);\n'
            'int caller(int v) { return mystery(v); }\n'
        ))
        res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                   '-fsyntax-only', str(foreign)], accepted=False)
        d = parse_json_lines(res.stderr)[0]
        assert d['severity'] == 'error' and d['kind'] == 'unchecked-call', d
        assert d['function'] == 'caller' and d['symbol'] == 'mystery', d

        # 3. Use after release (suspended / ended ownership).
        uaf = work / 'use_after_release.cesta'
        uaf.write_text(native_unit(
            '#include <stdlib.h>\n'
            'int bad_uaf(void) {\n'
            '    int *p = (int *)malloc(sizeof(int));\n'
            '    if (!p) return 0;\n'
            '    *p = 3;\n'
            '    free(p);\n'
            '    return *p;\n'
            '}\n',
            '(allocator heap malloc free (obligation "Standard heap allocator."))'
        ))
        res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                   '-fsyntax-only', str(uaf)], accepted=False)
        d = parse_json_lines(res.stderr)[0]
        assert d['severity'] == 'error', d
        assert d['kind'] == 'use-after-move', d
        assert d['function'] == 'bad_uaf', d

        # 4. Contract error inside a header .h.ownership file.
        inc_dir = work / 'inc'
        inc_dir.mkdir()
        (inc_dir / 'bad.h').write_text('int f(int *p);\n')
        (inc_dir / 'bad.h.ownership').write_text(
            '(cesta ownership-interface/1\n  (bogus-clause f))\n'
        )
        bad_if = work / 'bad_iface.cesta'
        bad_if.write_text(native_unit('int f(int *p) { return *p; }\n', include='bad.h'))
        res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                   f'-I{inc_dir}', '-fsyntax-only', str(bad_if)], accepted=False)
        d = parse_json_lines(res.stderr)[0]
        assert d['severity'] == 'error' and d['kind'] == 'contract-error', d
        assert d['file'].endswith('bad.h.ownership') and d['line'] == 2, d

        # 5. Valid ownership unit passes cleanly with empty stderr.
        good = work / 'good.cesta'
        good.write_text(native_unit('int add_one(int *p) { *p += 1; return *p; }\n'))
        res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                   '-fsyntax-only', str(good)], accepted=True)
        assert res.stderr.strip() == '', res.stderr

        # 6. checked check --json: positive and negative controls.
        copy_span = ROOT / 'checked/examples/CopySpan.cesta'
        res = run([cesta, 'checked', 'check', '--json', str(copy_span)], accepted=True)
        doc = json.loads(res.stdout)
        assert doc['format'] == 'cesta.checked.v1' and doc['ok'] is True, doc
        assert doc['functions'] >= 1 and doc['diagnostics'] == [], doc

        bad_checked = work / 'bad_checked.cesta'
        bad_checked.write_text(
            '(cesta checked-c/1\n'
            '  (module bad\n'
            '    (fn bad_write ((src (read u8))) u8\n'
            '      (store src 0 1)\n'
            '      (return 0))))\n'
        )
        res = run([cesta, 'checked', 'check', '--json', str(bad_checked)], accepted=False)
        doc = json.loads(res.stdout)
        assert doc['format'] == 'cesta.checked.v1' and doc['ok'] is False, doc
        assert len(doc['diagnostics']) == 1, doc
        assert doc['diagnostics'][0]['severity'] == 'error', doc
        assert doc['diagnostics'][0]['file'].endswith('bad_checked.cesta'), doc
        assert doc['diagnostics'][0]['line'] > 0, doc

        # 7. link-check --json: composed, checked mismatch, and unchecked difference.
        lc = work / 'lc'
        lc.mkdir()
        (lc / 'api.h').write_text('const int *peek(const int *x);\nvoid reset_u(int *x);\n')
        (lc / 'api.h.ownership').write_text(
            '(cesta ownership-interface/1\n'
            '  (function peek (returns-borrow 0 nullable))\n'
            '  (unchecked reset_u (obligation "Writes zero.")))\n'
        )
        (lc / 'def.cesta').write_text(native_unit(
            'const int *peek(const int *x) { return x; }\n'
            'void reset_u(int *x) { *x = 0; }\n',
            include='api.h'
        ))
        (lc / 'use.cesta').write_text(native_unit(
            'int run(int *x) { const int *p = peek(x); int v = p ? *p : 0; reset_u(x); return v; }\n',
            include='api.h'
        ))
        run([cesta, 'cc', '--cc', 'gcc', '--contracts', str(lc / 'def.contracts'),
             '-std=c11', f'-I{lc}', '-fsyntax-only', str(lc / 'def.cesta')])
        run([cesta, 'cc', '--cc', 'gcc', '--contracts', str(lc / 'use.contracts'),
             '-std=c11', f'-I{lc}', '-fsyntax-only', str(lc / 'use.cesta')])
        res = run([cesta, 'link-check', '--json', '--program', 'demo',
                   str(lc / 'def.contracts'), str(lc / 'use.contracts')], accepted=True)
        doc = json.loads(res.stdout)
        assert doc['format'] == 'cesta.link-check.v1' and doc['ok'] is True, doc
        assert doc['program'] == 'demo', doc
        assert doc['summary']['units'] == 2 and doc['summary']['checked_calls'] == 1, doc
        assert doc['summary']['unchecked'] == 1 and doc['summary']['mismatches'] == 0, doc
        assert doc['diagnostics'] == [], doc

        # Checked mismatch in link-check --json.
        (lc / 'bad_use.cesta').write_text(native_unit(
            'const int *peek(const int *x);\n'
            'int run(int *x) { const int *p = peek(x); return *p; }\n',
            '(foreign peek (returns-borrow 0) (obligation "Non-null peek."))'
        ))
        run([cesta, 'cc', '--cc', 'gcc', '--contracts', str(lc / 'bad_use.contracts'),
             '-std=c11', '-fsyntax-only', str(lc / 'bad_use.cesta')])
        res = run([cesta, 'link-check', '--json', '--program', 'demo',
                   str(lc / 'def.contracts'), str(lc / 'bad_use.contracts')], accepted=False)
        doc = json.loads(res.stdout)
        assert doc['format'] == 'cesta.link-check.v1' and doc['ok'] is False, doc
        assert doc['summary']['mismatches'] == 1, doc
        assert len(doc['diagnostics']) == 1, doc
        d0 = doc['diagnostics'][0]
        assert d0['severity'] == 'error' and d0['kind'] == 'link-contract-mismatch', d0
        assert d0['symbol'] == 'peek' and d0['what'] == 'ownership contract', d0
        assert d0['call']['file'].endswith('bad_use.cesta') and d0['definition']['file'].endswith('def.cesta'), d0

        # Unchecked differing warning in link-check --json.
        (lc / 'warn_use.cesta').write_text(native_unit(
            'void reset_u(int *x);\n'
            'void run(int *x) { reset_u(x); }\n',
            '(foreign reset_u (nullable 0) (obligation "Ignores null."))'
        ))
        run([cesta, 'cc', '--cc', 'gcc', '--contracts', str(lc / 'warn_use.contracts'),
             '-std=c11', '-fsyntax-only', str(lc / 'warn_use.cesta')])
        res = run([cesta, 'link-check', '--json', '--program', 'demo',
                   str(lc / 'def.contracts'), str(lc / 'warn_use.contracts')], accepted=True)
        doc = json.loads(res.stdout)
        assert doc['ok'] is True and doc['summary']['differing'] == 1, doc
        assert doc['diagnostics'][0]['severity'] == 'warning', doc
        assert doc['diagnostics'][0]['kind'] == 'link-unchecked-difference', doc
        assert doc['diagnostics'][0]['symbol'] == 'reset_u', doc

        print('json diagnostics: ownership, checked-c/1 and link-check JSON controls passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
