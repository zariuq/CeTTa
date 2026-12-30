"""cesta check: fast project and standalone semantic checking without final linking."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from ownership_core import ROOT, BINARY
from ownership_interfaces import HEADER, INTERFACE, DEFINER, EXTRA, CLIENT, unit


def run(args, accepted=True, cwd=None):
    result = subprocess.run(list(map(str, args)), capture_output=True, text=True, cwd=cwd)
    assert (result.returncode == 0) == accepted, (
        args, result.returncode, result.stdout[-2000:], result.stderr[-4000:]
    )
    return result


def make_project(work, name, files, targets):
    directory = work / name
    for rel, text in files.items():
        (directory / rel).parent.mkdir(parents=True, exist_ok=True)
        (directory / rel).write_text(text)
    (directory / 'cesta.project').write_text(
        '(cesta project/1 (out "out")\n'
        '  (profile hosted (flags "-std=c11" "-Wall" "-Werror"))\n'
        + targets + ')\n'
    )
    return directory


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    work = Path(tempfile.mkdtemp(prefix='project-check-', dir=ROOT / 'build'))
    try:
        # 1. Project check: multi-unit archive + executable checks without linking binaries.
        files = {
            'include/reader.h': HEADER,
            'include/reader.h.ownership': INTERFACE,
            'src/reader.cesta': unit(DEFINER + EXTRA),
            'src/client.cesta': unit(CLIENT),
        }
        targets = (
            '  (target reader (profile hosted) (kind archive) (sources "src/reader.cesta") (include "include"))\n'
            '  (target app (profile hosted) (sources "src/client.cesta") (include "include") (depends reader) (link "out/reader/libreader.a"))\n'
        )
        proj = make_project(work, 'ok-proj', files, targets)
        res = run([cesta, 'check', '--cc', 'gcc', '-j', '2'], accepted=True, cwd=proj)
        assert not (proj / 'out/app/app').exists(), 'cesta check must not link final executable'
        assert not (proj / 'out/reader/libreader.a').exists(), 'cesta check must not archive .a'
        assert 'app' in res.stderr, res.stderr

        # JSON output on passing project.
        jres = run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        doc = json.loads(jres.stdout)
        assert doc['format'] == 'cesta.check.v1' and doc['ok'] is True, doc
        by_name = {t['name']: t for t in doc['targets']}
        assert by_name['app']['ok'] is True and by_name['app']['checked_calls'] == 3, doc
        assert by_name['app']['unchecked'] == 1 and by_name['app']['mismatches'] == 0, doc
        assert doc['diagnostics'] == [], doc

        # 2. Project check catches an ownership borrow conflict with structured JSON diagnostic.
        bad_proj = make_project(
            work, 'borrow-fail',
            {
                'src/bad.cesta': (
                    '(cesta native-c/1 compact-c/2\n'
                    '  (unit\n'
                    '    (ownership (check-all))\n'
                    '    (native "int bad(int *x) { const int *r = x; *x = 1; return *r; }\\nint main(void) { int a = 0; return bad(&a); }\\n")))\n'
                ),
            },
            '  (target app (profile hosted) (sources "src/bad.cesta"))\n',
        )
        jres = run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=False, cwd=bad_proj)
        doc = json.loads(jres.stdout)
        assert doc['format'] == 'cesta.check.v1' and doc['ok'] is False, doc
        assert len(doc['diagnostics']) == 1, doc
        assert doc['diagnostics'][0]['kind'] == 'loan-conflict', doc
        assert doc['diagnostics'][0]['permission'] == 'exclusive', doc

        # 3. Project check catches cross-unit link contract mismatch without linking.
        escaped = HEADER.replace('READER_H', 'READER_IMPL_H')
        own = (
            '(record Reader (field bytes (borrow read)))\n'
            '(function reader_peek (returns-borrow 0 bytes nullable))\n'
            '(function reader_position (returns-borrow 0 at))\n'
            '(function reader_step)\n'
            '(unchecked fence (obligation "An empty instruction sequence."))'
        )
        mismatch_proj = make_project(
            work, 'link-fail',
            {
                'include/reader.h': HEADER,
                'include/reader.h.ownership': INTERFACE.replace(' nullable))', '))'),
                'include/reader_impl.h': escaped,
                'src/reader.cesta': unit(DEFINER, own, 'reader_impl.h'),
                'src/client.cesta': unit(CLIENT),
            },
            '  (target app (profile hosted) (sources "src/*.cesta") (include "include"))\n',
        )
        jres = run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=False, cwd=mismatch_proj)
        doc = json.loads(jres.stdout)
        assert doc['ok'] is False, doc
        assert any(d['kind'] == 'link-contract-mismatch' and d['symbol'] == 'reader_peek'
                   for d in doc['diagnostics']), doc

        # 4. Standalone unit check: checked-c/1 and native-c/1 files directly.
        copy_span = ROOT / 'checked/examples/CopySpan.cesta'
        jres = run([cesta, 'check', '--json', str(copy_span)], accepted=True)
        doc = json.loads(jres.stdout)
        assert doc['format'] == 'cesta.check.v1' and doc['ok'] is True, doc
        assert doc['diagnostics'] == [], doc

        jres = run([cesta, 'check', '--cc', 'gcc', '--json',
                    str(proj / 'src/reader.cesta'), str(proj / 'src/client.cesta'),
                    '--', '-std=c11', f'-I{proj / "include"}'], accepted=True)
        doc = json.loads(jres.stdout)
        assert doc['format'] == 'cesta.check.v1' and doc['ok'] is True, doc
        assert doc['targets'][0]['checked_calls'] == 3, doc

        print('project check: project, archive, borrow failure, link mismatch and standalone modes passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
