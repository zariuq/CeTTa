"""Flagship checked library wraps: POSIX fd/buffer subset and zlib stream API."""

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


FIXTURES = ROOT / 'tests/wraps'
POSIX_CLIENT = (FIXTURES / 'posix/main.c').read_text()
ZLIB_CLIENT = (FIXTURES / 'zlib/main.c').read_text()


def has_zlib(cc='gcc'):
    probe = '#include <zlib.h>\nint main(void) { return zlibVersion() == 0; }\n'
    res = subprocess.run(
        [cc, '-x', 'c', '-', '-lz', '-o', '/dev/null'],
        input=probe, capture_output=True, text=True
    )
    return res.returncode == 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    parser.add_argument('--skip-zlib', action='store_true',
                        help='Force the missing-zlib SKIP path for verification')
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    posix_dir = ROOT / 'packages/posix'
    zlib_dir = ROOT / 'packages/zlib'
    work = Path(tempfile.mkdtemp(prefix='package-wraps-', dir=ROOT / 'build'))
    try:
        # 1. POSIX flagship package: positive build, lock, check, audit and execution.
        pproj = work / 'posix-app'
        pproj.mkdir()
        shutil.copytree(posix_dir, pproj / 'packages/posix')
        (pproj / 'src').mkdir()
        (pproj / 'src/main.c').write_text(POSIX_CLIENT)
        (pproj / 'src/main.c.ownership').write_text('(cesta ownership-unit/1\n  (check-all))\n')
        (pproj / 'cesta.project').write_text((FIXTURES / 'posix/cesta.project').read_text())
        run([cesta, 'lock', '--cc', 'gcc'], accepted=True, cwd=pproj)
        run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=True, cwd=pproj)
        for cc in ('gcc', 'clang'):
            run([cesta, 'build', '--cc', cc], accepted=True, cwd=pproj)
            run([pproj / 'out/app/app'])

        ares = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=True, cwd=pproj)
        adoc = json.loads(ares.stdout)
        assert adoc['ok'] is True, adoc
        assert len(adoc['packages']) == 1 and adoc['packages'][0]['name'] == 'posix', adoc
        foreign_names = {f['name'] for f in adoc['targets'][0]['foreign']}
        assert {'cesta_posix_open_temp', 'cesta_posix_write', 'cesta_posix_read',
                'cesta_posix_rewind', 'cesta_posix_close'} <= foreign_names, foreign_names

        # POSIX negative controls.
        neg_cases = {
            'fd_leak': ((FIXTURES / 'posix/fd_leak.c').read_text(), None),
            'double_close': ((FIXTURES / 'posix/double_close.c').read_text(), 'use-after-move'),
            'use_after_close': ((FIXTURES / 'posix/use_after_close.c').read_text(), 'use-after-move'),
            'inspect_capability': ((FIXTURES / 'posix/inspect_capability.c').read_text(), None),
            'oob_view': ((FIXTURES / 'posix/oob_view.c').read_text(), None),
        }
        for name, (src, expected_kind) in neg_cases.items():
            cfile = work / f'posix_{name}.c'
            cfile.write_text(src)
            (work / f'posix_{name}.c.ownership').write_text('(cesta ownership-unit/1 (check-all))\n')
            res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                       f'-I{posix_dir}', '-fsyntax-only', str(cfile)], accepted=False)
            d = json.loads(res.stderr.strip().splitlines()[0])
            assert d['severity'] == 'error', (name, d)
            if expected_kind:
                assert d['kind'] == expected_kind, (name, d)

        # 2. zlib flagship package: positive build, lock, check, audit and live -lz roundtrip.
        if args.skip_zlib or not has_zlib('gcc'):
            print('SKIP: zlib package wrap tests require zlib development headers (<zlib.h> / -lz)', flush=True)
            print('package wraps: POSIX subset positive + negative controls passed (zlib skipped)', flush=True)
            return
        zproj = work / 'zlib-app'
        zproj.mkdir()
        shutil.copytree(zlib_dir, zproj / 'packages/zlib')
        (zproj / 'src').mkdir()
        (zproj / 'src/main.c').write_text(ZLIB_CLIENT)
        (zproj / 'src/main.c.ownership').write_text('(cesta ownership-unit/1\n  (check-all))\n')
        (zproj / 'cesta.project').write_text((FIXTURES / 'zlib/cesta.project').read_text())
        run([cesta, 'lock', '--cc', 'gcc'], accepted=True, cwd=zproj)
        run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=True, cwd=zproj)
        for cc in ('gcc', 'clang'):
            run([cesta, 'build', '--cc', cc], accepted=True, cwd=zproj)
            run([zproj / 'out/app/app'])

        zares = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=True, cwd=zproj)
        zadoc = json.loads(zares.stdout)
        assert zadoc['ok'] is True, zadoc
        assert len(zadoc['packages']) == 1 and zadoc['packages'][0]['name'] == 'zlib', zadoc
        zforeign = {f['name'] for f in zadoc['targets'][0]['foreign']}
        assert {'cesta_deflater_new', 'cesta_deflater_finish', 'cesta_deflater_free',
                'cesta_inflater_new', 'cesta_inflater_finish', 'cesta_inflater_free'} <= zforeign, zforeign

        # zlib negative controls.
        zneg = {
            'alias_src_dst': ((FIXTURES / 'zlib/alias_src_dst.c').read_text(), 'loan-conflict'),
            'stream_leak': ((FIXTURES / 'zlib/stream_leak.c').read_text(), None),
            'double_free': ((FIXTURES / 'zlib/double_free.c').read_text(), 'use-after-move'),
        }
        for name, (src, expected_kind) in zneg.items():
            cfile = work / f'zlib_{name}.c'
            cfile.write_text(src)
            (work / f'zlib_{name}.c.ownership').write_text('(cesta ownership-unit/1 (check-all))\n')
            res = run([cesta, 'cc', '--json-diagnostics', '--cc', 'gcc', '-std=c11',
                       f'-I{zlib_dir}', '-fsyntax-only', str(cfile)], accepted=False)
            d = json.loads(res.stderr.strip().splitlines()[0])
            assert d['severity'] == 'error', (name, d)
            if expected_kind:
                assert d['kind'] == expected_kind, (name, d)

        print('package wraps: POSIX subset and zlib stream API positive + negative controls passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
