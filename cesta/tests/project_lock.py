"""Declarative packages and cesta.lock pinning source, interface, ABI layout and proof receipts."""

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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cesta', type=Path, default=BINARY)
    args = parser.parse_args()
    cesta = args.cesta.resolve()
    work = Path(tempfile.mkdtemp(prefix='project-lock-', dir=ROOT / 'build'))
    try:
        proj = work / 'pkg-demo'
        # Upstream simulated system include dir (outside package's own headers) so we can
        # test pure ABI layout drift even when the package's own header bytes don't change!
        upstream = work / 'upstream-inc'
        upstream.mkdir(parents=True)
        (upstream / 'ext_types.h').write_text(
            '#ifndef EXT_TYPES_H\n'
            '#define EXT_TYPES_H\n'
            '#include <stdint.h>\n'
            'typedef enum { EXT_OK = 0, EXT_BUSY = 1, EXT_FAIL = 2 } ExtCode;\n'
            'typedef struct ExtPacket { uint32_t tag; uint64_t payload; ExtCode code; } ExtPacket;\n'
            'uint64_t ext_read(const ExtPacket *p);\n'
            '#endif\n'
        )
        files = {
            'packages/ext/include/ext_wrap.h': '#include "ext_types.h"\n',
            'packages/ext/include/ext_wrap.h.ownership': (
                '(cesta ownership-interface/1\n'
                '  (foreign ext_read (obligation "Reads ExtPacket fields; retains no pointer.")))\n'
            ),
            'packages/ext/proof.receipt.json': '{"gate":"demo","status":"proved"}\n',
            'src/ext_impl.c': (
                '#include "ext_wrap.h"\n'
                'uint64_t ext_read(const ExtPacket *p) { return (uint64_t)p->tag + p->payload; }\n'
            ),
            'src/app.c': (
                '#include "ext_wrap.h"\n'
                'uint64_t run_app(const ExtPacket *p) { return ext_read(p); }\n'
                'int main(void) { ExtPacket pkt = {2, 40, EXT_OK}; return run_app(&pkt) != 42; }\n'
            ),
            'src/app.c.ownership': '(cesta ownership-unit/1\n  (check-all))\n',
        }
        for rel, text in files.items():
            (proj / rel).parent.mkdir(parents=True, exist_ok=True)
            (proj / rel).write_text(text)
        (proj / 'cesta.project').write_text(
            '(cesta project/1 (out "out")\n'
            '  (profile hosted (flags "-std=c11" "-O2" "-Wall" "-Werror"))\n'
            '  (package ext\n'
            f'    (include "packages/ext/include" "{upstream}")\n'
            '    (headers "packages/ext/include/ext_wrap.h")\n'
            '    (receipt "packages/ext/proof.receipt.json"))\n'
            '  (target app (profile hosted) (use ext) (sources "src/app.c" "src/ext_impl.c")))\n'
        )

        # 1. Without cesta.lock, check/build/lock --check fail closed.
        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=False, cwd=proj)
        run([cesta, 'check', '--cc', 'gcc'], accepted=False, cwd=proj)

        # 2. Generate cesta.lock and verify lock, check, build, and audit succeed.
        lres = run([cesta, 'lock', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        ldoc = json.loads(lres.stdout)
        assert ldoc['format'] == 'cesta.lock.v1' and ldoc['ok'] is True, ldoc
        assert len(ldoc['packages']) == 1 and ldoc['packages'][0]['name'] == 'ext', ldoc
        pkg = ldoc['packages'][0]
        assert len(pkg['source_sha256']) == 64 and len(pkg['interface_sha256']) == 64, pkg
        assert len(pkg['abi_sha256']) == 64 and len(pkg['receipt_sha256']) == 64, pkg
        lock_text = (proj / 'cesta.lock').read_text()
        assert '(cesta lock/1' in lock_text and '(package ext' in lock_text, lock_text

        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=True, cwd=proj)
        run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        run([cesta, 'build', '--cc', 'gcc'], accepted=True, cwd=proj)
        run([proj / 'out/app/app'])

        ares = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        adoc = json.loads(ares.stdout)
        assert adoc['ok'] is True, adoc
        assert len(adoc['packages']) == 1 and adoc['packages'][0]['name'] == 'ext', adoc
        assert adoc['packages'][0]['receipt_sha256'] == pkg['receipt_sha256'], adoc

        # 3. Upstream ABI layout drift (struct padding/field-order change in transitive header,
        #    even though ext_wrap.h didn't change and C code still compiles!) fails check & build!
        orig_ext = (upstream / 'ext_types.h').read_text()
        (upstream / 'ext_types.h').write_text(
            '#ifndef EXT_TYPES_H\n'
            '#define EXT_TYPES_H\n'
            '#include <stdint.h>\n'
            'typedef enum { EXT_OK = 0, EXT_BUSY = 1, EXT_FAIL = 2 } ExtCode;\n'
            'typedef struct ExtPacket { uint32_t tag; uint32_t pad; uint64_t payload; ExtCode code; } ExtPacket;\n'
            'uint64_t ext_read(const ExtPacket *p);\n'
            '#endif\n'
        )
        dres = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'], accepted=False, cwd=proj)
        ddoc = json.loads(dres.stdout)
        assert ddoc['ok'] is False, ddoc
        assert any(d['kind'] == 'lock-abi-drift' and d['symbol'] == 'ext' for d in ddoc['diagnostics']), ddoc

        cres = run([cesta, 'check', '--cc', 'gcc', '--json'], accepted=False, cwd=proj)
        cdoc = json.loads(cres.stdout)
        assert cdoc['ok'] is False, cdoc
        assert any(d['kind'] == 'lock-abi-drift' for d in cdoc['diagnostics']), cdoc
        run([cesta, 'build', '--cc', 'gcc'], accepted=False, cwd=proj)

        # Restore upstream header.
        (upstream / 'ext_types.h').write_text(orig_ext)
        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=True, cwd=proj)

        # 4. Ownership interface drift fails with lock-interface-drift.
        orig_iface = (proj / 'packages/ext/include/ext_wrap.h.ownership').read_text()
        (proj / 'packages/ext/include/ext_wrap.h.ownership').write_text(
            '(cesta ownership-interface/1\n'
            '  (foreign ext_read (nullable 0) (obligation "Modified contract.")))\n'
        )
        ires = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'], accepted=False, cwd=proj)
        idoc = json.loads(ires.stdout)
        assert any(d['kind'] == 'lock-interface-drift' for d in idoc['diagnostics']), idoc
        (proj / 'packages/ext/include/ext_wrap.h.ownership').write_text(orig_iface)

        # 5. Proof receipt tamper fails with lock-receipt-drift.
        orig_rec = (proj / 'packages/ext/proof.receipt.json').read_text()
        (proj / 'packages/ext/proof.receipt.json').write_text('{"gate":"demo","status":"tampered"}\n')
        rres = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'], accepted=False, cwd=proj)
        rdoc = json.loads(rres.stdout)
        assert any(d['kind'] == 'lock-receipt-drift' for d in rdoc['diagnostics']), rdoc
        (proj / 'packages/ext/proof.receipt.json').write_text(orig_rec)

        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=True, cwd=proj)

        # 6. Enum discriminant reorder (same sizeof, broken wire ABI!) fails with lock-abi-drift.
        (upstream / 'ext_types.h').write_text(
            '#ifndef EXT_TYPES_H\n'
            '#define EXT_TYPES_H\n'
            '#include <stdint.h>\n'
            'typedef enum { EXT_OK = 0, EXT_EXTRA = 1, EXT_BUSY = 2, EXT_FAIL = 3 } ExtCode;\n'
            'typedef struct ExtPacket { uint32_t tag; uint64_t payload; ExtCode code; } ExtPacket;\n'
            'uint64_t ext_read(const ExtPacket *p);\n'
            '#endif\n'
        )
        eres = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'], accepted=False, cwd=proj)
        edoc = json.loads(eres.stdout)
        assert any(d['kind'] == 'lock-abi-drift' and d['symbol'] == 'ext' for d in edoc['diagnostics']), edoc
        (upstream / 'ext_types.h').write_text(orig_ext)

        # 7. (pin abi): comment edits pass while real enum/layout drift fails closed.
        abi_proj = work / 'abi-only'
        abi_proj.mkdir()
        (abi_proj / 'api.h').write_text(
            '#ifndef API_H\n#define API_H\n#include <stdint.h>\n'
            'typedef enum { OP_A, OP_B } Op;\n'
            'typedef struct { Op op; uint64_t arg; } Msg;\n'
            'int dispatch(const Msg *m);\n#endif\n'
        )
        (abi_proj / 'cesta.project').write_text(
            '(cesta project/1 (out "out")\n'
            '  (package guest (include ".") (headers "api.h") (pin abi)))\n'
        )
        run([cesta, 'lock', '--cc', 'gcc'], accepted=True, cwd=abi_proj)
        # Comment-only change passes under both GCC and Clang!
        (abi_proj / 'api.h').write_text(
            '/* Updated documentation comment only */\n'
            '#ifndef API_H\n#define API_H\n#include <stdint.h>\n'
            'typedef enum { OP_A, OP_B } Op;\n'
            'typedef struct { Op op; uint64_t arg; } Msg;\n'
            'int dispatch(const Msg *m);\n#endif\n'
        )
        for cc in ('gcc', 'clang'):
            run([cesta, 'lock', '--check', '--cc', cc], accepted=True, cwd=abi_proj)
        # Enum reorder fails closed with lock-abi-drift!
        (abi_proj / 'api.h').write_text(
            '#ifndef API_H\n#define API_H\n#include <stdint.h>\n'
            'typedef enum { OP_B, OP_A } Op;\n'
            'typedef struct { Op op; uint64_t arg; } Msg;\n'
            'int dispatch(const Msg *m);\n#endif\n'
        )
        ares2 = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'], accepted=False, cwd=abi_proj)
        adoc2 = json.loads(ares2.stdout)
        assert any(d['kind'] == 'lock-abi-drift' and d['symbol'] == 'guest' for d in adoc2['diagnostics']), adoc2

        api = abi_proj / 'api.h'
        project = abi_proj / 'cesta.project'
        header = '#define GUEST_VERSION 1u\nenum { OP_A, OP_B };\nextern int guest_limit;\n'
        manifest = (
            '(cesta project/1 (out "out")\n'
            '  (package guest (headers "api.h") (abi-constants "GUEST_VERSION") (pin abi)))\n'
        )
        project.write_text(manifest)
        api.write_text(header)
        run([cesta, 'lock', '--cc', 'gcc'], accepted=True, cwd=abi_proj)
        api.write_text(header.replace('1u', '(4u - 3u)', 1))
        for cc in ('gcc', 'clang'):
            run([cesta, 'lock', '--check', '--cc', cc], accepted=True, cwd=abi_proj)
        for changed in (
            header.replace('1u', '2u', 1),
            header.replace('extern int', 'extern long'),
        ):
            api.write_text(changed)
            drift = run([cesta, 'lock', '--check', '--cc', 'gcc', '--json'],
                        accepted=False, cwd=abi_proj)
            assert any(d['kind'] == 'lock-abi-drift'
                       for d in json.loads(drift.stdout)['diagnostics']), drift
        api.write_text(header.replace('#define GUEST_VERSION 1u\n', ''))
        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=False, cwd=abi_proj)
        api.write_text('#if 0\n#pragma pack(push, 1)\n#endif\n' + header)
        run([cesta, 'lock', '--check', '--cc', 'gcc'], accepted=True, cwd=abi_proj)
        for pragma in ('#pragma pack(push, 1)', '_Pragma("pack(push, 1)")'):
            api.write_text(pragma + '\n' + header + '\n#pragma pack(pop)\n')
            for cc in ('gcc', 'clang'):
                refused = run([cesta, 'lock', '--check', '--cc', cc],
                              accepted=False, cwd=abi_proj)
                assert 'ABI lock does not model #pragma pack' in refused.stderr, refused
        api.write_text(header)
        for flag in ('-fshort-enums', '-fpack-struct=1'):
            project.write_text(manifest.replace('(pin abi)', f'(flags "{flag}") (pin abi)'))
            refused = run([cesta, 'lock', '--check', '--cc', 'gcc'],
                          accepted=False, cwd=abi_proj)
            assert f'ABI lock does not model {flag}' in refused.stderr, refused
        project.write_text(manifest.replace('(pin abi)', '(pin source)'))
        run([cesta, 'lock', '--cc', 'gcc'], accepted=False, cwd=abi_proj)

        print('project lock: package pin, ABI/enum drift, (pin abi), interface drift, receipt drift and audit passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
