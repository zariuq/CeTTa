"""cesta audit: trust and obligation ledger for checked, unchecked, foreign and unannotated code."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from ownership_core import ROOT, BINARY
from ownership_interfaces import HEADER, INTERFACE, DEFINER, EXTRA, CLIENT, unit
from ownership_link import RESET, LOG_HEADER, LOG_INTERFACE, LOG_C, CALLER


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
    work = Path(tempfile.mkdtemp(prefix='project-audit-', dir=ROOT / 'build'))
    try:
        # Mixed project: checked functions (external + static internal), unchecked bodies,
        # foreign C call, and an unannotated plain C translation unit.
        interface = INTERFACE.replace(
            '  (function reader_left))',
            '  (function reader_left)\n'
            '  (unchecked reader_reset (obligation "Sets the position to zero; touches nothing else.")))'
        )
        definer_with_static = (
            'static uint32_t helper_inc(uint32_t v) { return v + 1; }\n'
            + DEFINER.replace('r->at += 1;', 'r->at = helper_inc(r->at);')
            + EXTRA + RESET
        )
        proj = work / 'mixed'
        files = {
            'include/reader.h': HEADER,
            'include/reader.h.ownership': interface,
            'include/log.h': LOG_HEADER,
            'include/log.h.ownership': LOG_INTERFACE,
            'src/reader.cesta': unit(definer_with_static),
            'src/client.cesta': unit('#include "log.h"\n' + CALLER),
            'src/log.c': LOG_C,
        }
        for rel, text in files.items():
            (proj / rel).parent.mkdir(parents=True, exist_ok=True)
            (proj / rel).write_text(text)
        (proj / 'cesta.project').write_text(
            '(cesta project/1 (out "out")\n'
            '  (profile hosted (flags "-std=c11" "-O2" "-Wall" "-Werror"))\n'
            '  (target app (profile hosted) (sources "src/*.cesta" "src/*.c") (include "include")))\n'
        )

        # 1. Human-readable project audit.
        hres = run([cesta, 'audit', '--cc', 'gcc'], accepted=True, cwd=proj)
        out = hres.stdout
        assert 'audit: app' in out, out
        assert 'helper_inc' in out and 'internal' in out, out
        assert 'reader_peek' in out and 'external' in out, out
        assert 'reader_reset' in out and 'Sets the position to zero' in out, out
        assert 'log_value' in out and 'Writes the value to standard error.' in out, out
        assert 'src/log.c' in out, out

        # 2. Machine-readable JSON project audit.
        jres = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=True, cwd=proj)
        doc = json.loads(jres.stdout)
        assert doc['format'] == 'cesta.audit.v1' and doc['ok'] is True, doc
        assert len(doc['targets']) == 1, doc
        t = doc['targets'][0]
        assert t['name'] == 'app' and t['abi'] == 'x86_64-sysv-lp64', t
        s = t['summary']
        assert s['units'] == 2 and s['unannotated_sources'] == 1, s
        assert s['checked_calls'] == 3 and s['unchecked'] == 2 and s['foreign'] == 1, s
        assert s['mismatches'] == 0 and s['differing'] == 0, s
        checked_names = {(c['name'], c['linkage']) for c in t['checked']}
        assert ('helper_inc', 'internal') in checked_names, checked_names
        assert ('reader_peek', 'external') in checked_names, checked_names
        assert ('drain', 'external') in checked_names, checked_names
        unchecked_by = {u['name']: u for u in t['unchecked']}
        assert 'fence' in unchecked_by and 'reader_reset' in unchecked_by, unchecked_by
        assert 'Sets the position to zero' in unchecked_by['reader_reset']['obligation'], unchecked_by
        foreign_by = {f['name']: f for f in t['foreign']}
        assert 'log_value' in foreign_by, foreign_by
        assert foreign_by['log_value']['sites'][0]['obligation'] == 'Writes the value to standard error.', foreign_by
        assert t['unannotated'] == ['src/log.c'], t

        # 3. Direct RECORD... mode using emitted .contracts files.
        records = sorted((proj / 'out/.check/app/src/src').glob('*.contracts'))
        assert len(records) == 2, list((proj / 'out/.check').rglob('*'))
        rres = run([cesta, 'audit', '--program', 'standalone-app', '--json', *records], accepted=True)
        rdoc = json.loads(rres.stdout)
        assert rdoc['format'] == 'cesta.audit.v1' and rdoc['ok'] is True, rdoc
        assert rdoc['program'] == 'standalone-app', rdoc
        assert rdoc['summary']['units'] == 2 and rdoc['summary']['foreign'] == 1, rdoc
        assert any(c['name'] == 'helper_inc' and c['linkage'] == 'internal' for c in rdoc['checked']), rdoc

        # 4. Contract mismatch fails audit with exit 1 and reports diagnostic.
        bad = work / 'mismatch'
        escaped = HEADER.replace('READER_H', 'READER_IMPL_H')
        own = (
            '(record Reader (field bytes (borrow read)))\n'
            '(function reader_peek (returns-borrow 0 bytes nullable))\n'
            '(function reader_position (returns-borrow 0 at))\n'
            '(function reader_step)\n'
            '(unchecked fence (obligation "An empty instruction sequence."))'
        )
        mfiles = {
            'include/reader.h': HEADER,
            'include/reader.h.ownership': INTERFACE.replace(' nullable))', '))'),
            'include/reader_impl.h': escaped,
            'src/reader.cesta': unit(DEFINER, own, 'reader_impl.h'),
            'src/client.cesta': unit(CLIENT),
        }
        for rel, text in mfiles.items():
            (bad / rel).parent.mkdir(parents=True, exist_ok=True)
            (bad / rel).write_text(text)
        (bad / 'cesta.project').write_text(
            '(cesta project/1 (out "out")\n'
            '  (profile hosted (flags "-std=c11" "-Wall" "-Werror"))\n'
            '  (target app (profile hosted) (sources "src/*.cesta") (include "include")))\n'
        )
        bres = run([cesta, 'audit', '--cc', 'gcc', '--json'], accepted=False, cwd=bad)
        bdoc = json.loads(bres.stdout)
        assert bdoc['ok'] is False, bdoc
        assert any(d['kind'] == 'link-contract-mismatch' and d['symbol'] == 'reader_peek'
                   for d in bdoc['diagnostics']), bdoc

        print('project audit: human, JSON, record mode, internal checked and mismatch controls passed', flush=True)
    finally:
        shutil.rmtree(work)


if __name__ == '__main__':
    main()
