"""Whole native spans, nested retained views and independent plan admission."""

import argparse
import json
from pathlib import Path
from corpus import WORKSPACE
import tempfile

from checked_spans import BINARY, ELEMENTS, ROOT, run


FIXTURES = ROOT / 'tests/ownership'


def document(code, contracts):
    return '(cesta native-c/1 compact-c/2 (unit (ownership (check-all) ' + contracts + \
        ') (native ' + json.dumps(code) + ')))'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--admit', action='store_true')
    parser.add_argument('--lean-root', type=Path, default=WORKSPACE/'Mettapedia/lean/mettapedia')
    args = parser.parse_args()
    work = Path(tempfile.mkdtemp(prefix='whole-views-', dir=ROOT/'build'))
    plans = []
    executions = 0
    for element, (ctype, _, _) in ELEMENTS.items():
        directory = work/element
        directory.mkdir()
        checked = directory/'access.cesta'
        checked.write_text((FIXTURES / 'whole-access.cesta.in').read_text().rstrip('\n').replace('{element}', element))
        run([BINARY, 'checked', 'header', checked, '-o', directory/'access.h'])
        run([BINARY, 'export-c', checked, '-o', directory/'access.c'])
        read = 'cesta_read_bytes' if element == 'u8' else f'cesta_read_{element}_span'
        write = 'cesta_write_bytes' if element == 'u8' else f'cesta_write_{element}_span'
        (directory/'api.h').write_text((FIXTURES / 'whole-api.h.in').read_text().replace('{read}', read).replace('{write}', write).replace('{ctype}', ctype))
        contracts = (FIXTURES / 'whole-views.ownership.in').read_text().rstrip('\n').replace('{element}', element)
        code = (FIXTURES / 'whole-views.c.in').read_text().replace('{ctype}', ctype)
        source = directory/'views.cesta'
        source.write_text(document(code, contracts))
        (directory/'host.c').write_text((FIXTURES / 'whole-host.c.in').read_text().replace('{ctype}', ctype))
        for cc in ('gcc', 'clang'):
            (directory/cc).mkdir()
            exported, plan = directory/cc/'views.c', directory/f'{cc}.plan'
            run([BINARY, 'export-c', source, '--std=c11', '--cc', cc,
                 '-o', exported, '--plan', plan, '--', '-I'+str(directory)])
            for sanitize in (False, True):
                flags = ['-std=c11', '-O2', '-g0', '-Wall', '-Wextra', '-Werror', '-I'+str(directory)]
                if sanitize:
                    flags += ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-pie', '-no-pie']
                binary = directory/f'{cc}-{sanitize}'
                run([cc, *flags, exported, directory/'access.c', directory/'host.c', '-o', binary])
                run([binary]); executions += 1
                if not sanitize:
                    authored = directory/f'{cc}-authored'
                    run([BINARY, 'cc', '--cc', cc, *flags, source, directory/'access.c',
                         directory/'host.c', '-o', authored])
                    run([authored]); executions += 1
                    assert authored.read_bytes() == binary.read_bytes(), (element, cc, 'export identity')
        plans.append(directory/'gcc.plan')
        if element == 'u32':
            run([BINARY, 'export-c', source, '--std=c11', '--cc', 'clang',
                 '-o', directory/'arm64.c', '--plan', directory/'arm64.plan',
                 '--', '--target=aarch64-none-elf', '-I'+str(directory)])
            run(['clang', '--target=aarch64-none-elf', '-std=c11', '-Wall', '-Wextra', '-Werror',
                 '-I'+str(directory), '-c', directory/'arm64.c', '-o', directory/'arm64.o'])
            assert b'aapcs64' in (directory/'arm64.plan').read_bytes()
            negative_home, negative_contracts, negative_code = directory, contracts, code

    negatives = {name: (code, contract) for name, code, contract in
                 json.loads((FIXTURES / 'whole-refusals.json').read_text())}
    for name, (body, extra) in negatives.items():
        source = negative_home/f'bad-{name}.cesta'
        source.write_text(document(negative_code+'\n'+body, negative_contracts+extra))
        refused = run([BINARY, 'export-c', source, '--std=c11', '--', '-I'+str(negative_home)], accepted=False)
        assert b'ownership' in refused.stderr, (name, refused.stderr.decode())

    if args.admit:
        import copy
        import ownership_admission as admission
        for plan in plans:
            record, = admission.parse(plan.read_bytes())
            admission.admit_record(record, plan.parent/'WholeViews.lean', args.lean_root)
            if plan.parent.name == 'u32':
                for label in ('old-format', 'concrete-root', 'wrong-whole-root'):
                    changed = copy.deepcopy(record)
                    if label == 'old-format':
                        changed[1] = admission.Text(b'cesta-ownership/3')
                    else:
                        fn = next(item for item in changed[2:] if item[0] == 'function' and item[1] == 'identity')
                        event = next(e for e in admission.walk(fn[6][1:]) if e[0] == 'whole-root')
                        if label == 'concrete-root':
                            event[:] = [admission.Sym('root'), event[1], admission.Sym('1'),
                                        event[2], admission.Sym('input'), admission.Sym('0')]
                        else:
                            event[1] = admission.Sym('999')
                    try:
                        admission.module_parts(changed)
                    except AssertionError:
                        pass
                    else:
                        raise AssertionError(('extent-unit mutation accepted', label))
    print(f'whole native views: six scalar elements, {executions} GCC/Clang executions, '
          f'{len(negatives)} source refusals, export identity, AAPCS64 and zero lengths'
          + ('; actual plans and arbitrary-extent prefixes kernel-checked' if args.admit else ''))
    print('Evidence:', work)


if __name__ == '__main__':
    main()
