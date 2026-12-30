"""Two-phase typed span firing, including legal destination/input overlap."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from checked_spans import BINARY, ROOT, run

HOST = (ROOT / "tests/checked/flat_spans.c").read_text()


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--assembly', type=Path)
    args = p.parse_args()
    work = Path(tempfile.mkdtemp(prefix='flat-spans-', dir=ROOT/'build'))
    source = ROOT/'checked/examples/FlatFire.cesta'
    header, exported, host = work/'flat.h', work/'flat.c', work/'host.c'
    run([BINARY,'checked','header',source,'-o',header])
    run([BINARY,'export-c',source,'-o',exported,'--plan',work/'flat.plan'])
    host.write_text(HOST)
    for cc in ('gcc','clang'):
        for sanitize in (False,True):
            binary = work/f'{cc}-{sanitize}'
            flags = ['-std=c11','-Wall','-Wextra','-Werror','-O2','-I',work]
            if sanitize: flags += ['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-pie','-no-pie']
            inputs = [host,exported]
            if args.assembly: flags += ['-DWITH_ASSEMBLY']; inputs += [args.assembly.resolve()]
            run([cc,*flags,*inputs,'-o',binary]); run([binary])
            assert run([binary,'bounds'],accepted=False).returncode == 73
    print('flat spans: 4096 overlap/refusal scenarios per build; modular offsets; 4 GCC/Clang/sanitizer builds'
          + ('; reference assembly agrees' if args.assembly else ''))


if __name__ == '__main__': main()
