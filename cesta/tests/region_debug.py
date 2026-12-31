"""Real ASan shadow changes, prefix preservation, refusal and disabled identity."""

import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent.parent
WORK = ROOT / 'build/region-debug'

SOURCE = (ROOT / "tests/fixtures/region.c").read_text()


def run(command):
    result = subprocess.run(list(map(str,command)),cwd=ROOT,capture_output=True)
    assert result.returncode == 0,(command,result.returncode,result.stderr.decode(errors='replace'))
    return result


def main():
    WORK.mkdir(parents=True,exist_ok=True)
    source=WORK/'control.c';source.write_text(SOURCE)
    reader=WORK/'reader.c'
    reader.write_text('#include <stddef.h>\nint read_released_byte(volatile unsigned char *p,size_t at){return p[at];}\n')
    identities=failures=0
    for compiler in ('gcc','clang'):
        for opt in ('-O0','-O2'):
            flags=[compiler,opt,'-g0','-std=c11','-Wall','-Wextra','-Werror','-Iadapters/asan']
            left=WORK/(compiler+opt+'.o');right=WORK/(compiler+opt+'-erased.o')
            run([*flags,'-DERASE_HOOKS=0','-c',source,'-o',left])
            run([*flags,'-DERASE_HOOKS=1','-c',source,'-o',right])
            assert left.read_bytes()==right.read_bytes(),(compiler,opt)
            identities+=1
        binary=WORK/(compiler+'-asan')
        flags=[compiler,'-O1','-g','-std=c11','-Wall','-Wextra','-Werror','-Iadapters/asan',
               '-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
        run([*flags,source,reader,'-o',binary]);run([binary])
        for fault in ('suffix','released'):
            result=subprocess.run([str(binary),fault],capture_output=True)
            assert result.returncode != 0 and b'use-after-poison' in result.stderr,(compiler,fault,result.stderr)
            failures+=1
    (WORK/'summary.json').write_text(json.dumps({'off_object_identities':identities,
        'asan_compilers':['gcc','clang'],'use_after_poison_controls':failures,
        'prefix_refusal_reuse_zero_length':True},indent=2)+'\n')
    print(f'region debug: {identities} disabled object identities, GCC/Clang shadow checks, '
          f'{failures} use-after-poison controls; prefix/refusal/reuse/zero lengths pass',flush=True)


if __name__=='__main__':main()
