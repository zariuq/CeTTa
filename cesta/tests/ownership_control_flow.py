"""Ordinary C post-test loops and forward cleanup jumps, with live resources."""

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
from corpus import WORKSPACE
import subprocess
import tempfile

from ownership_core import ROOT, BINARY, document
from oracles.pro_compact_cesta import parse

FIXTURES = ROOT / 'tests/ownership'
HEAP_ROW, *CASES = parse((FIXTURES / 'control-flow.metta').read_bytes())
assert HEAP_ROW[0] == 'FlowHeap'
HEAP, ALLOCATOR = (part.data.decode() for part in HEAP_ROW[1:])
POSITIVE, NEGATIVE = {}, {}
for tag, name, uses_heap, code, contract, check in CASES:
    table = {'FlowAccept': POSITIVE, 'FlowRefuse': NEGATIVE}[tag]
    assert uses_heap in ('true', 'false') and name.data.decode() not in table
    body, clauses = code.data.decode(), contract.data.decode()
    if uses_heap == 'true':
        body, clauses = HEAP + body, ALLOCATOR + clauses
    table[name.data.decode()] = (body, clauses, check.data.decode())
assert (len(POSITIVE), len(NEGATIVE)) == (30, 15)


def run(command, accepted=True, cwd=ROOT):
    result=subprocess.run(list(map(str,command)),cwd=cwd,capture_output=True,text=True)
    assert (result.returncode==0)==accepted,(command,result.returncode,result.stdout[-1000:],result.stderr[-4000:])
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--admit',action='store_true')
    parser.add_argument('--case',action='append',default=[])
    parser.add_argument('--lean-root',type=Path,default=WORKSPACE/'Mettapedia/lean/mettapedia')
    args=parser.parse_args()
    if set(args.case)-(POSITIVE.keys() | NEGATIVE.keys()):parser.error('unknown control-flow case')
    positive={k:v for k,v in POSITIVE.items() if not args.case or k in args.case}
    negative={k:v for k,v in NEGATIVE.items() if not args.case or k in args.case}
    work=Path(tempfile.mkdtemp(prefix='ownership-control-',dir=ROOT/'build'))
    # A deterministic failure-injection allocator, kept outside the checked bodies.
    provider=work/'provider.c'
    provider.write_text((FIXTURES / 'flow-provider.c').read_text())
    plans=[]; matrix=[]
    for name,(body,contract,expected) in positive.items():
        source=work/(name+'.cesta');source.write_text(document(body,contract))
        plan=work/(name+'.plan');exported=work/(name+'.c')
        run([BINARY,'export-c',source,'-o',exported,'--plan',plan])
        record,=parse(plan.read_bytes());plans.append((name,record))
        if name in ('do_borrowed_result','goto_partial_acquisition'):
            arm_c=work/(name+'-aapcs64.c');arm_plan=arm_c.with_suffix('.plan')
            run([BINARY,'export-c','--cc','clang',source,'-o',arm_c,'--plan',arm_plan,
                 '--','--target=aarch64-none-elf','-ffreestanding'])
            run(['clang','--target=aarch64-none-elf','-ffreestanding','-std=c11','-Werror','-fsyntax-only',arm_c])
            assert b'aapcs64' in arm_plan.read_bytes()
            arm_record,=parse(arm_plan.read_bytes());plans.append((name+'_aapcs64',arm_record))
        harness=work/(name+'-host.c')
        failure='assert(f(7)==(fail==1?0:7));' if body.startswith(HEAP) else '(void)f(7);'
        harness.write_text((FIXTURES / 'flow-host.c.in').read_text()
                           .replace('@ASSERT@',expected).replace('@FAIL@',failure))
        for cc in ('gcc','clang'):
            for mode in ('O0','O2','sanitize'):
                flags=['-std=gnu11','-g0','-Wall','-Wextra','-Werror','-Wno-unused-label']
                flags+=['-O1','-fsanitize=address,undefined','-fno-pie','-no-pie'] if mode=='sanitize' else ['-'+mode]
                binary=work/f'{name}-{cc}-{mode}'
                run([cc,*flags,exported,harness,provider,'-o',binary]);run([binary])
                if mode!='sanitize':
                    authored=work/f'{name}-{cc}-{mode}-authored.o';plain=work/f'{name}-{cc}-{mode}-plain.o'
                    run([BINARY,'cc','--cc',cc,*flags,'-c',source,'-o',authored])
                    run([cc,*flags,'-c',exported,'-o',plain])
                    for obj in (authored,plain):run(['objcopy','-O','binary','--only-section=.text',obj,obj.with_suffix('.text')])
                    assert authored.with_suffix('.text').read_bytes()==plain.with_suffix('.text').read_bytes(),(name,cc,mode)
            matrix.append((name,cc))
    for name,(body,contract,message) in negative.items():
        path=work/(name+'.cesta');path.write_text(document(body,contract))
        plain=work/(name+'-plain.c');plain.write_text(body)
        for cc in ('gcc','clang'):
            run([BINARY,'cc','--cc',cc,'-std=gnu11','-fsyntax-only',plain])
            result=run([BINARY,'cc','--cc',cc,'-std=gnu11','-fsyntax-only',path],accepted=False)
            assert 'ownership' in result.stderr and message in result.stderr,(name,result.stderr)
    admission=[]
    if args.admit:
        from ownership_admission import admit_record, module_parts, Text
        for index,(name,record) in enumerate(plans):
            if record[1].data == b'cesta-ownership/6':
                old=copy.deepcopy(record);old[1]=Text(b'cesta-ownership/3')
                try:module_parts(old)
                except AssertionError as error:
                    assert 'post-test control requires version six' in str(error),error
                else:raise AssertionError('post-test plan accepted under an older schema')
            # The shared helper launches Lean from another project directory.
            # A relative output path must resolve at this call site.
            path=work/(name+'.lean')
            if index==0:path=Path(os.path.relpath(path))
            admission.append(admit_record(record,path,args.lean_root))
    (work/'summary.json').write_text(json.dumps(dict(positive=len(positive),negative=len(negative),
        cases=list(positive)+list(negative),
        compiler_routes=len(matrix)*3,admission=admission,
        compiler_sha256=hashlib.sha256(BINARY.read_bytes()).hexdigest()),indent=2)+'\n')
    print(f'ownership control: {len(positive)} executable cases, {len(negative)} source refusals; GCC/Clang O0/O2, sanitizers and exported instruction identity'+('; emitted plans admitted' if args.admit else ''),flush=True)
    print('Evidence:',work,flush=True)


if __name__=='__main__':main()
