"""Callable provenance, receiver access and retained context lifetimes."""

import argparse
import json
from pathlib import Path
from corpus import WORKSPACE
import subprocess
import tempfile

from ownership_core import ROOT, BINARY, document

FIXTURE = ROOT / 'tests/ownership/callbacks.json'
FRAGMENTS = {key: '\n'.join(lines) for key, lines in json.loads(FIXTURE.read_text()).items()}

PREFIX = FRAGMENTS['PREFIX']
CONTRACTS = FRAGMENTS['CONTRACTS']

NARROW = PREFIX.split('typedef struct { const Context *ctx; Read next; } Cursor;')[0] + \
    FRAGMENTS['ReadFirst']
NARROW_CONTRACTS = FRAGMENTS['NARROW_CONTRACTS']
OPTIONAL = PREFIX.replace('const int *invoke(const Cursor *c) { return c->next(c->ctx); }\n','')
OPTIONAL_CONTRACTS = FRAGMENTS['OPTIONAL_CONTRACTS']


def run(args, accepted=True):
    result = subprocess.run(list(map(str,args)),capture_output=True,text=True)
    assert (result.returncode == 0) == accepted, (args,result.returncode,result.stderr[-4000:])
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--admit',action='store_true')
    parser.add_argument('--lean-root',type=Path,default=WORKSPACE/'Mettapedia/lean/mettapedia')
    args=parser.parse_args()
    work=Path(tempfile.mkdtemp(prefix='ownership-callbacks-',dir=ROOT/'build'))
    factory=FRAGMENTS['factory']
    factory_contract=' (function capture (returns-record ((ctx) (borrow 0)) ((next) static)))'
    positive={
        'cursor': (PREFIX+FRAGMENTS['cursor'],CONTRACTS),
        'parameter': (PREFIX+FRAGMENTS['parameter'],
          CONTRACTS+' (function apply (calls 0 Read) (returns-borrow 1 value))'),
        'local': (PREFIX+FRAGMENTS['local'],CONTRACTS),
        'retained_context': (PREFIX+factory+FRAGMENTS['retained_context'],CONTRACTS+factory_contract),
        'mutable_receiver': (FRAGMENTS['mutable_receiver'],
          '(callback Step (targets step)) (function apply (calls 0 Step))'),
        'consumed_receiver': (FRAGMENTS['consumed_receiver'],
          '(allocator heap malloc free (obligation "C allocation/release family.")) '
          '(callback Consume (targets consume)) (function consume (owns 0 heap)) '
          '(function apply (calls 0 Consume) (owns 1 heap))'),
        'stored_context': (FRAGMENTS['stored_context'],
          '(callback Save (targets save)) (function save (stores 1 0)) '
          '(function apply (calls 0 Save) (stores 2 1))'),
        # A contract with fewer targets may flow into one that lists them all.
        'narrow_into_wide': (NARROW+FRAGMENTS['narrow_into_wide'],
          NARROW_CONTRACTS+' (function wide (calls 0 Read) (returns-borrow 1 value))'
          ' (function relay (calls 0 ReadFirst) (returns-borrow 1 value))'),
        # A nullable callback field may hold null; a guard admits the call.
        'nullable_field_guarded': (OPTIONAL+FRAGMENTS['nullable_field_guarded'],OPTIONAL_CONTRACTS),
    }
    negative={
        'different_contract':(PREFIX,CONTRACTS.replace('(function second (returns-borrow 0 value))','(function second (returns-static))')),
        'unknown_target':(PREFIX,CONTRACTS.replace('(targets first second)','(targets missing)')),
        'duplicate_target':(PREFIX,CONTRACTS.replace('(targets first second)','(targets first first)')),
        'empty_targets':(PREFIX,CONTRACTS.replace('(targets first second)','(targets)')),
        'unlisted_target':(PREFIX+FRAGMENTS['unlisted_target'],CONTRACTS+' (function third (returns-borrow 0 value))'),
        'null_callback':(PREFIX+FRAGMENTS['null_callback'],CONTRACTS),
        'wrong_prototype':(PREFIX+FRAGMENTS['wrong_prototype'],CONTRACTS.replace('(targets first second)','(targets first other)')),
        'unknown_parameter':(PREFIX+FRAGMENTS['unknown_parameter'],CONTRACTS+' (function apply (returns-borrow 1 value))'),
        'dangling_context':(PREFIX+factory+FRAGMENTS['dangling_context'],CONTRACTS+factory_contract+' (function bad (returns-record ((ctx) static) ((next) static)))'),
        'borrowed_result_write':(PREFIX+FRAGMENTS['borrowed_result_write'],CONTRACTS),
        'context_read_then_mutate':(FRAGMENTS['context_read_then_mutate'],
          '(callback Step (targets step)) (function apply (calls 0 Step))'),
        'owned_global':(FRAGMENTS['owned_global'], '(global value step) (callback Step (targets step)) (function apply (calls 0 Step))'),
        'callee_changes_during_arguments':(FRAGMENTS['callee_changes_during_arguments'],
          '(function replace (stores 0 static))'),
        'wide_into_narrow':(NARROW+FRAGMENTS['wide_into_narrow'],
          NARROW_CONTRACTS+' (function narrow (calls 0 ReadFirst) (returns-borrow 1 value))'
          ' (function relay (calls 0 Read) (returns-borrow 1 value))'),
        'nullable_field_unguarded':(OPTIONAL+FRAGMENTS['nullable_field_unguarded'],OPTIONAL_CONTRACTS),
        'nullable_field_local_unguarded':(OPTIONAL+FRAGMENTS['nullable_field_local_unguarded'],OPTIONAL_CONTRACTS),
        'nullable_field_wrong_guard':(OPTIONAL+FRAGMENTS['nullable_field_wrong_guard'],OPTIONAL_CONTRACTS),
        'cast_function_type':(FRAGMENTS['cast_function_type'],''),
    }
    plans=[]
    for name,(body,contracts) in positive.items():
        source=work/(name+'.cesta');source.write_text(document(body,contracts))
        exported=work/(name+'.c');plan=work/(name+'.plan')
        run([BINARY,'export-c',source,'-o',exported,'--plan',plan])
        plans.append(plan)
        reference=work/(name+'-reference.c');reference.write_text(body)
        for cc in ('gcc','clang'):
            flags=['-std=c11','-O2','-g0','-Wall','-Wextra','-Werror']
            for variant,unit in [('export',exported),('reference',reference)]:
                obj=work/f'{name}-{cc}-{variant}.o'
                run([cc,*flags,'-c',unit,'-o',obj])
                run(['objcopy','-O','binary','--only-section=.text',obj,obj.with_suffix('.text')])
            assert (work/f'{name}-{cc}-export.text').read_bytes()==(work/f'{name}-{cc}-reference.text').read_bytes()
            for san in (False,True):
                binary=work/f'{name}-{cc}-{san}'
                run([cc,*flags,*(['-fsanitize=address,undefined','-fno-pie','-no-pie'] if san else []),exported,'-o',binary])
                run([binary])
    for name,(body,contracts) in negative.items():
        source=work/(name+'.cesta');source.write_text(document(body,contracts))
        for cc in ('gcc','clang'):
            result=run([BINARY,'cc','--cc',cc,'-std=c11','-fsyntax-only',source],accepted=False)
            assert 'ownership' in result.stderr,(name,result.stderr)
    if args.admit:
        from ownership_admission import admit_record
        from oracles.pro_compact_cesta import parse
        for plan in plans:
            record,=parse(plan.read_bytes())
            admit_record(record,plan.with_suffix('.lean'),args.lean_root)
    print(f'callbacks: {len(positive)} executable contracts, {len(negative)} source refusals; GCC/Clang, sanitizers, exact exported instructions'+('; emitted plans admitted' if args.admit else ''),flush=True)


if __name__=='__main__':main()
