"""By-value returned records: original lifetimes and independent plan checks."""

import argparse
import json
from pathlib import Path
from corpus import WORKSPACE
import tempfile

from checked_spans import BINARY, ROOT, run

FIXTURE = ROOT / 'tests/ownership/record-values.json'
FRAGMENTS = {key: '\n'.join(lines) for key, lines in json.loads(FIXTURE.read_text()).items()}
PREFIX = FRAGMENTS['ValueTypes']
RECORDS = FRAGMENTS['ValueRecords']
RESULT = FRAGMENTS['BorrowResult']
MAKE = FRAGMENTS['Produce']
MAIN = FRAGMENTS['UseValue']


def document(code, contracts=None):
    if contracts is None: contracts=RECORDS+' (function produce '+RESULT+') (function forward '+RESULT+')'
    return '(cesta native-c/1 compact-c/2 (unit (ownership (check-all) '+contracts+') (native '+json.dumps(code)+')))'


def main():
    p=argparse.ArgumentParser();p.add_argument('--admit',action='store_true')
    p.add_argument('--lean-root',type=Path,default=WORKSPACE/'Mettapedia/lean/mettapedia')
    args=p.parse_args()
    work=Path(tempfile.mkdtemp(prefix='record-values-',dir=ROOT/'build'))
    positives={
        'values': document(PREFIX+MAKE+MAIN),
        'compound':document(PREFIX+MAKE.replace('Event result={{input->item},profile};return result;',
                                'return (Event){{input->item},profile};')+MAIN),
        'nullable_choice':document(PREFIX+MAKE.replace('Event result={{input->item},profile};',
                                'Event result={{profile?input->item:0},input->item?profile:0};')+MAIN),
        'nested_zero':document(PREFIX+MAKE+MAIN.replace('Event e=forward(&input,&b);',
                                'Event e={0};e=forward(&input,&b);')),
        'source_holder_ends':document(PREFIX+MAKE+FRAGMENTS['SourceHolderEnds']),
    }
    owning_prefix=FRAGMENTS['BoxTypes']
    owning_contracts=FRAGMENTS['BoxContracts']
    owning_make=FRAGMENTS['BoxMake']
    owning_main=FRAGMENTS['UseBox']
    positives['owned']=document(owning_prefix+owning_make+owning_main,owning_contracts)
    # a borrow ends at its last use: once it is dead, the record and its owner can be returned
    positives['owned_return_after_last_borrow']=document(owning_prefix+owning_make.replace(
        'Box result={p};return result;', 'Box result={p};const int *borrow=result.item;(void)borrow;return result;')+owning_main,owning_contracts)
    positives['owned_failure']=document(owning_prefix+owning_make+
        owning_main.replace('value==41','value==0'),owning_contracts)
    array_prefix=FRAGMENTS['Assemble']
    array_contracts=FRAGMENTS['AssembleContracts']
    positives['array']=document(array_prefix,array_contracts)
    pair_code=owning_prefix+owning_make+FRAGMENTS['Pack']
    pair_contracts=owning_contracts+FRAGMENTS['PackContracts']
    positives['owned_pair']=document(pair_code,pair_contracts)
    provider=work/'allocator.c'
    provider.write_text(FRAGMENTS['Allocator'])
    failing_provider=work/'allocator_failure.c'
    failing_provider.write_text(FRAGMENTS['FailedAllocator'])
    for name,text in positives.items():
        source=work/f'{name}.cesta';source.write_text(text)
        for cc in ('gcc','clang'):
            output=work/cc;output.mkdir(exist_ok=True)
            exported,plan=output/f'{name}.c',output/f'{name}.plan'
            run([BINARY,'export-c',source,'--std=c11','--cc',cc,'-o',exported,'--plan',plan])
            for san in (False,True):
                binary=output/f'{name}-{san}'
                flags=['-std=c11','-O1','-g0','-Wall','-Wextra','-Werror']
                if san:flags+=['-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-pie','-no-pie']
                extras=([failing_provider] if name=='owned_failure' else [provider]) if name.startswith('owned') else []
                run([cc,*flags,exported,*extras,'-o',binary]);run([binary])
                if not san:
                    authored=output/f'{name}-authored'
                    run([BINARY,'cc','--cc',cc,*flags,source,*extras,'-o',authored]);run([authored])
                    assert authored.read_bytes()==binary.read_bytes(),(cc,name,'export identity')
        if args.admit:
            import ownership_admission
            record,=ownership_admission.parse((work/'gcc'/f'{name}.plan').read_bytes())
            ownership_admission.admit_record(record,work/(name.title().replace('_','')+'.lean'),args.lean_root)
    negatives={
        'stack_escape':document(PREFIX+MAKE.replace('Event result={{input->item},profile};',
                            'int local=7;Event result={{&local},profile};')),
        'wrong_input':document(PREFIX+MAKE.replace('Event result={{input->item},profile};','Event result={{profile},profile};')),
        'missing_field':document(PREFIX+MAKE.replace('Event result={{input->item},profile};','Event result;result.profile=profile;')),
        'missing_contract':document(PREFIX+MAKE,RECORDS),
        'incomplete_contract':document(PREFIX+MAKE,RECORDS+' (function produce (returns-record ((profile) (borrow 1))))'),
        'caller_escape':document(PREFIX+MAKE+FRAGMENTS['CallerEscape']),
    }
    negatives['double_owned_move']=document(owning_prefix+owning_make+
        owning_main.replace('Box second=relay(first);','Box second=relay(first);Box third=relay(first);record_release(third.item);'),owning_contracts)
    negatives['owned_leak']=document(owning_prefix+owning_make+
        owning_main.replace('record_release(second.item);',''),owning_contracts)
    # moving the owner while a borrow of its allocation is still used afterwards
    negatives['move_borrowed_owner']=document(owning_prefix+owning_make.replace(
        'Box relay(Box value){return value;}',
        'Box relay(Box value){const int *borrow=value.item;Box out=value;int seen=borrow?*borrow:0;(void)seen;return out;}'),
        owning_contracts)
    negatives['double_array_move']=document(pair_code.replace('Pair result={{a,b}}','Pair result={{a,a}}'),pair_contracts)
    negatives['array_wrong_origin']=document(array_prefix.replace('result={{{a},{b}}}','result={{{b},{a}}}'),array_contracts)
    negatives['array_incomplete_contract']=document(array_prefix,array_contracts.replace(' ((rows 1 item) (borrow 1))',''))
    negatives['overwrite_live_owner']=document(owning_prefix+owning_make+
        owning_main.replace('Box second=relay(first);','Box second=relay(first);second=make();'),owning_contracts)
    negatives['conditional_stack_escape']=document(PREFIX+MAKE.replace('Event result={{input->item},profile};',
                                'int local=3;Event result={{profile?&local:0},profile};'))
    negatives['conditional_owner_copy']=document(owning_prefix+owning_make.replace(
        'Box result={p};', 'Box result={*p?p:0};'),owning_contracts)
    for name,text in negatives.items():
        source=work/f'bad-{name}.cesta';source.write_text(text)
        run([BINARY,'cc','--cc','gcc','-std=c11','-fsyntax-only',source],accepted=False)
    print(f'returned records: {len(positives)} programs, GCC/Clang, sanitizers, export identity; {len(negatives)} refusals'
          + ('; actual plans and mutations kernel-checked' if args.admit else ''))


if __name__=='__main__':main()
