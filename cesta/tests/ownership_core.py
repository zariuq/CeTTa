"""Exercise ownership over the actual preprocessed C tree and both build paths."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

from oracles.pro_compact_cesta import Sym, Text, parse

ROOT = Path(__file__).resolve().parent.parent
BINARY = ROOT / "build/cesta"


def document(source, contracts=""):
    return '(cesta native-c/1 compact-c/2 (unit (ownership (check-all) ' + contracts + ') (native ' + json.dumps(source) + ')))\n'


# The MeTTa runners and this standalone qualification job use the same
# facts. Parse only the case data. No MeTTa executable is needed here.
CATALOG = (ROOT / 'tests/ownership/core.metta').read_bytes()


def read_cases(catalog):
    fragments, positive, negative = {}, {}, {}

    def text(field):
        if isinstance(field, Text):
            return field.data.decode()
        if isinstance(field, Sym):
            return fragments[field]
        return ''.join(text(part) for part in field)

    for tag, key, *fields in parse(catalog):
        if tag == 'OwnershipText':
            assert isinstance(key, Sym) and key not in fragments and len(fields) == 1
            fragments[key] = text(fields[0])
            continue
        table = {'OwnershipAccept': positive, 'OwnershipRefuse': negative}[tag]
        name = key.data.decode()
        assert name not in table and len(fields) == (2 if table is positive else 3), name
        table[name] = tuple(text(field) for field in fields)
    assert (len(positive), len(negative)) == (139, 174)
    return fragments, positive, negative


FRAGMENTS, POSITIVE, NEGATIVE = read_cases(CATALOG)
HEAP_C = FRAGMENTS['HEAP_C']
HEAP_CONTRACT = FRAGMENTS['HEAP_CONTRACT']


def run(args):
    return subprocess.run(list(map(str,args)),cwd=ROOT,capture_output=True,text=True)


def main():
    global BINARY
    parser = argparse.ArgumentParser()
    parser.add_argument("--cesta",type=Path,default=BINARY)
    parser.add_argument("--output",type=Path,default=ROOT/"build/ownership-core.json")
    parser.add_argument("--quick",action="store_true")
    parser.add_argument("--case",action="append",default=[])
    parser.add_argument("--checkpoints",type=Path)
    args = parser.parse_args()
    BINARY = args.cesta
    assert set(args.case) <= POSITIVE.keys() | NEGATIVE.keys(),args.case
    count = 0
    reused = 0
    if args.checkpoints: args.checkpoints.mkdir(parents=True,exist_ok=True)
    identity=hashlib.sha256(BINARY.read_bytes()+Path(__file__).read_bytes()+CATALOG).hexdigest()
    tested = {True:set(),False:set()}
    with tempfile.TemporaryDirectory(prefix="ownership-",dir=ROOT/"build") as temporary:
        directory = Path(temporary)
        for compiler in (("gcc",) if args.quick else ("gcc","clang")):
            version=run([compiler,"--version"])
            assert version.returncode==0,version.stderr
            for accepted, cases in ((True,POSITIVE),(False,NEGATIVE)):
                for name, case in cases.items():
                    if args.case and name not in args.case:
                        continue
                    if args.quick and not args.case and name not in {"fields","returned_field","heap_move","overlapping_mutable","return_local","wrong_allocator","returned_view","owning_view_move","view_too_long","view_length_update"}:
                        continue
                    tested[accepted].add(name)
                    source, contracts, *needle = case
                    fingerprint=hashlib.sha256((identity+compiler+version.stdout+version.stderr+
                        json.dumps([name,source,contracts,needle,accepted])).encode()).hexdigest()
                    suffix = ''
                    if name in POSITIVE and name in NEGATIVE:
                        suffix = '-accepted' if accepted else '-refused'
                    checkpoint=args.checkpoints/(compiler+'-'+name+suffix+'.json') if args.checkpoints else None
                    previous={}
                    if checkpoint and checkpoint.is_file():
                        try:previous=json.loads(checkpoint.read_text())
                        except (OSError,ValueError):pass
                    if previous.get('fingerprint')==fingerprint and previous.get('checks')==2:
                        count+=2;reused+=1
                        continue
                    raw = directory/(name+".c"); raw.write_text(source)
                    baseline = run([compiler,"-std=c11","-fsyntax-only",raw])
                    assert baseline.returncode == 0,(name,baseline.stderr)
                    authored = directory/(name+".cesta"); authored.write_text(document(source,contracts))
                    exported = directory/(name+"-export.c")
                    commands = [
                        [BINARY,"export-c",authored,"--std=c11","--cc",compiler,"-o",exported],
                        [BINARY,"cc","--cc",compiler,"-std=c11","-fsyntax-only",authored],
                    ]
                    for command in commands:
                        result = run(command)
                        assert (result.returncode == 0) == accepted,(name,command,result.stderr)
                        if not accepted:
                            assert "ownership" in result.stderr and needle[0] in result.stderr,(name,result.stderr)
                        count += 1
                    if accepted:
                        native = run([compiler,"-std=c11","-fsyntax-only",exported])
                        assert native.returncode == 0,(name,native.stderr)
                    if checkpoint:
                        checkpoint.write_text(json.dumps(dict(fingerprint=fingerprint,checks=2,
                            case=name,compiler=compiler,accepted=accepted),indent=2)+'\n')
    assert count > 0, "no requested ownership controls ran"
    args.output.parent.mkdir(parents=True,exist_ok=True)
    compilers = ["gcc"] if args.quick else ["gcc","clang"]
    args.output.write_text(json.dumps({"checks":count,"positive":len(tested[True]),"negative":len(tested[False]),
        "compilers":compilers,"paths":["compile","export"],"reused_cases":reused},indent=2)+"\n")
    print(f"ownership: {count} compiler/export checks; {len(tested[True])} accepted and {len(tested[False])} refused programs under {'/'.join(compilers)}")


if __name__ == "__main__":
    main()
