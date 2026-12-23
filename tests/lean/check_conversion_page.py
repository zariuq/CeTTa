"""Change one comparison alternative at a time and replay three tiny witnesses."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_proof_programs import compile_source, PROGRAMS, ROOT
import inductive_blocks as b


REMOVE = {
    'proof': '(Proposition (compare s s) ^p.(Change (compare t t) p))',
    'eta': '(FunctionEta s t)',
    'beta': '(Left (Compute s) ^r.(compare r t))',
}


def build(binary, project, work):
    library = project / 'metta/gslt/module'
    text = (library / 'LeanConversion.module').read_text()
    work.mkdir(parents=True, exist_ok=True)
    for old, new in [
        ('(compare s t) ~>', '(compare s s) ~>'),
        ('"FunctionEta" s t : TypesFound;', '"FunctionEta" s t : Steps;'),
        ('FunctionEta . s:Expr, t:Expr', 'FunctionEta . s:Level, t:Expr'),
        ('(atType s t a) ~>', '(atType s t s) ~>'),
        ('(Change (compare t t) p)', '(Change (compare t t) s)'),
        ('(Change (compare s t) a)', '(Change (compare t s) a)'),
    ]:
        if text.count(old) != 1:
            raise ValueError(f'expected exactly one {old}')
        page = work / 'altered.module'
        page.write_text(text.replace(old, new))
        try:
            compile_source(binary, library, PROGRAMS / 'Lean.module', work, conversion=page)
        except ValueError as exc:
            if 'gslt:refused' not in str(exc):
                raise
        else:
            raise AssertionError(f'compiled an unsupported pattern {new}')

    for name, step in REMOVE.items():
        target = work / name
        (target / 'runtime/generated').mkdir(parents=True)
        for file in ('HOL', 'Lean', 'MM0', 'Megalodon'):
            for suffix in ('.metta', '.tcalc'):
                shutil.copyfile(PROGRAMS / (file + suffix), target / (file + suffix))
        page = target / 'LeanConversion.module'
        if text.count(step) != 1:
            raise ValueError(f'expected exactly one {name} case')
        page.write_text(text.replace(step, '(Congruence s t)'))
        changed = compile_source(binary, library, PROGRAMS / 'Lean.module', target, conversion=page)
        if changed == (PROGRAMS / 'Lean.tcalc').read_bytes():
            raise ValueError(f'{name} change did not reach Transform')


def comparisons():
    d = b.Document()
    d.axiom("P", b.PROP)
    d.axiom("a", b.const("P"))
    d.axiom("b", b.const("P"))
    d.axiom("F", b.arrow(b.const("P"), b.TYPE))
    d.axiom("x", b.call(b.const("F"), b.const("a")))
    d.define("changeProof", b.call(b.const("F"), b.const("b")), b.const("x"))
    yield "proof", d
    d = b.Document()
    ty = b.arrow(b.TYPE, b.TYPE)
    d.axiom("f", ty)
    d.axiom("G", b.arrow(ty, b.TYPE))
    d.axiom("x", b.call(b.const("G"), b.const("f")))
    d.define("expand", b.call(b.const("G"), b.fun(b.TYPE, body=lambda x: b.call(b.const("f"), x))), b.const("x"))
    yield "eta", d
    d = b.Document()
    d.axiom("A", b.TYPE)
    d.axiom("x", b.const("A"))
    ty = b.call(b.fun(b.TYPE, body=lambda x: x), b.const("A"))
    d.define("contract", ty, b.const("x"))
    yield "beta", d


def run(binary, data, engine):
    result = subprocess.run([binary, '--lang', 'lean', '--engine', engine,
                             '--profile', 'open', '--explain', data],
                            cwd=ROOT, capture_output=True, check=False)
    if result.returncode not in (0, 1, 2):
        raise AssertionError((data.name, result.returncode, result.stderr[:200]))
    out = json.loads(result.stdout)
    if out.get('checker_backend') != engine or out.get('line') != len(data.read_bytes().splitlines()):
        raise AssertionError(out)
    return out['verdict'], result.returncode


def check(binary, work):
    for name, doc in comparisons():
        data = work / (name + '.ndjson')
        data.write_text('\n'.join(doc.lines) + '\n')
        good = ('accepted', 0)
        if run(binary, data, 'derived') != good:
            raise AssertionError(name)
        for removed in REMOVE:
            changed = work / removed / 'checker'
            got = run(changed, data, 'derived')
            expected = (('rejected', 1), ('declined', 2)) if name == removed else (good,)
            if got not in expected or run(changed, data, 'metta') != good:
                raise AssertionError((name, removed, got))
    print('PASS conversion alternatives, scoped mutations and engine isolation')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode', choices=['build', 'check'])
    cli.add_argument('binary', type=Path)
    cli.add_argument('project', type=Path)
    cli.add_argument('work', type=Path)
    args = cli.parse_args()
    if args.mode == 'build':
        build(args.binary.resolve(), args.project.resolve(), args.work.resolve())
    else:
        check(args.binary.resolve(), args.work.resolve())
