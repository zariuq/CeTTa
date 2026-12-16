"""Change a mathematical operation in each source and test the resulting checkers."""
import argparse
import os
from pathlib import Path
import subprocess

from check_proof_programs import PROGRAMS, ROOT, compile_source


# Each replacement has the expected sort and arity. The altered procedure
# must run and reach the changed operation on an otherwise valid document.
CHANGES = {
    'Lean': (
        ('(derive (Local)) Variable', '(derive (Local)) Universe'),
        ('"derive"("Local") ~> "Variable"', '"derive"("Local") ~> "Universe"')),
    'HOL': (
        ('(Equal $t $t)', '(Equal $t (Body $t))'),
        ('"Equal"(t,t)', '"Equal"(t,"Body"(t))')),
    'MM0': (
        ('(prove (Ref)) Recall', '(prove (Ref)) Refuse'),
        ('"prove"("Ref") ~> "Recall"', '"prove"("Ref") ~> "Refuse"')),
    'Megalodon': (
        ('(infer (Local)) Lookup', '(infer (Local)) PrefixOnly'),
        ('"infer"("Local") ~> "Lookup"', '"infer"("Local") ~> "PrefixOnly"')),
}


def build(binary, project, work):
    for name, changes in CHANGES.items():
        for suffix, (old, new) in zip(('.metta', '.module'), changes, strict=True):
            path = work / (name + suffix)
            source = (PROGRAMS / path.name).read_text()
            if source.count(old) != 1:
                raise ValueError(f'expected one occurrence in {path.name} of {old}')
            path.write_text(source.replace(old, new))
        changed = compile_source(binary, project / 'metta/gslt/module', work / (name + '.module'), work)
        if changed == (PROGRAMS / (name + '.tcalc')).read_bytes():
            raise ValueError(f'{name} change did not reach Transform')


def check(binary, project, work):
    fixtures = ROOT / 'tests'
    mm0 = fixtures / 'mm0/fixtures'
    cases = {
        'lean': ([project / 'metta/mm0/lean/arena/013_thmProof.ndjson'], b'invalid proof step'),
        'mm0': ([mm0 / 'hol.mmb', mm0 / 'hol.mm0'], b'proof uses Sorry'),
        'hol': (['--count-only', fixtures / 'hol_light/fixtures/d1-minimal.hrs'], b'mk_comb: types do not agree'),
        'mg': ([fixtures / 'megalodon/verdict/checked-identity.mg'], b'type quantifier'),
    }
    env = dict(os.environ, PATH='')
    for key in ('CETTA_CHECK', 'CETTA_CHECK_REPORT'):
        env.pop(key, None)

    def run(exe, engine):
        return subprocess.run([exe, '--lang', lang, '--engine', engine, *args],
                              cwd=ROOT, env=env, capture_output=True, timeout=30)

    for lang, (args, reason) in cases.items():
        for engine in ('native', 'metta', 'derived'):
            good = run(binary, engine)
            changed = run(work / 'checker', engine)
            if good.returncode:
                raise AssertionError((lang, engine, good.returncode, good.stderr[:200]))
            if engine == 'native':
                if changed.returncode or changed.stdout != good.stdout:
                    raise AssertionError((lang, 'native result changed'))
            elif changed.returncode <= 0 or reason.lower() not in (changed.stdout + changed.stderr).lower():
                raise AssertionError((lang, engine, changed.returncode, changed.stdout[:300], changed.stderr[:300]))
        print(f'PASS {lang}: both changed operations reached, native result preserved')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('build', 'check'))
    parser.add_argument('binary', type=Path)
    parser.add_argument('project', type=Path)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    (build if args.action == 'build' else check)(
        args.binary.resolve(strict=True), args.project.resolve(strict=True), args.work.resolve(strict=True))
