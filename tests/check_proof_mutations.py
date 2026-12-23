"""Change a mathematical operation in each source and test the resulting checkers."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from check_proof_programs import PROGRAMS, ROOT, compile_source, definition


# Each replacement has the expected sort and arity. The altered procedure
# must run and reach the changed operation on an otherwise valid document.
CHANGES = {
    'Lean': (
        ('(Variable (LocalType $i))', '(Universe (LocalType $i))'),
        ('"Variable"("LocalType"(i))', '"Universe"("LocalType"(i))')),
    'HOL': (
        ('(Equal $t $t)', '(Equal $t (Body $t))'),
        ('(Equal t t)', '(Equal t (Body t))')),
    'MM0': (
        ('(prove (Ref $i)) (Recall $i)', '(prove (Ref $i)) Refuse'),
        ('(prove (Ref i)) ~> (Recall i)', '(prove (Ref i)) ~> (Refuse)')),
    'Megalodon': (
        ('(infer (Local $x)) (Lookup $x)', '(infer (Local $x)) PrefixOnly'),
        ('(infer (Local x)) ~> (Lookup x)', '(infer (Local x)) ~> (PrefixOnly)')),
}


def build(binary, project, work):
    library = project / 'metta/gslt/module'
    # Mutate one language at a time. If either driver silently uses
    # the other's program, the unchanged control will expose the swap.
    for engine in ('metta', 'derived'):
        (work / engine / 'runtime/generated').mkdir(parents=True)
    for name, changes in CHANGES.items():
        for engine, suffix, (old, new) in zip(
                ('metta', 'derived'), ('.metta', '.module'), changes, strict=True):
            path = work / engine / (name + suffix)
            written = PROGRAMS / path.name if suffix == '.metta' else definition(library, name)
            source = written.read_text()
            if source.count(old) != 1:
                raise ValueError(f'expected one occurrence in {path.name} of {old}')
            path.write_text(source.replace(old, new))
        for engine, suffix in (('metta', '.tcalc'), ('derived', '.metta')):
            shutil.copyfile(PROGRAMS / (name + suffix), work / engine / (name + suffix))
        target = work / 'derived'
        changed = compile_source(binary, library, target / (name + '.module'), target)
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

    def run(exe, engine, peer=None, report=None):
        flags = ['--check', f'kernel.{lang}=checked:{engine}+{peer}'] if peer else []
        settings = dict(env, CETTA_CHECK_REPORT=str(report)) if report else env
        return subprocess.run([exe, '--lang', lang, '--engine', engine, *flags, *args],
                              cwd=ROOT, env=settings, capture_output=True, timeout=30)

    for lang, (args, reason) in cases.items():
        for engine in ('native', 'metta', 'derived'):
            good = run(binary, engine)
            if good.returncode:
                raise AssertionError((lang, engine, good.returncode, good.stderr[:200]))
            for altered in ('metta', 'derived'):
                exe = work / altered / 'checker'
                changed = run(exe, engine)
                if altered != engine:
                    if changed.returncode or changed.stdout != good.stdout:
                        raise AssertionError((lang, altered, 'unrelated engine changed', engine))
                    continue
                if changed.returncode <= 0 or reason.lower() not in (changed.stdout + changed.stderr).lower():
                    raise AssertionError((lang, engine, changed.returncode, changed.stdout[:300], changed.stderr[:300]))
                for other in ('native', 'derived' if engine == 'metta' else 'metta'):
                    for primary, peer in ((engine, other), (other, engine)):
                        report = work / altered / f'{lang}-{primary}-{peer}.log'
                        compared = run(exe, primary, peer, report)
                        events = report.read_text()
                        if (compared.returncode <= 0 or
                                f'(kernel.{lang} checked:{primary}+{peer})' not in events or
                                not re.search(rf'\(check kernel\.{lang} \S+ disagree [1-9]', events)):
                            raise AssertionError((lang, altered, primary, peer, compared.stderr[:200], events))
        print(f'PASS {lang} source isolation and disagreement in both comparison orders')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('build', 'check'))
    parser.add_argument('binary', type=Path)
    parser.add_argument('project', type=Path)
    parser.add_argument('work', type=Path)
    args = parser.parse_args()
    (build if args.action == 'build' else check)(
        args.binary.resolve(strict=True), args.project.resolve(strict=True), args.work.resolve(strict=True))
