"""Compare runs of the decoded Lean checker on CeTTa and the PeTTa definition.

The linked profile supplies text concatenation. The program itself is the
kernel, two tables, the driver's protocol and the decoded input adapter.
Run from the CeTTa checkout with the path to the PeTTaText runner. Only
the short cases get full receipts, since those record every evaluator step.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_lean_kernel import FIRST, HERE, ROOT, protocol


def source():
    def equations(name):
        text = (ROOT / 'lib' / name).read_text()
        return '\n'.join(line for line in text.splitlines() if not line.startswith('!(import!'))

    return '\n'.join([equations('proof/LiteralLaws.metta'), equations('proof/StandardAxioms.metta'),
                      equations('lean_kernel.metta'), protocol(), (HERE.parent / 'decoded.metta').read_text()])


def request(records, steps):
    return f'!(check:verdict (quote ({FIRST} {records})) (quote (Says ({steps}))))'


def programs():
    axiom = ('(JsonObject ((JsonPair "in" 1) (JsonPair "str" (JsonObject '
             '((JsonPair "pre" 0) (JsonPair "str" "X")))))) '
             '(JsonObject ((JsonPair "ie" 0) (JsonPair "sort" 0))) '
             '(JsonObject ((JsonPair "axiom" (JsonObject ((JsonPair "name" 1) '
             '(JsonPair "levelParams" (JsonArray ())) (JsonPair "type" 0) (JsonPair "isUnsafe" false))))))')
    # The source record used by FileControls. It exercises both outer
    # field orders, a nonstandard axiom and a reused proof of its sort.
    proposition = ('(JsonObject ((JsonPair "in" 1) (JsonPair "str" (JsonObject '
                   '((JsonPair "str" "P") (JsonPair "pre" 0)))))) '
                   '(JsonObject ((JsonPair "sort" 0) (JsonPair "ie" 0))) '
                   '(JsonObject ((JsonPair "axiom" (JsonObject ((JsonPair "name" 1) '
                   '(JsonPair "levelParams" (JsonArray ())) (JsonPair "type" 0) '
                   '(JsonPair "isUnsafe" false))))))')
    proof = '(Step (Sort Zero Zero)) (Proof 0 0 ())'
    unproved = '(Unproved 0 "axiom" ("X"))'
    yield 'dialogue', [
        ('!(kernel:start)', 'true'),
        ('!(kernel:hear (quote End))', '(Assuming ())'),
        ('!(kernel:hear (quote (Step (Sort Zero Zero))))', '0'),
        (request(axiom, proof), '(Verified 1 (Assuming (("X"))))'),
        (request(proposition, proof), '(Verified 1 (Assuming (("P"))))'),
        (request(proposition.replace('"name" 1', '"name" 0'), proof),
         '(Verified 1 (Assuming (())))'),
        (request(proposition, '(Step (Sort Zero Zero)) (Proof 1 0 ())'),
         '(Unproved 0 "axiom" ("P"))'),
        (request(axiom, ''), unproved),
        (request(axiom, 'End'), unproved),
        (request(axiom, '(Proof 0 0 ())'), unproved),
    ]
    expected = {
        'small': '(Verified 8)',
        'axioms': '(Verified 13)',
        'blocks': '(Verified 13 (Assuming (("A") ("a") ("b") ("P") ("Rel"))))',
        'lets': '(Verified 23 (Assuming (("A") ("a") ("pair"))))',
    }
    for name, result in expected.items():
        messages = re.findall(r'^!\(again (.+)\)$', (HERE / 'data' / f'{name}.metta').read_text(), re.M)
        records = ' '.join(x[len('(Record '):-1] for x in messages if x.startswith('(Record '))
        steps = ' '.join(x for x in messages if not x.startswith('(Record '))
        yield name, [(request(records, steps), result)]


def answers(path, count):
    events = [json.loads(row) for row in path.read_text().splitlines()]
    header, *body, final = events
    if (header['event'] != 'header' or final['event'] != 'final' or final['dialect_exit'] != 0
            or final['queries_declared'] != count or final['queries_unsettled'] or len(body) != 3 * count):
        raise ValueError(f'{path}: wrong event count or incomplete run')
    results = []
    for i in range(count):
        start, answer, end = body[3*i:3*i+3]
        if ([(e['event'], e['query']) for e in (start, answer, end)] !=
                [('begin', i+1), ('answer', i+1), ('end', i+1)]
                or not answer['complete'] or end['stop'] != 0):
            raise ValueError(f'{path}: query {i+1} did not give one complete answer')
        results.append(answer['value'])
    return results


def same_definition(package):
    """The executable definition and Lean quotation must use the same sources."""
    compiled = ROOT / 'langdef/definitions'
    quoted = package.parents[1] / 'metta/gslt/module/definitions'
    pending = ['PeTTaText.module']
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        data = (compiled / name).read_bytes()
        if data != (quoted / name).read_bytes():
            raise ValueError(f'PeTTa definition differs in {name}')
        for path in re.findall(r'^\s*import\s+"([^"]+)"', data.decode(), re.M):
            pending.append(str(Path(name).parent / path))
    print(f'{len(seen)} matching definition modules', flush=True)


def checked_proofs(report):
    """Check all printed axiom reports, including multi-line lists."""
    expected = {'compiled_replay', 'compiled_sources', 'compiled_lines',
                'scope_merge', 'node_code', 'image_code', 'opening_code', 'opening_sound',
                'application_sound', 'local_prefix', 'binder_round_trip', 'binder_code',
                'at_place_code', 'put_code', 'level_image_code', 'specialization_sound',
                'catalog_prefix', 'beta_code', 'rebuild_code', 'project_code', 'field_code',
                'literals_code', 'character_code', 'numeral_code', 'numeral_cache',
                'numeral_licence', 'inference_code', 'division_code', 'arithmetic_code',
                'literal_evaluation', 'vocabulary', 'computation_code', 'inference_coverage',
                'Declarations.publication', 'Declarations.dialogue', 'Declarations.quotient',
                'Declarations.installed_quotient', 'Declarations.familyPublication',
                'LetExpansion.equations', 'LetExpansion.expanded', 'LetExpansion.signature',
                'LetExpansion.reindexes', 'FileDeclarations.records', 'FileDeclarations.source',
                'FileDeclarations.begins', 'FileDeclarations.settles', 'Families.source',
                'FileDeclarations.parse', 'FileDeclarations.dataCode',
                'FileDeclarations.receives', 'FileDeclarations.row_frame',
                'FileDeclarations.file_reader', 'FileDeclarations.checker',
                'FileDeclarations.report_P', 'FileDeclarations.quotientReader', 'FileDeclarations.compiled_admissions',
                'Families.physical', 'Families.scheduled', 'Families.typedOwners',
                'FileDeclarations.bound_admissions', 'Families.discovery', 'Families.containerInputs',
                'Families.typedDiscovery', 'Families.typedConstructors', 'Families.uniform', 'Families.parameters', 'Families.headers',
                'Families.ordered', 'Families.opens', 'ArithmeticLaws.schemes',
                'ArithmeticLaws.driver', 'ArithmeticLaws.handles', 'ArithmeticLaws.settles'}
    permitted = {'propext', 'Classical.choice', 'Quot.sound'}
    checked = set()
    reports = re.findall(r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
    for name, dependencies in reports:
        extra = {a.strip() for a in dependencies.split(',') if a.strip()} - permitted
        if extra:
            raise ValueError(f'{name} uses additional axioms {sorted(extra)}')
        if name.startswith('CheckLeanPeTTa.'):
            checked.add(name.removeprefix('CheckLeanPeTTa.'))
    missing = expected - checked
    if missing:
        raise ValueError(f'missing axiom reports {sorted(missing)}')
    if 'sorryAx' in report or 'declaration uses ' in report and 'sorry' in report:
        raise ValueError('incomplete proof in Lean output')
    print(f'{len(reports)} axiom reports checked', flush=True)


def verify(package, directory):
    """Check the quoted program and replay the recorded rule applications."""
    env = dict(os.environ, CETTA_ROOT=str(ROOT))
    # Lean's package environment may use paths relative to its working directory.
    if env.get('LEAN_PATH'):
        env['LEAN_PATH'] = os.pathsep.join(str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep))
    checker = package / 'Mettapedia/Languages/MeTTa/CheckReceipts.lean'
    listing = directory / 'receipts.list'
    listing.write_text('dialogue.atoms dialogue.receipt dialogue.events\n')
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=package, env=env, text=True)
    lean = Path(prefix.strip()) / 'bin/lean'
    subprocess.run([lean, '--run', checker, 'petta-text', listing.name], cwd=directory, env=env, check=True)
    result = subprocess.run([lean, package / 'scripts/CheckLeanPeTTa.lean'], cwd=package, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    checked_proofs(result.stdout)
    same_definition(package)


def run(cli, runner, folder, package):
    if package:
        same_definition(package)
    prelude = folder / 'link.metta'
    prelude.write_text('!(import! &self str)\n')
    body = source()
    for name, cases in programs():
        program, atoms, engine, reference = (folder / f'{name}.{ext}' for ext in ('metta', 'atoms', 'engine', 'events'))
        program.write_text(body + '\n' + ''.join(call + '\n' for call, _ in cases))
        cmd = [cli, '--lang', 'petta']
        with atoms.open('wb') as out:
            subprocess.run([*cmd, '--print-syntax', 'atoms', program], stdout=out, check=True, cwd=ROOT)
        result = subprocess.run([*cmd, '--run-observation', engine, prelude, program],
                                stdout=subprocess.PIPE, text=True, check=True, cwd=ROOT)
        if result.stdout.splitlines() != ['true', *(expected for _, expected in cases)]:
            raise ValueError(f'{name}: unexpected engine output {result.stdout}')
        args = [runner]
        if name == 'dialogue':
            args.extend(['--receipt', folder / 'dialogue.receipt'])
        with reference.open('wb') as out:
            subprocess.run([*args, atoms], stdout=out, cwd=ROOT, check=True)
        if answers(engine, 1 + len(cases))[1:] != answers(reference, len(cases)):
            raise ValueError(f'{name}: different structural answers')
        print(f'{name}: {len(cases)} exact replies', flush=True)
    if package:
        verify(package, folder.resolve())
        if body != source():
            raise ValueError('decoded PeTTa program changed during qualification')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cetta', type=Path)
    parser.add_argument('runner', type=Path)
    parser.add_argument('--output', type=Path, help='keep the observations and the dialogue receipt for replay')
    parser.add_argument('--lean-package', type=Path, help='also check the program proof and receipt in this Lean package environment')
    args = parser.parse_args()
    package = args.lean_package.resolve(strict=True) if args.lean_package else None
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        run(args.cetta.resolve(), args.runner.resolve(), args.output.resolve(), package)
    else:
        with tempfile.TemporaryDirectory() as temporary:
            run(args.cetta.resolve(), args.runner.resolve(), Path(temporary), package)
