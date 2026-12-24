"""Compare runs of the decoded Lean checker on CeTTa and the PeTTa definition.

The linked profile supplies text concatenation and exact integers. The program itself is the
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
    # The rightmost argument comes first in a Compute message. Integer
    # primitives take signed values. The kernel uses their natural fragment.
    wide = (1 << 137) + 12345
    yield 'integers', [
        ('!(integer:and -1 123)', '123'),
        ('!(integer:or -2 1)', '-1'),
        ('!(integer:xor -1 18)', '-19'),
        ('!(integer:shift-right -7 1)', '-4'),
        ('!(integer:bit-length 0)', '0'),
        ('!(integer:bit-length -256)', '9'),
        ('!(kernel:value shiftLeft (137 1))', f'(lit {1 << 137})'),
        (f'!(kernel:value shiftRight (137 {wide}))', '(lit 1)'),
        (f'!(kernel:value shiftRight (138 {wide}))', '(lit 0)'),
        (f'!(kernel:value land (255 {wide}))', f'(lit {wide & 255})'),
        (f'!(kernel:value lor (4294967296 {wide}))', f'(lit {wide | 4294967296})'),
        (f'!(kernel:value xor ({wide} {wide}))', '(lit 0)'),
        (f'!(kernel:value log2 ({wide}))', '(lit 137)'),
        ('!(kernel:value log2 (0))', '(lit 0)'),
        (f'!(kernel:value div (19 {wide}))', f'(lit {wide // 19})'),
        ('!(kernel:value div (0 19))', '(lit 0)'),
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


def verify(package, directory):
    """Replay the dialogue and arithmetic derivations under the same language definition."""
    env = os.environ.copy()
    # Lean's package environment may use paths relative to its working directory.
    if env.get('LEAN_PATH'):
        env['LEAN_PATH'] = os.pathsep.join(str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep))
    checker = package / 'Mettapedia/Languages/MeTTa/CheckReceipts.lean'
    listing = directory / 'receipts.list'
    listing.write_text('dialogue.atoms dialogue.receipt dialogue.events\nintegers.atoms integers.receipt integers.events\n')
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=package, env=env, text=True)
    lean = Path(prefix.strip()) / 'bin/lean'
    subprocess.run([lean, '--run', checker, 'petta-text', listing.name], cwd=directory, env=env, check=True)
    same_definition(package)


def run(cli, runner, folder, package):
    if package:
        same_definition(package)
    prelude = folder / 'link.metta'
    prelude.write_text('!(import! &self str)\n!(import! &self integer)\n')
    body = source()
    for name, cases in programs():
        program, atoms, engine, reference = (folder / f'{name}.{ext}' for ext in ('metta', 'atoms', 'engine', 'events'))
        program.write_text(body + '\n' + ''.join(call + '\n' for call, _ in cases))
        cmd = [cli, '--lang', 'petta']
        with atoms.open('wb') as out:
            subprocess.run([*cmd, '--print-syntax', 'atoms', program], stdout=out, check=True, cwd=ROOT)
        result = subprocess.run([*cmd, '--run-observation', engine, prelude, program],
                                stdout=subprocess.PIPE, text=True, check=True, cwd=ROOT)
        if result.stdout.splitlines() != ['true', 'true', *(expected for _, expected in cases)]:
            raise ValueError(f'{name}: unexpected engine output {result.stdout}')
        args = [runner]
        if name in ('dialogue', 'integers'):
            args.extend(['--receipt', folder / f'{name}.receipt'])
        with reference.open('wb') as out:
            subprocess.run([*args, atoms], stdout=out, cwd=ROOT, check=True)
        if answers(engine, 2 + len(cases))[2:] != answers(reference, len(cases)):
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
    parser.add_argument('--lean-package', type=Path, help='replay the recorded rule applications in this Lean package environment')
    args = parser.parse_args()
    package = args.lean_package.resolve(strict=True) if args.lean_package else None
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        run(args.cetta.resolve(), args.runner.resolve(), args.output.resolve(), package)
    else:
        with tempfile.TemporaryDirectory() as temporary:
            run(args.cetta.resolve(), args.runner.resolve(), Path(temporary), package)
