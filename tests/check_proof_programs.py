"""Reproduce the Transform programs embedded in the proof services."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = ROOT / 'lib/proof'
# Languages whose definition is the module that Mettapedia reasons about.
SHARED = {name: name + 'Proofs.module' for name in ('HOL', 'Megalodon', 'MM0')}


def definition(library, name):
    return library / SHARED[name] if name in SHARED else PROGRAMS / (name + '.module')


def run_source(binary, name, work):
    """Run functions as ordinary PeTTa, including calls across the two source files."""
    examples = {
        'Lean': ('derive (Functions A B C D)',
                 '(LamEq (Compare A C) (Bind Bound (Compare (B Bound) (D Bound))))'),
        'MM0': ('prove (Conv)',
                '(ReadProof (Bind From (ReadExpr (Bind Bound (Then (PushProof Bound) (PushGoal Bound From))))))'),
        'HOL': ('derive (Inst Theta P)',
                '(Require (Typed Theta) (Sequent (Image (Hypotheses P) (Bind Tm (Substitute Theta Tm))) '
                '(Substitute Theta (Conclusion P))))'),
        'Megalodon': ('prove (ProofLam P D)',
                      '(CheckType Prop (infer P) (Discharge P (Bind Bound (prove (D Bound)))))'),
    }
    query, answer = examples[name]
    driver = work / 'source.metta'
    imports = ''.join(f'!(import! &self {json.dumps(str(PROGRAMS / (stem + ".metta")))})\n'
                      for stem in ('Scoped', name))
    driver.write_text(imports + '!(proof:foldr1 Pair (A B C))\n'
                      + '!(proof:cases Pick ((false X) (p Y) (true Z)) W)\n' + f'!({query})\n')
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    if run.returncode or run.stdout.decode().splitlines() != [
            'true', 'true', '(Pair A (Pair B C))', '(Pick p Y Z)', answer]:
        raise ValueError((name, run.returncode, run.stdout[:400], run.stderr[:200]))


def check_telescopes(binary, work):
    """A later domain can refer to an earlier value, including under another binder."""
    driver = work / 'telescope.metta'
    library = json.dumps(str(PROGRAMS / 'Telescope.metta'))
    driver.write_text(f'''!(import! &self {library})
(= (binder (Pi $a $b)) (DomainBody $a $b))
(= (argument $x $a $_body) ((Check $x $a)))
(= (family) (Pi A (|-> ($x) (Pi (B $x) (|-> ($y) (C $x $y))))))
!(proof:walk binder argument (family) (t u))
!(proof:specialize binder (family) (m n))
!(proof:walk binder argument T ())
!(collapse (proof:walk binder argument (family) (t u v)))
!(proof:walk binder (|-> ($x $d $f) ((After $x ($f seed)))) (Pi P (|-> ($p) (Q $p))) (v))
!(collapse (proof:walk binder (|-> ($x $d $f) (empty)) (family) (t)))
''')
    expected = ['true', '(Walk (C t u) ((Check t A) (Check u (B t))))', '(C m n)',
                '(Walk T ())', '()', '(Walk (Q v) ((After v (Q seed))))', '()']
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    if run.returncode or run.stdout.decode().splitlines() != expected:
        raise ValueError(('telescope', run.returncode, run.stdout[:400], run.stderr[:200]))


def check_folds(binary, work):
    driver = work / 'folds.metta'
    library = json.dumps(str(PROGRAMS / 'Scoped.metta'))
    driver.write_text(f'''!(import! &self {library})
!(proof:fold + 1 (Finite (1 2 3)))
!(proof:fold Pair A (Finite (x y)))
!(proof:fold Pair A (Finite ()))
!(proof:fold Pair A (Arguments X))
!(proof:select-last + (|-> ($s $x) (> $x $s)) 0 (Finite (1 2 7 3)))
!(proof:select-last + (|-> ($s $x) (> $x $s)) 12 (Finite (1 2 3 4)))
!(proof:select-last + (|-> ($s $x) (> $x $s)) 0 (Finite ()))
''')
    expected = ['true', '7', '(Pair (Pair A x) y)', 'A',
                '(Fold A (Arguments X) (Bind State (Bind Item (Pair State Item))))',
                '(Finite (7))', '(Finite ())', '(Finite ())']
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    if run.returncode or run.stdout.decode().splitlines() != expected:
        raise ValueError(('folds', run.returncode, run.stdout[:400], run.stderr[:200]))


def check_environment(binary, work):
    """Run the same declaration lookup at a symbolic and a concrete instance."""
    libraries = ('Scoped', 'Environment', 'Lean', 'Maxima')
    driver = work / 'environment.metta'
    imports = [f'!(import! &self {json.dumps(str(PROGRAMS / (name + ".metta")))})'
               for name in libraries]
    driver.write_text('\n'.join(imports) + '''
(= (TypeScheme family)
   (Scheme (u v) (|-> ($lookup) (lean:sort (lean:imax ($lookup u) ($lookup v))))))
!(derive (lean:sort (lean:zero)))
!(derive (lean:const family ((lean:param v) (lean:zero))))
!(collapse (derive (lean:const family ((lean:zero)))))
!(collapse (proof:environment (u u) (1 2)))
!(collapse (proof:lookup (proof:environment (u v) (2 3)) missing))
!(proof:instantiate (Scheme (a b) (|-> ($f) (Pair ($f a) ($f b)))) (b a))
!(proof:instantiate (Scheme () (|-> ($f) Closed)) ())
''')
    expected = ['true'] * len(libraries) + [
        '(Universe (lean:sort (lean:succ (lean:zero))))',
        '(Constant (lean:sort (lean:imax (lean:param v) (lean:zero))))',
        '()', '()', '()', '(Pair b a)', 'Closed']
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    if run.returncode or run.stdout.decode().splitlines() != expected:
        raise ValueError(('environment', run.returncode, run.stdout[:400], run.stderr[:200]))


def check_levels(binary, work):
    """Compare the ordinary MeTTa algebra with direct evaluation at concrete assignments."""
    points = [(a, b) for a in range(6) for b in range(6)]
    zero = '(lean:zero)', [0 for _ in points]
    u = '(lean:param U)', [a for a, _ in points]
    v = '(lean:param V)', [b for _, b in points]

    def succ(x):
        return f'(lean:succ {x[0]})', [i + 1 for i in x[1]]

    def join(x, y, op='max'):
        values = [max(i, j) if op == 'max' or j else 0 for i, j in zip(x[1], y[1])]
        return f'(lean:{op} {x[0]} {y[0]})', values

    one = succ(zero)
    levels = [zero, one, succ(one), u, v, succ(u), succ(v), join(u, v), join(u, v, 'imax'),
              join(v, u, 'imax'), join(join(one, u), u, 'imax'), join(succ(one), u, 'imax'),
              join(succ(u), join(u, v, 'imax'), 'imax'), succ(join(v, u, 'imax'))]
    imports = [f'!(import! &self {json.dumps(str(PROGRAMS / (name + ".metta")))})'
               for name in ('Scoped', 'Lean', 'Maxima')]
    queries = [f'!(level:order (Below {x} {y}))' for x, _ in levels for y, _ in levels]
    expected = [{str(all(a <= b for a, b in zip(xs, ys))).lower()} for _, xs in levels for _, ys in levels]
    for x, xs in levels:
        for y, ys in levels:
            queries.append(f'!(level:product (Family {x} {y}))')
            # Compare the resulting expression with imax evaluated at
            # each assignment, independently of the simplification order.
            target = [max(i, j) if j else 0 for i, j in zip(xs, ys)]
            forms = [(x, xs), (y, ys), join((x, xs), (y, ys)), join((x, xs), (y, ys), 'imax')]
            expected.append({text for text, values in forms if values == target})
    driver = work / 'levels.metta'
    driver.write_text('\n'.join(imports + queries) + '\n')
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    answers = run.stdout.decode().splitlines()
    if run.returncode or answers[:len(imports)] != ['true'] * len(imports):
        raise ValueError(('maxima', run.returncode, answers[:4], run.stderr[:200]))
    for expr, want, got in zip(queries, expected, answers[len(imports):], strict=True):
        if got not in want:
            raise AssertionError((expr, want, got))
    print(f'PASS {len(queries)} PeTTa universe comparisons and products on {len(points)} assignments')


def lean_library(directory):
    """Reproduce the joined Lean theory and remove the optional source index."""
    header = '-- This is an autogenerated file constructed by `mm0-rs join natops.mm0`.\n'
    names = [name + '.mm0' for name in ('core', 'alpha', 'proj', 'natlit', 'conj', 'strlit', 'natops')]
    spec = header + '-- It concatenates the files:\n' + ''.join('-- * ' + n + '\n' for n in names)
    for i, name in enumerate(names):
        body = (directory / name).read_text()
        if i:
            prefix = f'import "{names[i - 1]}";\n'
            if not body.startswith(prefix):
                raise ValueError(f'Unexpected library order at {name}')
            body = '\n' + body[len(prefix):]
        line = '-' * (len(name) + 6)
        spec += f'\n{line}\n-- {name} --\n{line}\n{body}'
    if re.search(r'^\s*(?:(?:strict|pure|provable|free)\s+)*(?:sort|term|axiom|theorem)\s+_', spec, re.M):
        raise ValueError('Lean receipt namespace occupied by base library')
    data = bytearray((directory / 'natops_base.mmb').read_bytes())
    if data[:6] != b'MM0B\x01\x0f' or struct.unpack_from('<II', data, 8) != (114, 242):
        raise ValueError('Unexpected Lean theory')
    offset, = struct.unpack_from('<I', data, 24)
    while data[offset]:
        width = (0, 1, 2, 4)[data[offset] >> 6]
        length = int.from_bytes(data[offset+1:offset+1+width], 'little')
        if length <= width or offset + length + 5 > len(data):
            raise ValueError('Malformed base statement')
        offset += length
    data[32:40] = bytes(8)
    return spec.encode(), bytes(data[:offset]) + bytes(5)


def compile_source(binary, library, source, work, *, conversion=None):
    out = work / source.with_suffix('.tcalc').name
    driver = work / 'compile.metta'
    compiler = ROOT / 'lib/tcalc_gslt_transform.metta'

    def quote(path):
        return json.dumps(str(path))

    imports = f'!(import! &self {quote(compiler)})'
    paths = f'(LCons {quote(library)} LNil)'
    if source.name == 'Lean.module':
        page = conversion or library / 'LeanConversion.module'
        imports += f'\n!(import! &self {quote(PROGRAMS / "LeanConversion.metta")})'
        call = f'(lc:compile {quote(source)} {quote(page)} {paths})'
    else:
        call = f'(gslt:compile-transform {quote(source)} "" {paths})'
    driver.write_text(f'''{imports}
!(case {call}
  (((Compiled $rules $frames $text)
    (let $written (fs:write {quote(out)} $text) (compiled $rules $frames)))
   ($error $error)))
''')
    run = subprocess.run([binary, '--lang', 'petta', driver], cwd=ROOT, capture_output=True)
    if run.returncode or b'(compiled ' not in run.stdout or not out.is_file():
        raise ValueError((source.name, run.returncode, run.stdout[:200], run.stderr[:200]))
    return out.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('mettapedia', type=Path)
    parser.add_argument('--write', action='store_true', help='regenerate the deployable Transform files')
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    library = (args.mettapedia / 'metta/gslt/module').resolve(strict=True)
    names = {'Lean', 'HOL', 'MM0', 'Megalodon'}
    with tempfile.TemporaryDirectory() as td:
        check_telescopes(binary, Path(td))
        check_folds(binary, Path(td))
        check_environment(binary, Path(td))
        check_levels(binary, Path(td))
        for name in sorted(names):
            run_source(binary, name, Path(td))
            module = definition(library, name)
            built = compile_source(binary, library, module, Path(td))
            if b'(native-binder lam)' not in built or b'(rewrite ' not in built:
                raise ValueError(f'{name} lost its scoped program')
            target = PROGRAMS / (name + '.tcalc')
            if args.write:
                target.write_bytes(built)
            elif target.read_bytes() != built:
                raise ValueError(f'{target.name} differs from {module.name}')
            print(f'{name}: {built.count(b"(rewrite ")} operations, {len(built)} bytes')
    for ext, built in zip(('mm0', 'mmb'), lean_library(args.mettapedia / 'metta/mm0/lean')):
        target = PROGRAMS / ('Lean.' + ext)
        if args.write:
            target.write_bytes(built)
        elif target.read_bytes() != built:
            raise ValueError(f'{target.name} differs from the Lean theory')
        print(f'{target.name}: {len(built)} bytes')
    labels = (args.mettapedia / 'metta/mm0/lean/labels/corpus.tsv').read_bytes()
    if hashlib.sha256(labels).hexdigest() != '53f1a94002e298c385b3e4d73c217375f5eef43f159563e9cd95dcd4d2fe68de':
        raise ValueError('Review the new Lean receipt name corpus before updating the pin')
    target = ROOT / 'tests/lean/receipt_labels.tsv'
    if args.write:
        target.write_bytes(labels)
    elif target.read_bytes() != labels:
        raise ValueError('Lean receipt name corpus differs from the verified encoder')


if __name__ == '__main__':
    main()
