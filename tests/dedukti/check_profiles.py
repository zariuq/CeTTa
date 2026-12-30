"""Exercise the optional Dedukti judgments with both readers and altered sources."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from compare_dk import ROOT, derived_status


def require(condition, where):
    if not condition:
        raise AssertionError(where)


def compile_variant(binary, directory, variant, label):
    """Omit one complete inference from a copy of the authored theory."""
    src = ROOT / 'langdef' / 'dedukti'
    for name in ('DeduktiLogic.module', 'DeduktiComputation.module'):
        shutil.copyfile(src / name, directory / name)
    name = 'DeduktiProfiles.module'
    source = (src / name).read_text()
    start = '      ' + label + ' .'
    require(source.count(start) == 1, label)
    begin = source.index(start)
    end = source.index(';', begin) + 1
    theory = directory / name
    theory.write_text(source[:begin] + source[end:])
    output = directory / (label + '.inferences.tcalc')
    subprocess.run([binary, '--no-results', '--lang', 'petta', 'tools/compile_module.metta',
                    output, theory, variant, '--inferences', 'Check' + variant], cwd=ROOT, check=True)
    return output


def exercise(binary, programs, directory):
    base = programs / 'dedukti.inferences.tcalc'
    patterns = programs / 'dedukti-patterns.inferences.tcalc'
    eta = programs / 'dedukti-eta.inferences.tcalc'
    strict = ['--type-lhs', 'true']
    count = 0

    def check(program, text, expect, options=(), message='', readers=('parser', 'transform')):
        nonlocal count
        path = directory / 'Scope.dk'
        path.write_text(text)
        for reader in readers:
            run = subprocess.run([binary, '--quiet', '--no-results', '--lang', 'petta',
                                  'tools/check_dedukti.metta', '--reader', reader,
                                  *options, program, path], cwd=ROOT, capture_output=True, text=True)
            actual = derived_status(path, run.stdout, run.returncode)
            if expect == 'Error':
                require(run.returncode == 3, ('program failure', run.returncode))
            require(actual == expect and message in run.stdout,
                    (text, reader, program.name, expect, run.returncode, run.stdout, run.stderr))
            count += 1

    types = 'A : Type. B : Type. a : A. b : B. '
    functions = types + 'f : A -> A. g : A -> A. h : A -> A -> A. '
    short = functions + '#ASSERT f == u:A => f u.'
    long = functions + '#ASSERT (u:A => v:A => h u v) == h.'
    for program in (base, patterns):
        check(program, short, 'Invalid')
        check(program, long, 'Invalid')
    check(eta, short, 'Accepted')
    check(eta, long, 'Accepted')
    check(eta, functions + '#ASSERT f == x:A => g x.', 'Invalid')
    check(eta, functions + '#ASSERT f == x:B => f x.', 'Invalid')
    check(eta, functions + '#ASSERT f == x:A => h x x.', 'Invalid')
    check(eta, functions + '#ASSERT h == x:A => x:A => h x x.', 'Invalid')
    check(eta, functions + '#ASSERTNOT f == x:A => f x.', 'Invalid')
    check(eta, functions + 'def k := x:A => f x. #ASSERT f == k.', 'Accepted')

    incompatible = 'incompatible pattern constraints'
    pattern = types + 'def take : A -> B. [] take b --> b.'
    check(base, pattern, 'Accepted')
    check(patterns, pattern, 'Accepted')
    check(patterns, pattern, 'Invalid', strict, incompatible)
    check(eta, pattern, 'Invalid', strict, incompatible)
    check(patterns, types + 'def take : A -> B. [] take a --> b.', 'Accepted', strict)
    check(patterns, types + 'def take : A -> B. [] take a --> a.', 'Invalid',
          strict, 'a rewrite rule')
    check(patterns, types + 'def both : A -> B -> A. [x] both x x --> x.',
          'Invalid', strict, incompatible)

    family = types + 'Fam : A -> Type. mk : x:A -> Fam x. '
    use = 'def out : (x:A -> y:A -> Fam (pair x y)) -> A. '
    use += '[] out (x => y => mk (pair x x)) --> a.'
    pair = 'pair : A -> A -> A. '
    check(patterns, family + pair + use, 'Invalid', strict, incompatible)
    check(patterns, family + pair + use.replace('pair x x', 'pair x y'), 'Accepted', strict)
    chain = ('more : x:A -> Fam (s x). def spot : x:A -> Fam x -> A. '
             '[x] spot x (more x) --> a.')
    cycle = family + 's : A -> A. ' + chain
    check(patterns, cycle, 'Invalid', strict, incompatible)
    check(patterns, family + 'def s := x:A => x. ' + chain, 'Accepted', strict)
    aliases = family + 's : A -> A. def visit : x:A -> y:A -> Fam x -> Fam y -> A. '
    check(patterns, aliases + '[x,y] visit x y (mk y) (mk (s x)) --> x.',
          'Invalid', strict, incompatible)
    check(patterns, aliases + '[x,y] visit x y (mk y) (mk x) --> x.', 'Accepted', strict)

    # A missing profile or interrupted search gives no logical verdict.
    check(patterns, cycle, 'Limit', [*strict, '--budget', '1'], readers=('parser',))
    check(base, pattern, 'Error', strict, '(NoProgram ', readers=('parser',))
    check(compile_variant(binary, directory, 'Extensional', 'Contract'),
          short, 'Invalid', readers=('parser',))
    check(compile_variant(binary, directory, 'Patterns', 'CyclicCondition'),
          cycle, 'Accepted', strict, readers=('parser',))
    # Bracket tests are separate from the optional check of the pattern's type.
    guards = ['--guards', 'checked']
    circle = 'a circular bracket'
    failure = 'an unsatisfied bracket'
    guarded = 'A : Type. a : A. b : A. g : A -> A. '
    circular = guarded + 'def U : A -> Type. def take : x:A -> U x -> U x. [x] take {x} x --> x.'
    delayed = guarded + ('def U : A -> Type. def s : U a -> A. [x] U (s x) --> A. '
                         'def take : x:A -> U x -> U x. [x] take {s x} x --> x.')
    both = guarded + 'def both : A -> A -> A -> A. [x] both x {a} {x} --> x. '
    under = guarded + ('def f : A -> (A -> A) -> A. [x] f x (y => {g x}) --> a. '
                       'def fst : A -> A -> A. [x,y] fst x y --> x. ')
    mismatched = under + '#EVAL[WHNF] (f a (y => fst a y)).'
    match = under + '#ASSERT (f a (y => fst (g a) y)) == a.'
    check(base, circular, 'Accepted')
    check(patterns, delayed, 'Accepted', ['--guards', 'conditional'])
    check(patterns, circular, 'Invalid', guards, circle)
    check(eta, delayed, 'Invalid', guards, circle)
    check(patterns, both + '#ASSERT both b a b == b.', 'Accepted', guards)
    check(patterns, both + '#EVAL both b a a.', 'Invalid', guards, failure)
    check(patterns, both + '#CHECK both b b b == b.', 'Invalid', guards, failure)
    check(patterns, both + '#EVAL[WHNF,0] (both b a a).', 'Accepted', guards)
    check(patterns, both + '#INFER (both b a a).', 'Accepted', guards)
    check(patterns, both + '#CHECK a == b.', 'Accepted', guards)
    check(patterns, mismatched, 'Accepted')
    check(patterns, mismatched, 'Invalid', guards, failure)
    check(patterns, match, 'Accepted', guards)
    check(base, match, 'Accepted')
    check(patterns, under + '#CHECK (f a (y => a)) == a.', 'Invalid', guards, failure)
    check(patterns, both + '[x] both x a a --> a. #EVAL (both b a a).', 'Accepted', guards)
    check(patterns, both + 'def k : A -> A -> A. [x] k x x --> x. #EVAL (k a b).',
          'Accepted', guards)
    check(patterns, both, 'Error', guards + guards, readers=('parser',))
    check(base, circular, 'Error', guards, '(NoProgram ', readers=('parser',))
    check(compile_variant(binary, directory, 'Patterns', 'GuardClash'),
          mismatched, 'Accepted', guards, readers=('parser',))
    check(compile_variant(binary, directory, 'Patterns', 'CircularPlace'),
          circular, 'Accepted', guards, readers=('parser',))
    # At a bare symbol the first unconditional equation already matches.
    # A later clause still has to be checked, even if it is shadowed.
    roots = ['--roots', 'first']
    one = types + 'def T : Type. [] T --> A. [] T --> B. '
    reverse = types + 'def T : Type. [] T --> B. [] T --> A. '
    alias = types + 'def T := A. [] T --> B. '
    check(base, one + 'def x : T := b.', 'Accepted', ['--roots', 'all'])
    check(patterns, one + 'def x : T := a.', 'Accepted', roots)
    check(patterns, one + 'def x : T := b.', 'Invalid', roots, 'ValueOf')
    check(eta, reverse + 'def x : T := b.', 'Accepted', roots)
    check(eta, reverse + 'def x : T := a.', 'Invalid', roots, 'ValueOf')
    check(base, alias + 'def x : T := b.', 'Invalid', roots, 'ValueOf')
    check(patterns, one + '[] T --> a.', 'Invalid', roots, 'a rewrite rule')
    check(patterns, one + '[] T --> A. #ASSERTNOT T == B.', 'Accepted', roots)
    check(base, one + '#ASSERTNOT T == B.', 'Invalid')
    check(patterns, types + 'def T : Type. [] T --> B [] T --> A. def x : T := a.',
          'Invalid', roots, 'ValueOf')
    check(patterns, types + 'def flip : A -> A. a1 : A. [] flip a --> a1. [] flip a1 --> a. '
          '#ASSERT flip a == a1. #ASSERT flip a1 == a.', 'Accepted', roots)
    check(patterns, one, 'Error', roots + roots, readers=('parser',))
    check(patterns, one, 'Error', ['--roots', 'latest'], readers=('parser',))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('programs', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        count = exercise(args.binary.resolve(strict=True), args.programs.resolve(strict=True), Path(work))
    print(f'PASS: {count} profile decisions including scoped patterns and independent source mutations')


if __name__ == '__main__':
    main()
