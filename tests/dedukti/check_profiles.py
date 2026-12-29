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
    output = directory / (label + '.tcalc')
    subprocess.run([binary, '--no-results', '--lang', 'petta', 'tools/compile_module.metta',
                    output, theory, variant, 'Check' + variant], cwd=ROOT, check=True)
    return output


def exercise(binary, programs, directory):
    base = programs / 'dedukti.tcalc'
    patterns = programs / 'dedukti-patterns.tcalc'
    eta = programs / 'dedukti-eta.tcalc'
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
        check(program, short, 'Refused')
        check(program, long, 'Refused')
    check(eta, short, 'Accepted')
    check(eta, long, 'Accepted')
    check(eta, functions + '#ASSERT f == x:A => g x.', 'Refused')
    check(eta, functions + '#ASSERT f == x:B => f x.', 'Refused')
    check(eta, functions + '#ASSERT f == x:A => h x x.', 'Refused')
    check(eta, functions + '#ASSERT h == x:A => x:A => h x x.', 'Refused')
    check(eta, functions + '#ASSERTNOT f == x:A => f x.', 'Refused')
    check(eta, functions + 'def k := x:A => f x. #ASSERT f == k.', 'Accepted')
    alias = functions + 'def k := y:A => x:A => f x. '
    check(eta, alias + '#ASSERT k a == f.', 'Accepted')
    check(eta, alias + '#ASSERT f == k a.', 'Accepted')
    check(eta, alias + '#ASSERT k a == g.', 'Refused')
    check(eta, functions + '#ASSERT f == (u:A => v:A => x:A => f x) a a.', 'Accepted')
    check(eta, functions + 'def k := u:A => v:A => v. #ASSERT f == x:A => k a (f x).', 'Accepted')
    check(eta, functions + 'def k := u:A => v:A => v. #ASSERT g == x:A => k a (f x).', 'Refused')

    # The inferred equation X x = Y x supplies a solution for X with
    # one argument. Applying it to bare X would change the verdict.
    dependent = ('N : Type. A : Type. T : A -> Type. P : (N -> A) -> Type. '
                 'p : f : (N -> A) -> P f. '
                 'g : (x : N) -> f : (N -> A) -> T (f x). '
                 'def h : f : (N -> A) -> (x : N -> T (f x)) -> P f. ')
    expanded = dependent + '[X,Y] h (y => Y y) (x => g x X) --> p '
    plain = dependent + '[X,Y] h Y (x => g x X) --> p '
    for program in (base, patterns, eta):
        check(program, expanded + 'X.', 'Refused', message='a rewrite rule')
    check(eta, expanded + 'Y.', 'Accepted')
    check(eta, expanded + '(x:N => X x).', 'Accepted')
    check(eta, plain + '(x:N => X x).', 'Accepted')
    check(eta, plain + 'X.', 'Refused', message='a rewrite rule')

    # 1,024 iterations versus 1,025. A small exhaustive search leaves
    # this open. The ordinary command must reach a logical decision.
    numeral = 'f'
    for _ in range(10):
        numeral = f'(twice {numeral})'
    powers = ('A : Type. a : A. f : A -> A. '
              'def twice := g:(A -> A) => x:A => g (g x). '
              f'def p := {numeral}. ')
    wrong = powers + '#ASSERT p a == f (p a).'
    for program in (base, patterns):
        check(program, powers + '#ASSERT p (f a) == f (p a).', 'Accepted')
        check(program, wrong, 'Undecided', ['--retry-budget', '100000'])
        check(program, wrong, 'Refused', message='an assertion')

    # Congruence checks the small argument without expanding the shared
    # function. If that path does not succeed, the function may erase it.
    bounded = ['--budget', '30000']
    lifted = powers + 'def id := x:A => x. '
    erase = ('A : Type. a : A. b : A. s : A -> A. def erase := x:A => a. '
             'def loop : A -> A. [x] loop x --> loop (s x). ')
    for program in (base, eta):
        check(program, lifted + '#ASSERT p (id a) == p a.', 'Accepted', bounded)
        check(program, lifted + '#ASSERTNOT p (id a) == p a.', 'Refused', bounded)
        check(program, erase + '#ASSERT erase (loop a) == erase b.', 'Accepted', bounded)
        check(program, erase + '#ASSERTNOT erase a == erase b.', 'Refused', bounded)

    incompatible = 'incompatible pattern constraints'
    pattern = types + 'def take : A -> B. [] take b --> b.'
    check(base, pattern, 'Accepted')
    check(patterns, pattern, 'Accepted')
    check(patterns, pattern, 'Refused', strict, incompatible)
    check(eta, pattern, 'Refused', strict, incompatible)
    check(patterns, types + 'def take : A -> B. [] take a --> b.', 'Accepted', strict)
    check(patterns, types + 'def take : A -> B. [] take a --> a.', 'Refused',
          strict, 'a rewrite rule')
    check(patterns, types + 'def both : A -> B -> A. [x] both x x --> x.',
          'Refused', strict, incompatible)

    family = types + 'Fam : A -> Type. mk : x:A -> Fam x. '
    use = 'def out : (x:A -> y:A -> Fam (pair x y)) -> A. '
    use += '[] out (x => y => mk (pair x x)) --> a.'
    pair = 'pair : A -> A -> A. '
    check(patterns, family + pair + use, 'Refused', strict, incompatible)
    check(patterns, family + pair + use.replace('pair x x', 'pair x y'), 'Accepted', strict)
    chain = ('more : x:A -> Fam (s x). def spot : x:A -> Fam x -> A. '
             '[x] spot x (more x) --> a.')
    cycle = family + 's : A -> A. ' + chain
    check(patterns, cycle, 'Refused', strict, incompatible)
    check(patterns, family + 'def s := x:A => x. ' + chain, 'Accepted', strict)
    aliases = family + 's : A -> A. def visit : x:A -> y:A -> Fam x -> Fam y -> A. '
    check(patterns, aliases + '[x,y] visit x y (mk y) (mk (s x)) --> x.',
          'Refused', strict, incompatible)
    check(patterns, aliases + '[x,y] visit x y (mk y) (mk x) --> x.', 'Accepted', strict)

    # The same cycle a = f b d, b = f a c arises with and without
    # dependent arguments. Even without --type-lhs the result needs a type.
    for domain in ('A', 'B a'):
        mutual = ('A : Type. B : A -> Type. '
                  f'f : a:A -> {domain} -> A. cons : a:A -> b:{domain} -> B (f a b). '
                  'def calc : a:A -> b:A -> B a -> B b -> Type. '
                  '[a,b,c,d] calc a b (cons b d) (cons a c) --> ')
        check(patterns, mutual + 'A.', 'Accepted')
        check(patterns, mutual + 'f.', 'Refused', message='a rewrite rule')
        check(patterns, mutual + 'A.', 'Refused', strict, incompatible)

    # The constraints give X = g Y, f X = g Z and f (f X) = g U.
    # Each use of f (g x) --> x exposes the next substitution.
    nested = ('A : Type. def f : A -> A. def g : A -> A. [x] f (g x) --> x. '
              'T : A -> Type. t : x:A -> T x. '
              'def test : X:A -> T X -> T (f (f X)) -> T (f X) -> T X. '
              '[X,Y,Z,U] test X (t (g Y)) (t (g U)) (t (g Z)) --> t ')
    for program in (patterns, eta):
        check(program, nested + '(g (g (g U))).', 'Accepted')
        check(program, nested + '(g (g U)).', 'Refused', message='a rewrite rule')

    # A missing profile or interrupted search gives no logical verdict.
    check(patterns, cycle, 'Limit', [*strict, '--budget', '1'], readers=('parser',))
    check(base, pattern, 'Error', strict, '(NoProgram ', readers=('parser',))
    check(compile_variant(binary, directory, 'Extensional', 'Contract'),
          short, 'Refused', readers=('parser',))
    check(compile_variant(binary, directory, 'Extensional', 'EtaAssigned'),
          plain + '(x:N => X x).', 'Refused', readers=('parser',))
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
    check(patterns, circular, 'Refused', guards, circle)
    check(eta, delayed, 'Refused', guards, circle)
    check(patterns, both + '#ASSERT both b a b == b.', 'Accepted', guards)
    check(patterns, both + '#EVAL both b a a.', 'Refused', guards, failure)
    check(patterns, both + '#CHECK both b b b == b.', 'Refused', guards, failure)
    check(patterns, both + '#EVAL[WHNF,0] (both b a a).', 'Accepted', guards)
    check(patterns, both + '#INFER (both b a a).', 'Accepted', guards)
    check(patterns, both + '#CHECK a == b.', 'Accepted', guards)
    check(patterns, mismatched, 'Accepted')
    check(patterns, mismatched, 'Refused', guards, failure)
    check(patterns, match, 'Accepted', guards)
    check(base, match, 'Accepted')
    check(patterns, under + '#CHECK (f a (y => a)) == a.', 'Refused', guards, failure)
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
    check(patterns, one + 'def x : T := b.', 'Refused', roots, 'ValueOf')
    check(eta, reverse + 'def x : T := b.', 'Accepted', roots)
    check(eta, reverse + 'def x : T := a.', 'Refused', roots, 'ValueOf')
    check(base, alias + 'def x : T := b.', 'Refused', roots, 'ValueOf')
    check(patterns, one + '[] T --> a.', 'Refused', roots, 'a rewrite rule')
    check(patterns, one + '[] T --> A. #ASSERTNOT T == B.', 'Accepted', roots)
    check(base, one + '#ASSERTNOT T == B.', 'Refused')
    check(patterns, types + 'def T : Type. [] T --> B [] T --> A. def x : T := a.',
          'Refused', roots, 'ValueOf')
    check(patterns, types + 'def flip : A -> A. a1 : A. [] flip a --> a1. [] flip a1 --> a. '
          '#ASSERT flip a == a1. #ASSERT flip a1 == a.', 'Accepted', roots)
    check(patterns, one, 'Error', roots + roots, readers=('parser',))
    check(patterns, one, 'Error', ['--roots', 'latest'], readers=('parser',))
    # A missing dependency cannot discharge the request. Supplying the
    # module lets both readers check the statement against its contents.
    module = directory / 'Inputs.dk'
    uses = 'a : Inputs.T.'
    check(base, uses, 'NotRead', message='(NoFile "Inputs")')
    module.write_text('T : Type.')
    check(base, uses, 'Accepted')
    module.write_text('U : Type. T : U.')
    check(base, uses, 'Refused')
    # An explicit require makes the imported names visible from that
    # entry onward. Dependencies of the imported module are visible too.
    explicit = ['--explicit-import', 'true']
    unavailable = '(NotRequired "Inputs")'
    module.write_text('T : Type.')
    check(patterns, uses, 'Accepted', ['--explicit-import', 'false'])
    check(patterns, uses, 'Refused', explicit, unavailable)
    check(patterns, uses + ' require Inputs.', 'Refused', explicit, unavailable)
    check(patterns, 'require {|Inputs|}. ' + uses, 'Accepted', explicit)
    check(patterns, '#REQUIRE Inputs. require Inputs. ' + uses, 'Accepted', explicit)
    check(patterns, 'T : Type. a : Scope.T.', 'Accepted', explicit)
    check(patterns, 'require Missing.', 'NotRead', explicit, '(NoFile "Missing")')
    check(patterns, '#ASSERTNOT Missing.T : Type.', 'NotRead', message='(NoFile "Missing")')
    check(patterns, '#ASSERTNOT Inputs.T : Type.', 'Refused', explicit, unavailable)
    check(patterns, 'require Inputs. x : Inputs.Wrong.', 'Refused', explicit, '(Unknown "Wrong")')
    check(base, '#GDT Unknown.', 'Refused', message='(Unknown "Unknown")')
    check(base, 'T : Type. #GDT T.', 'Accepted')
    check(base, '#GDT Inputs.T.', 'Accepted')
    check(base, '#GDT Inputs.T.', 'Refused', explicit, unavailable)
    check(base, '#GDT Missing.T.', 'NotRead', message='(NoFile "Missing")')
    (directory / 'Hidden.dk').write_text('private T : Type.')
    check(base, 'require Hidden. #GDT Hidden.T.', 'Accepted', explicit)
    check(base, 'require Hidden. #GDT Hidden.T. a : Hidden.T.', 'Refused', explicit, '(Private "T")')
    (directory / 'More.dk').write_text('require Inputs. b : Inputs.T.')
    check(eta, 'require More. ' + uses, 'Accepted', explicit)
    (directory / 'Other.dk').write_text('b : Inputs.T.')
    check(patterns, 'require Inputs. require Other.', 'Refused', explicit,
          '(Refused "Other" 0 (NotRequired "Inputs"))')
    module.write_text('T : Type. a : Unknown.')
    check(base, 'require Inputs.', 'Refused', message='(Refused "Inputs" 1 (Unknown "Unknown"))')
    check(base, uses, 'Refused', explicit, unavailable)
    check(base, uses, 'Error', explicit + explicit, readers=('parser',))
    check(base, uses, 'Error', ['--explicit-import', 'other'], readers=('parser',))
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
