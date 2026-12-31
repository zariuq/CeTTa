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


def nonlinear_functions(check, base, patterns, eta):
    """Compare actual substitutions at every occurrence of a nonlinear variable."""
    types = 'U : Type. T : U -> Type. n : U. m : U. zero : T n. one : T m. '
    pick = types + '''
        Id : U -> U -> Type. refl : a:U -> Id a a.
        Empty : Type. Unit : Type. unit : Unit.
        def Is_m : U -> Type. [] Is_m m --> Unit. [] Is_m n --> Empty.
        def move : a:U -> b:U -> Id a b -> Is_m a -> Is_m b.
        [a,x] move a a (refl a) x --> x.
        def code : a:U -> T a -> U. [a] code a zero --> n. [a] code a one --> m.
        def ind : f:(T m -> U) -> Id m (f one) -> x:T m -> Id m (f x).
        [f,h] ind f h one --> h.
        thm code_m : x:T m -> Id m (code m x) :=
          x:T m => ind (y:T m => code m y) (refl m) x.
        def pick : a:U -> b:U -> (T a -> U) -> (T b -> U) -> T a -> T b -> T b.
        [a,b,F,x,d] pick a b (y => F y) (z => F z) x d --> x.
        def wrong : T m := pick n m (y:T n => n) (z:T m => n) zero one.
    '''
    invalid = pick + 'thm false : Empty := move m n (code_m wrong) unit.'
    for program in (base, patterns, eta):
        check(program, invalid, 'Invalid', message='(ValueOf "false")')
        if program != base:
            check(program, invalid, 'Invalid', ['--type-lhs', 'true', '--guards', 'checked'],
                  '(ValueOf "false")')
        check(program, pick + '''#ASSERTNOT code m wrong == n.
              #ASSERT pick n n (x:T n => n) (y:T n => n) zero zero == zero.
              thm good : Unit := move m m (code_m (pick m m (x:T m => n) (y:T m => n) one one)) unit.''',
              'Accepted')

    # Even a constant body carries the domains selected by the pattern.
    # A variable with no arguments can itself stand for nested functions.
    opened = types + '''def coe : a:U -> b:U -> (T a -> U) -> (T b -> U) -> T a -> T b.
        [a,b,F,x] coe a b (z => F z) (y => F y) x --> x. '''
    check(patterns, opened + '''#ASSERT coe n m (y:T n => n) (y:T m => n) zero
        == coe n m (y:T n => m) (y:T m => m) zero.''', 'Invalid', message='an assertion')
    bare = types + '''def coe : a:U -> b:U -> (T a -> T a -> T a) -> (T b -> T b -> T b) -> T a -> T b.
        [a,b,F,x] coe a b F F x --> x.
        def left := coe n m (y:T n => z:T n => y) (y:T m => z:T m => y) zero.
        def right := coe n m (y:T n => z:T n => z) (y:T m => z:T m => z) zero. '''
    check(patterns, bare + '#ASSERT left == right.', 'Invalid', message='an assertion')

    # Transport both the second domain and the body along the first argument.
    context = types + '''
        def alias : U -> Type. [x] alias x --> T x.
        S : U -> Type. g : x:U -> T x -> U. h : x:U -> T x -> U.
        def take : (x:U -> T x -> U) -> (x:U -> alias x -> U) -> U.
        [F] take (x => y => F x y) (a => b => F a b) --> n. '''
    check(patterns, context + '''#ASSERT take (x:U => y:T x => g x y) (a:U => b:alias a => g a b) == n.
        #ASSERTNOT take (x:U => y:T x => g x y) (a:U => b:alias a => h a b) == n.''', 'Accepted')
    check(patterns, context.replace('alias x -> U', 'S x -> U') +
          '#ASSERT take (x:U => y:T x => n) (a:U => b:S a => n) == n.',
          'Invalid', message='an assertion')

    # A domain in the checked pattern can be independent although an
    # actual annotation needs reduction to discard the skipped binder.
    check(patterns, types + '''
          def P : U -> U -> Type. [k,x] P k x --> T x.
          def take : (x:U -> T x -> U) -> (U -> z:U -> T z -> U) -> U.
          [F] take (x => y => F x y) (k => z => w => F z w) --> n.
          #ASSERT take (x:U => y:T x => n) (k:U => z:U => w:P k z => n) == n.''', 'Accepted')

    # If the checked domain itself depends on the omitted x, there is
    # no independent type for F at this place. The bodies still have to agree.
    family = types + 'D : a:U -> T a -> Type. '
    omitted = family + '''def both : a:U -> b:U ->
        (x:T a -> D a x -> U) -> (x:T b -> D b x -> U) -> T b -> T b -> T b.
        [a,b,F,x,d] both a b (i => y => F y) (j => z => F z) x d --> x.
        #ASSERT both m m (x:T m => y:D m x => n) (x:T m => y:D m x => '''
    check(patterns, omitted + 'n) one one == one.', 'Accepted')
    check(patterns, omitted + 'm) one one == one.', 'Invalid', message='an assertion')
    returning = family + '''def give : (x:T n -> D n x -> U) -> (T n -> U) -> T n -> U.
        [F] give (x => y => F y) (z => F z) --> F.
        #ASSERT give (x:T n => y:D n x => n) (z:T n => '''
    check(base, returning + 'n) zero == n.', 'Accepted')
    check(base, returning + 'm) zero == n.', 'Invalid', message='an assertion')

    # A result depending on the omitted q also leaves Has inside Each,
    # even with closed argument domains. At n the result computes to U.
    result_family = types + 'def R : U -> U -> Type. [q] R n q --> U. [q] R m q --> U. '
    codomain = result_family + '''A : Type. B : Type.
        def test : a:U -> (q:U -> A -> R a q) -> (q:U -> B -> R a q) -> U.
        [a,F] test a (q => x => F x) (q => y => F y) --> n.
        #ASSERT test n (q:U => x:A => m) (q:U => y:B => '''
    check(base, codomain + 'm) == n.', 'Accepted')
    check(base, codomain + 'n) == n.', 'Invalid', message='an assertion')

    # The checked occurrence order also includes anonymous and guarded places.
    guarded = types + '''def test : (U -> U) -> U -> U -> (U -> U) -> U.
        [F : U -> U] test (x => F x) _ {n} (y => F y) --> n.
        #ASSERT test (x:U => x) m n (y:U => '''
    check(patterns, guarded + 'y) == n.', 'Accepted', ['--guards', 'checked'])
    check(patterns, guarded + 'm) == n.', 'Invalid', ['--guards', 'checked'], 'an assertion')

    # Reordering arguments changes which domain corresponds to each position.
    swapped = types + '''
        p : T n -> T m -> U.
        def take : a:U -> b:U -> (T n -> T m -> U) -> (T a -> T b -> U) -> U.
        [a,b,F] take a b (x => y => F x y) (r => s => F s r) --> n. '''
    check(base, swapped + '#ASSERT take m n (x:T n => y:T m => p x y) (r:T m => s:T n => p s r) == n.',
          'Accepted')
    check(base, swapped + '#ASSERT take n m (x:T n => y:T m => n) (r:T n => s:T m => n) == n.',
          'Invalid', message='an assertion')

    # A known part of an associative sum reuses the first capture directly.
    for symbol in ('defac plus [U].', 'e : U. defacu plus [U, e].'):
        summed = types + symbol + '''
            def take : a:U -> (T n -> U) -> (T a -> U) -> U.
            [a,F] take a (x => F x) (y => plus (F y) m) --> n. '''
        check(base, summed + '#ASSERT take n (x:T n => n) (y:T n => plus m n) == n.', 'Accepted')
        check(base, summed + '#ASSERT take m (x:T n => n) (y:T m => plus m n) == n.',
              'Invalid', message='an assertion')

    # Compare the two independently typed occurrences, including when
    # the first capture was under an omitted dependency. Traversal order
    # changes when one or both of the typed occurrences are in sums.
    for dependent, left, right in ((None, True, True), ('domain', False, False),
                                   ('domain', True, False), ('domain', False, True), ('domain', True, True),
                                   ('result', False, False), ('result', True, True)):
        if dependent == 'result':
            prefix, domain = result_family, '(q:U -> T n -> R a q) -> '
        else:
            prefix, domain = family, '(q:T a -> D a q -> U) -> ' if dependent else ''
        if left or right:
            prefix += 'defac plus [U]. '
        first = '(q => t => F t) ' if dependent else ''
        lhs = 'plus (F v) n' if left else 'F v'
        rhs = 'plus (F w) n' if right else 'F w'
        rule = prefix + f'''def choose : a:U -> b:U -> {domain}(T a -> U) -> (T b -> U) -> T a -> T b -> T b.
            [a,b,F,x,d] choose a b {first}(v => {lhs}) (w => {rhs}) x d --> x. '''

        def call(a, x, body):
            preceding = f'(q:T {a} => t:D {a} q => {body}) ' if dependent else ''
            if dependent == 'result':
                preceding = f'(q:U => t:T n => {body}) '
            f = f'plus {body} n' if left else body
            g = f'plus n {body}' if right else body
            return f'choose {a} m {preceding}(i:T {a} => {f}) (j:T m => {g}) {x} one'

        check(patterns, rule + f'#ASSERT {call("m", "one", "m")} == one.', 'Accepted')
        check(patterns, rule + f'#ASSERT {call("n", "zero", "m")} == {call("n", "zero", "n")}.',
              'Invalid', message='an assertion')

    # A partial application supplies the earlier argument to the remaining domain.
    partial = types + '''g : x:U -> T x -> U.
        def take : (U -> x:U -> T x -> U) -> T n -> U.
        [F] take (z => x => y => F x y) --> F n.
        def result := take (z:U => x:U => y:T x => g x y) zero. '''
    check(base, partial + '#ASSERT result == g n zero.', 'Accepted')
    check(base, partial + '#ASSERT result == n.', 'Invalid', message='an assertion')

    # Sum matching can use the projected function inside a bracket or return it.
    common = 'A : Type. B : Type. a : A. b : A. g : A -> A. h : A -> A. '
    bracket = common + '''defac plus [A -> A].
        def take : (B -> A -> A) -> (A -> A) -> A.
        [F] take (y => x => F x) (plus {F} g) --> a. '''
    check(base, bracket + '#ASSERT take (y:B => x:A => h x) (plus g (w:A => h w)) == a.', 'Accepted')
    check(base, bracket + '#ASSERT take (y:B => x:A => h x) (plus g g) == a.',
          'Invalid', message='an assertion')
    result = common + '''defac plus [A].
        def take : (B -> A -> A) -> A -> A.
        [F] take (y => x => plus (F x) a) --> F.
        def result := take (y:B => x:A => plus (g x) a) b. '''
    check(base, result + '#ASSERT result == g b.', 'Accepted')
    check(base, result + '#ASSERT result == g a.', 'Invalid', message='an assertion')
    repeated = common + '''defac plus [A].
        def take : (A -> A -> A) -> (A -> A -> A) -> A.
        [F] take (x => y => F x y) (u => v => plus '''
    check(base, repeated + '(F u v) a) --> a.', 'Accepted')
    check(base, repeated + '(F u u) a) --> a.', 'Invalid', message='different bound variables')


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

    nonlinear_functions(check, base, patterns, eta)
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
    alias = functions + 'def k := y:A => x:A => f x. '
    check(eta, alias + '#ASSERT k a == f.', 'Accepted')
    check(eta, alias + '#ASSERT f == k a.', 'Accepted')
    check(eta, alias + '#ASSERT k a == g.', 'Invalid')
    check(eta, functions + '#ASSERT f == (u:A => v:A => x:A => f x) a a.', 'Accepted')
    check(eta, functions + 'def k := u:A => v:A => v. #ASSERT f == x:A => k a (f x).', 'Accepted')
    check(eta, functions + 'def k := u:A => v:A => v. #ASSERT g == x:A => k a (f x).', 'Invalid')

    # The inferred equation X x = Y x supplies a solution for X with
    # one argument. Applying it to bare X would change the verdict.
    dependent = ('N : Type. A : Type. T : A -> Type. P : (N -> A) -> Type. '
                 'p : f : (N -> A) -> P f. '
                 'g : (x : N) -> f : (N -> A) -> T (f x). '
                 'def h : f : (N -> A) -> (x : N -> T (f x)) -> P f. ')
    expanded = dependent + '[X,Y] h (y => Y y) (x => g x X) --> p '
    plain = dependent + '[X,Y] h Y (x => g x X) --> p '
    for program in (base, patterns, eta):
        check(program, expanded + 'X.', 'Invalid', message='a rewrite rule')
    check(eta, expanded + 'Y.', 'Accepted')
    check(eta, expanded + '(x:N => X x).', 'Accepted')
    check(eta, plain + '(x:N => X x).', 'Accepted')
    check(eta, plain + 'X.', 'Invalid', message='a rewrite rule')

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
        check(program, wrong, 'Invalid', message='an assertion')

    # Congruence checks the small argument without expanding the shared
    # function. If that path does not succeed, the function may erase it.
    bounded = ['--budget', '30000']
    lifted = powers + 'def id := x:A => x. '
    erase = ('A : Type. a : A. b : A. s : A -> A. def erase := x:A => a. '
             'def loop : A -> A. [x] loop x --> loop (s x). ')
    for program in (base, eta):
        check(program, lifted + '#ASSERT p (id a) == p a.', 'Accepted', bounded)
        check(program, lifted + '#ASSERTNOT p (id a) == p a.', 'Invalid', bounded)
        check(program, erase + '#ASSERT erase (loop a) == erase b.', 'Accepted', bounded)
        check(program, erase + '#ASSERTNOT erase a == erase b.', 'Invalid', bounded)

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

    # The same cycle a = f b d, b = f a c arises with and without
    # dependent arguments. Even without --type-lhs the result needs a type.
    for domain in ('A', 'B a'):
        mutual = ('A : Type. B : A -> Type. '
                  f'f : a:A -> {domain} -> A. cons : a:A -> b:{domain} -> B (f a b). '
                  'def calc : a:A -> b:A -> B a -> B b -> Type. '
                  '[a,b,c,d] calc a b (cons b d) (cons a c) --> ')
        check(patterns, mutual + 'A.', 'Accepted')
        check(patterns, mutual + 'f.', 'Invalid', message='a rewrite rule')
        check(patterns, mutual + 'A.', 'Invalid', strict, incompatible)

    # The constraints give X = g Y, f X = g Z and f (f X) = g U.
    # Each use of f (g x) --> x exposes the next substitution.
    nested = ('A : Type. def f : A -> A. def g : A -> A. [x] f (g x) --> x. '
              'T : A -> Type. t : x:A -> T x. '
              'def test : X:A -> T X -> T (f (f X)) -> T (f X) -> T X. '
              '[X,Y,Z,U] test X (t (g Y)) (t (g U)) (t (g Z)) --> t ')
    for program in (patterns, eta):
        check(program, nested + '(g (g (g U))).', 'Accepted')
        check(program, nested + '(g (g U)).', 'Invalid', message='a rewrite rule')

    # A missing profile or interrupted search gives no logical verdict.
    check(patterns, cycle, 'Limit', [*strict, '--budget', '1'], readers=('parser',))
    check(base, pattern, 'Error', strict, '(NoProgram ', readers=('parser',))
    check(compile_variant(binary, directory, 'Extensional', 'Contract'),
          short, 'Invalid', readers=('parser',))
    check(compile_variant(binary, directory, 'Extensional', 'EtaAssigned'),
          plain + '(x:N => X x).', 'Invalid', readers=('parser',))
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
    # A missing dependency cannot discharge the request. Supplying the
    # module lets both readers check the statement against its contents.
    module = directory / 'Inputs.dk'
    uses = 'a : Inputs.T.'
    check(base, uses, 'NotRead', message='(NoFile "Inputs")')
    module.write_text('T : Type.')
    check(base, uses, 'Accepted')
    module.write_text('U : Type. T : U.')
    check(base, uses, 'Invalid')
    # An explicit require makes the imported names visible from that
    # entry onward. Dependencies of the imported module are visible too.
    explicit = ['--explicit-import', 'true']
    unavailable = '(NotRequired "Inputs")'
    module.write_text('T : Type.')
    check(patterns, uses, 'Accepted', ['--explicit-import', 'false'])
    check(patterns, uses, 'Invalid', explicit, unavailable)
    check(patterns, uses + ' require Inputs.', 'Invalid', explicit, unavailable)
    check(patterns, 'require {|Inputs|}. ' + uses, 'Accepted', explicit)
    check(patterns, '#REQUIRE Inputs. require Inputs. ' + uses, 'Accepted', explicit)
    check(patterns, 'T : Type. a : Scope.T.', 'Accepted', explicit)
    check(patterns, 'require Missing.', 'NotRead', explicit, '(NoFile "Missing")')
    check(patterns, '#ASSERTNOT Missing.T : Type.', 'NotRead', message='(NoFile "Missing")')
    check(patterns, '#ASSERTNOT Inputs.T : Type.', 'Invalid', explicit, unavailable)
    check(patterns, 'require Inputs. x : Inputs.Wrong.', 'Invalid', explicit, '(Unknown "Wrong")')
    check(base, '#GDT Unknown.', 'Invalid', message='(Unknown "Unknown")')
    check(base, 'T : Type. #GDT T.', 'Accepted')
    check(base, '#GDT Inputs.T.', 'Accepted')
    check(base, '#GDT Inputs.T.', 'Invalid', explicit, unavailable)
    check(base, '#GDT Missing.T.', 'NotRead', message='(NoFile "Missing")')
    (directory / 'Hidden.dk').write_text('private T : Type.')
    check(base, 'require Hidden. #GDT Hidden.T.', 'Accepted', explicit)
    check(base, 'require Hidden. #GDT Hidden.T. a : Hidden.T.', 'Invalid', explicit, '(Private "T")')
    (directory / 'More.dk').write_text('require Inputs. b : Inputs.T.')
    check(eta, 'require More. ' + uses, 'Accepted', explicit)
    (directory / 'Other.dk').write_text('b : Inputs.T.')
    check(patterns, 'require Inputs. require Other.', 'Invalid', explicit,
          '(Invalid "Other" 0 (NotRequired "Inputs"))')
    module.write_text('T : Type. a : Unknown.')
    check(base, 'require Inputs.', 'Invalid', message='(Invalid "Inputs" 1 (Unknown "Unknown"))')
    check(base, uses, 'Invalid', explicit, unavailable)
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
