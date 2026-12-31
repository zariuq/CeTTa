#!/usr/bin/env python3
"""check_kernel.py PROGRAM [CETTA CHECKERS]

The verdicts of Dedukti's kernel (PROGRAM is cetta-proofs) on small theories, each with one thing
that is right or wrong. With CETTA and the folder of the compiled definitions (runtime/checkers) the
checkers that are computed from the definition have to give the same verdicts."""
import os
import re
import subprocess
import sys
import tempfile

ACCEPTED, REFUSED, UNKNOWN, UNREAD, USAGE = 0, 1, 2, 3, 64

TYPES = 'A : Type. B : Type. a : A. a2 : A. b : B. f : A -> A. g : A -> B. h : A -> A -> A. P : A -> Type. p : P a. '
NAT = '''N : Type. 0 : N. S : N -> N.
def plus : N -> N -> N.
[n] plus 0 n --> n
[m, n] plus (S m) n --> S (plus m n).
'''
VEC = NAT + '''Vec : N -> Type. nil : Vec 0. cons : n : N -> N -> Vec n -> Vec (S n).
def append : m : N -> n : N -> Vec m -> Vec n -> Vec (plus m n).
'''
CODES = '''U : Type. T : U -> Type. n : U. m : U. zero : T n. one : T m.
'''
# Whether the functions F and G are one says that two types are equal only if both are functions of one type.
PICK = CODES + '''def pick : a : U -> b : U -> (T a -> U) -> (T b -> U) -> T a -> T b -> T b.
[a, b, F, x, d] pick a b (y => F y) (y => F y) x d --> x.
'''
PICK_SUM = CODES + '''defac o [U]. def pick : a : U -> b : U -> (T a -> U) -> (T b -> U) -> T a -> T b -> T b.
[a, b, F, x, d] pick a b (y => o (F y) n) (y => o (F y) n) x d --> x.
'''
# The type of y depends on x, and F has only y.
PAIRS = CODES + '''D : a : U -> T a -> Type.
def both : a : U -> b : U -> (x : T a -> D a x -> U) -> (x : T b -> D b x -> U) -> T b -> T b -> T b.
[a, b, F, x, d] both a b (x => y => F y) (x => y => F y) x d --> x.
'''
# In the first place F has a variable whose type depends on another one. The other two are parts of sums.
THREE = CODES + '''D : a : U -> T a -> Type. defac o [U].
def three : a : U -> b : U -> (x : T a -> D a x -> U) -> (T a -> U) -> (T b -> U) -> T a -> T b -> T b.
[a, b, F, x, d] three a b (z => y => o (F y) n) (y => o (F y) n) (y => o (F y) n) x d --> x.
'''
HIGHER = '''N : Type. A : Type. T : A -> Type. P : (N -> A) -> Type. p : f : (N -> A) -> P f.
g : x : N -> f : (N -> A) -> T (f x).
def h : f : (N -> A) -> (x : N -> T (f x)) -> P f.
'''
SUM = 'T : Type. a : T. b : T. c : T. z : T. s : T -> T. defac o [T]. defacu u [T, z]. '
DOUBLE = 'A : Type. a : A. pair : A -> A -> A. '


def deep(name, start, levels):
    """A definition for each level, twice as large as the one before."""
    out = [f'def {name}0 := {start}.']
    out += [f'def {name}{i} := pair {name}{i-1} {name}{i-1}.' for i in range(1, levels + 1)]
    return '\n'.join(out) + '\n'


SUMS = 'S : Type. defac p [S]. '


def under_binders(n, result):
    """A rule whose variable stands under N binders, and is applied to all of them."""
    names, places = [f'x{i}' for i in range(n)], ' -> '.join(['A'] * n)
    return TYPES + f'''def at_a : ({places} -> A) -> {result}.
[F] at_a ({' => '.join(names)} => F {' '.join(names)}) --> F {' '.join(['a'] * n)}.
'''


def many_ways(n):
    """A sum of N terms that each compute to 0 and to 1. One way of all leads to N."""
    ones, total = 'c', '(S 0)'
    for _ in range(n - 1):
        ones, total = f'(plus c {ones})', f'(S {total})'
    return NAT + f'def c : N. [] c --> 0. [] c --> S 0. #ASSERT {ones} == {total}.'


def constants(n):
    return SUMS + ' '.join(f'k{i} : S.' for i in range(n)) + ' '


def total(parts):
    return parts[0] if len(parts) == 1 else f'(p {parts[0]} {total(parts[1:])})'


# c can become 0, 1, 2 and 3, and d and e can become 0 and 1
SEVERAL = '''N : Type. 0 : N. S : N -> N. T : Type. t : N -> N -> N -> T.
def c : N. [] c --> 0. [] c --> S 0. [] c --> S (S 0). [] c --> S (S (S 0)).
def d : N. [] d --> 0. [] d --> S 0. def e : N. [] e --> 0. [] e --> S 0. '''


CASES = [
    # no number of binders or of ways is too large
    ('a rule under 40 binders', under_binders(40, 'A') + f'c : {" -> ".join(["A"] * 40)} -> A. #ASSERT at_a '
     f'({" => ".join(f"x{i}" for i in range(40))} => c {" ".join(f"x{i}" for i in reversed(range(40)))}) == c {" ".join(["a"] * 40)}.',
     ACCEPTED),
    ('a rule under 40 binders that does not keep types', under_binders(40, 'B'), REFUSED),
    ('one way of a million', many_ways(20), ACCEPTED),
    ('none of a million ways', many_ways(20).replace('#ASSERT', '#ASSERTNOT'), REFUSED),
    ('seventy parts of a sum', constants(70) + f'def f : S -> S. [] f {total([f"k{i}" for i in range(70)])} --> k0. '
     f'#ASSERT f {total([f"k{i}" for i in reversed(range(70))])} == k0.', ACCEPTED),

    # several results at several places
    ('the first place has more results', SEVERAL + '#ASSERT t c d e == t (S (S (S 0))) 0 (S 0).', ACCEPTED),
    ('the second place has more results', SEVERAL + '#ASSERT t d c e == t 0 (S (S (S 0))) (S 0).', ACCEPTED),
    ('the last place has more results', SEVERAL + '#ASSERT t d e c == t (S 0) 0 (S (S (S 0))).', ACCEPTED),
    ('one place has no such result', SEVERAL + '#ASSERT t c d d == t (S (S (S 0))) (S (S 0)) 0.', REFUSED),
    ('each part needs its own partner', SUMS + '''g : S -> S. a : S. b : S. def c : S. [] c --> a. [] c --> b.
#ASSERT p (g c) (g a) == p (g c) (g b). #ASSERT p (g a) (g c) == p (g b) (g c). #ASSERT p (g c) (g c) == p (g a) (g b).''', ACCEPTED),
    ('two parts for one partner', SUMS + '''g : S -> S. a : S. b : S. def c : S. [] c --> a. [] c --> b.
#ASSERT p (g c) (g b) == p (g a) (g a).''', REFUSED),

    # types
    ('an identity', TYPES + 'def id : A -> A := x => x. #ASSERT id a == a.', ACCEPTED),
    ('an argument of another type', TYPES + 'def c := f b.', REFUSED),
    ('a value of another type', TYPES + 'def c : A := b.', REFUSED),
    ('an argument for something that is no function', TYPES + 'def c := a a.', REFUSED),
    ('a function without the type of its argument', TYPES + 'def id := x => x.', REFUSED),
    ('two of one type are not the same', TYPES + 'q : P a2 -> B. def c := q p.', REFUSED),
    ('the first of two variables', TYPES + 'def k : x : A -> y : A -> P x -> P x := x => y => q => q.', ACCEPTED),
    ('the other of two variables', TYPES + 'def k : x : A -> y : A -> P x -> P y := x => y => q => q.', REFUSED),
    ('an inner name hides an outer one', TYPES + 'def k : x : A -> x : A -> P x -> P x := y => x => q => q.', ACCEPTED),
    ('a kind has no name', TYPES + 'def K := A -> Type.', REFUSED),
    ('a type of kinds', TYPES + 'def K : Type := Type.', REFUSED),
    ('a name twice', TYPES + 'a : B.', REFUSED),
    ('an unknown name', TYPES + 'def c := d.', REFUSED),
    ('what a definition stands for', TYPES + 'def c := a. #ASSERT f c == f a.', ACCEPTED),
    ('a theorem keeps its proof for itself', TYPES + 'thm c : A := a. #ASSERTNOT c == a.', ACCEPTED),
    ('a wrong theorem', TYPES + 'thm c : B := a.', REFUSED),
    ('a check does not decide', TYPES + '#CHECK a : B. #CHECKNOT a : A.', ACCEPTED),
    ('parameters', TYPES + 'def k (x : A) (y : A) : A := h y x. #ASSERT k a a2 == h a2 a.', ACCEPTED),
    # rules
    ('a sum of numbers', NAT + '#ASSERT plus (S (S 0)) (S 0) == S (S (S 0)).', ACCEPTED),
    ('a wrong sum', NAT + '#ASSERT plus (S 0) (S 0) == S 0.', REFUSED),
    ('the contrary of a right sum', NAT + '#ASSERTNOT plus (S 0) 0 == S 0.', REFUSED),
    ('types that compute', VEC + '[n, v] append _ n nil v --> v\n'
     '[m, n, x, v, w] append _ n (cons m x v) w --> cons (plus m n) x (append m n v w).\n'
     '#ASSERT append (S 0) 0 (cons 0 0 nil) nil == cons 0 0 nil.', ACCEPTED),
    ('the wrong length', VEC + '[m, n, x, v, w] append _ n (cons m x v) w --> cons m x (append m n v w).', REFUSED),
    ('a right side of another type', TYPES + 'def k : A -> A. [x] k x --> g x.', REFUSED),
    ('a variable that is not on the left', TYPES + 'def k : A -> A. [x, y] k x --> y.', REFUSED),
    ('a rule for a constant that does not compute', TYPES + '[x] f x --> x.', REFUSED),
    ('a pattern with an argument too many', TYPES + 'def k : A -> A. [x] k (f x x) --> x.', REFUSED),
    ('below a binder', NAT + 'def at : (N -> N) -> N. [F] at (x => S (F x)) --> F 0. #ASSERT at (x => S (S x)) == S 0.', ACCEPTED),
    ('a constant function', NAT + 'def at : (N -> N) -> N. [y] at (x => y) --> y. #ASSERT at (x => 0) == 0. '
     '#ASSERTNOT at (x => S x) == 0. #ASSERTNOT at (x => x) == 0.', ACCEPTED),
    ('one of two bound variables', NAT + 'def at : (N -> N -> N) -> N. [F] at (x => y => F y) --> F 0. '
     '#ASSERT at (x => y => S y) == S 0. #ASSERTNOT at (x => y => x) == 0.', ACCEPTED),
    ('bound variables in another order', NAT + 'def at : (N -> N -> N) -> N -> N -> N. [F] at (x => y => F y x) --> F. '
     '#ASSERT at (x => y => plus x y) (S 0) == x : N => plus x (S 0).', ACCEPTED),
    ('one variable twice', NAT + 'def eq : N -> N -> N. [x] eq x x --> 0. #ASSERT eq (plus 0 0) 0 == 0. '
     '#ASSERTNOT eq 0 (S 0) == 0.', ACCEPTED),
    ('a place that asks for a term', NAT + 'def k : N -> N -> N. [x] k x {S x} --> 0. #ASSERT k 0 (S 0) == 0. '
     '#ASSERTNOT k 0 0 == 0.', ACCEPTED),
    ('places without a name', NAT + 'def k : N -> N -> N. [] k _ _ --> 0. #ASSERT k 0 (S 0) == 0.', ACCEPTED),
    ('more arguments than the rule has', NAT + 'def k : N -> N -> N. [x] k x --> plus x. #ASSERT k (S 0) 0 == S 0.', ACCEPTED),
    ('the later rules of an entry do not use the earlier ones',
     TYPES + 'def E : A -> Type. e : E a. def k : A -> E a2. [] E a2 --> E a [] k a --> e.', REFUSED),
    ('the later entry does', TYPES + 'def E : A -> Type. e : E a. def k : A -> E a2. [] E a2 --> E a. [] k a --> e.', ACCEPTED),
    # what the left side says of its variables
    ('an injective constant', '''U : Type. injective T : U -> Type. fun : U -> U -> U.
lam : a : U -> b : U -> (T a -> T b) -> T (fun a b). def app : a : U -> b : U -> T (fun a b) -> T a -> T b.
[a, b] T (fun a b) --> T a -> T b. [a, b, c, d, f, x] app a b (lam c d f) x --> f x.''', ACCEPTED),
    ('one that is not', '''U : Type. def T : U -> Type. fun : U -> U -> U.
lam : a : U -> b : U -> (T a -> T b) -> T (fun a b). def app : a : U -> b : U -> T (fun a b) -> T a -> T b.
[a, b, c, d, f, x] app a b (lam c d f) x --> f x.''', REFUSED),
    ('X y is Y y, and so is the function of X', HIGHER + '[X, Y] h (y => Y y) (x => g x X) --> p (x : N => X x).', ACCEPTED,
     ['--eta', 'true']),
    ('X is not Y without eta', HIGHER + '[X, Y] h (y => Y y) (x => g x X) --> p X.', REFUSED),
    ('X is Y as it stands', HIGHER + '[X, Y] h (y => Y y) (x => g x X) --> p Y.', REFUSED),
    ('variables that would contain themselves', '''A : Type. B : A -> Type. f : a : A -> B a -> A. c : a : A -> b : B a -> B (f a b).
def k : a : A -> b : A -> B a -> B b -> Type. [a, b, x, y] k a b (c b y) (c a x) --> A.''', ACCEPTED),
    ('and their left side has no type', '''A : Type. B : A -> Type. f : a : A -> B a -> A. c : a : A -> b : B a -> B (f a b).
def k : a : A -> b : A -> B a -> B b -> Type. [a, b, x, y] k a b (c b y) (c a x) --> A.''', REFUSED,
     ['--type-lhs', 'true']),
    ('two facts that lead to each other', '''N : Type. T : N -> Type. def f : N -> N. def g : N -> N.
c : y : N -> T (g y). d : x : N -> T (f x). def k : x : N -> y : N -> T (f x) -> T (g y) -> T (f x).
[x, y] k x y (c y) (d x) --> c y.''', ACCEPTED),
    ('a fact that is not there', '''N : Type. T : N -> Type. def f : N -> N. def g : N -> N.
c : y : N -> T (g y). d : x : N -> T (f x). def k : x : N -> y : N -> T (f x) -> T (g y) -> T (f x).
[x, y, u] k x y (c u) (d u) --> c y.''', REFUSED),
    # functions of different types that look the same
    ('one function in two places', PICK + '#ASSERT pick m m (y : T m => n) (y : T m => n) one one == one.', ACCEPTED),
    ('two functions of different types', PICK +
     '#ASSERT pick n m (y : T n => n) (y : T m => n) zero one == pick n m (y : T n => m) (y : T m => m) zero one.', REFUSED),
    ('a variable for two such functions', CODES +
     '''def coe : a : U -> b : U -> (T a -> T a -> T a) -> (T b -> T b -> T b) -> T a -> T b. [a, b, x, y] coe a b x x y --> y.
#ASSERT coe n m (y : T n => z : T n => y) (y : T m => z : T m => y) zero ==
        coe n m (y : T n => z : T n => z) (y : T m => z : T m => z) zero.''', REFUSED),
    ('one function in two sums', PICK_SUM + '#ASSERT pick m m (y : T m => o m n) (y : T m => o n m) one one == one.', ACCEPTED),
    ('functions of different types in two sums', PICK_SUM +
     '''#ASSERT pick n m (y : T n => o m n) (y : T m => o m n) zero one ==
        pick n m (y : T n => o n n) (y : T m => o n n) zero one.''', REFUSED),
    ('three places, and the first one says nothing of the type', THREE +
     '#ASSERT three n m (x : T n => y : D n x => o n n) (y : T n => o n n) (y : T m => o n n) zero one == '
     'three n m (x : T n => y : D n x => o m n) (y : T n => o m n) (y : T m => o m n) zero one.', REFUSED),
    ('three places of one type', THREE +
     '#ASSERT three m m (x : T m => y : D m x => o n n) (y : T m => o n n) (y : T m => o n n) one one == one.', ACCEPTED),
    ('a type that depends on another variable', PAIRS + '#ASSERT both m m (x : T m => y : D m x => n) (x : T m => y : D m x => n) one one == one.',
     ACCEPTED),
    ('the empty type', PICK + '''Id : U -> U -> Type. refl : a : U -> Id a a. Empty : Type. Unit : Type. unit : Unit.
def Is_m : U -> Type. [] Is_m m --> Unit. [] Is_m n --> Empty.
def move : a : U -> b : U -> Id a b -> Is_m a -> Is_m b. [a, x] move a a (refl a) x --> x.
def code : a : U -> T a -> U. [a] code a zero --> n. [a] code a one --> m.
def ind : f : (T m -> U) -> Id m (f one) -> x : T m -> Id m (f x). [f, h] ind f h one --> h.
thm code_m : x : T m -> Id m (code m x) := x : T m => ind (y : T m => code m y) (refl m) x.
def wrong : T m := pick n m (y : T n => n) (y : T m => n) zero one.
thm false : Empty := move m n (code_m wrong) unit.''', REFUSED),
    # rules that contradict each other
    ('both results', TYPES + 'def k : A -> A. [] k a --> a. [] k a --> a2. #ASSERT k a == a. #ASSERT k a == a2.', ACCEPTED),
    ('neither of them is another', TYPES + 'def k : A -> A. [] k a --> a. [] k a --> a2. #ASSERTNOT k a == a2.', REFUSED),
    # functions and what they do
    ('a function is not the one that calls it', TYPES + '#ASSERT f == x : A => f x.', REFUSED),
    ('with eta it is', TYPES + '#ASSERT f == x : A => f x. #ASSERT (x : A => y : A => h x y) == h.', ACCEPTED, ['--eta', 'true']),
    ('and still not another one', TYPES + '#ASSERT h == x : A => y : A => h y x.', REFUSED, ['--eta', 'true']),
    # sums
    ('any order', SUM + '#ASSERT o a (o b c) == o (o c b) a. #ASSERTNOT o a a == o a b. #ASSERTNOT o a (o a b) == o a (o b b).', ACCEPTED),
    ('the unit', SUM + '#ASSERT u a z == a. #ASSERT u (u z b) (u a z) == u a b. #ASSERTNOT u a a == a.', ACCEPTED),
    ('no unit', SUM + '#ASSERT o a z == a.', REFUSED),
    ('a unit of another type', TYPES + 'defacu v [A, b].', REFUSED),
    ('parts of a sum', SUM + '[x, y] o (s x) (s y) --> s (o x y). #ASSERT o (s a) (o b (s c)) == o b (s (o a c)).', ACCEPTED),
    ('each part twice', SUM + '[x] o x x --> x. #ASSERT o a (o b (o a b)) == o b a. #ASSERTNOT o a b == a.', ACCEPTED),
    ('a rule with one part', SUM + '[] o c --> x => x. #ASSERT o c a == a. #ASSERT o a c == a. #ASSERT o c == x : T => x.', ACCEPTED),
    ('a sum in a pattern', SUM + 'def k : T -> T. [x, y] k (o (s x) y) --> o x y. #ASSERT k (o a (o b (s c))) == o a (o b c). '
     '#ASSERTNOT k (o a b) == o a b.', ACCEPTED),
    ('one part of two sums', SUM + 'def k : T -> T -> T. [x, y, w] k (o x y) (o x w) --> x. #ASSERT k (o a b) (o c b) == b. '
     '#ASSERTNOT k (o a b) (o c (s b)) == b.', ACCEPTED),
    ('a sum below a binder', SUM + 'def k : (T -> T) -> T. [y, F] k (x => o y (s (F x))) --> y. #ASSERT k (x => o (s x) a) == a. '
     '#ASSERTNOT k (x => o (s x) x) == a.', ACCEPTED),
    ('a rule for the symbol alone', SUM + '[] o --> x => y => x.', REFUSED),
    # the profiles
    ('fewer arguments on the right', NAT + 'def at : (N -> N) -> N -> N. [F] at (x => F x) --> F.', REFUSED, ['--arity', 'strict']),
    ('a variable twice', NAT + 'def eq : N -> N -> N. [x] eq x x --> 0.', REFUSED, ['--left-linear', 'true']),
    ('a rule fits, and the place does not', NAT + 'def k : N -> N -> N. [x] k x {S x} --> 0. #ASSERTNOT k 0 0 == 0.', REFUSED,
     ['--guards', 'checked']),
    ('only the first rule of a constant', TYPES + 'def k : A. [] k --> a. [] k --> a2. #ASSERTNOT k == a2.', ACCEPTED,
     ['--roots', 'first']),
    # the notation
    ('comments in comments', '(; a (; b ;) c ;) A : Type. (;;)', ACCEPTED),
    ('a comment without an end', 'A : Type. (; a (; b ;)', REFUSED),
    ('names with any characters', '{|a b.c|} : Type. {|0-1|} : {|a b.c|}. def k : {|a b.c|} := {|0-1|}.', ACCEPTED),
    ('no dot', 'A : Type', REFUSED),
    ('an arrow without a result', 'A : Type. f : A -> .', REFUSED),
    # Terms that are far larger than their text. A comparison looks at each pair of parts once.
    ('equal terms of a huge size', DOUBLE + deep('c', 'a', 60) + deep('d', '(x : A => x) a', 60) + '#ASSERT c60 == d60.', ACCEPTED),
    ('different terms of a huge size', DOUBLE + 'b : A. ' + deep('c', 'a', 60) + deep('d', 'b', 60) + '#ASSERT c60 == d60.', REFUSED),
]

# Files that need each other: the name of the one that is asked, the files and the verdict.
# The function k computes without end. The kernel stops only where its user says so.
ENDLESS = '''N : Type. 0 : N. S : N -> N. def k : N -> N. [x] k x --> k (S x).
def c : N. [] c --> 0. [] c --> k 0. #ASSERTNOT c == S 0.'''

MODULES = [
    ('another module', {'first': 'A : Type. a : A.', 'second': 'def b : first.A := first.a.'}, ACCEPTED),
    ('a mistake in it', {'first': 'A : Type. a : A.', 'second': 'def b : first.a := first.a.'}, REFUSED),
    ('its rules', {'first': NAT, 'second': '#ASSERT first.plus (first.S first.0) first.0 == first.S first.0.'}, ACCEPTED),
    ('a private name', {'first': 'A : Type. private a : A. b : A.', 'second': 'def c : first.A := first.a.'}, REFUSED),
    ('what computes with it', {'first': 'A : Type. private a : A. def b : A := a. c : A.', 'second': '#ASSERTNOT first.b == first.c.'},
     ACCEPTED),
    ('a module that is not there', {'second': 'a : first.A.'}, UNKNOWN),
    ('a wrong module', {'first': 'A : Type. def a : A := A.', 'second': 'b : first.A.'}, REFUSED),
    ('modules in a circle', {'first': 'A : Type. b : second.B.', 'second': 'B : Type. a : first.A.'}, REFUSED),
]

SHOWN = [
    (NAT + '#EVAL plus (S 0) (S 0). #EVAL[WHNF] plus (S 0) (S 0). #EVAL[1] plus (S 0) (S 0).',
     ['S (S 0)', 'S (plus 0 (S 0))', 'S (plus 0 (S 0))']),
    (TYPES + '#INFER h a. #INFER x : A => p. #CHECK a : A. #CHECK a : B. #CHECKNOT f a == a.',
     ['x0 : A -> A', 'x0 : A -> P a', 'YES', 'NO', 'YES']),
]


def run(command):
    try:
        r = subprocess.run(command, stdin=subprocess.DEVNULL, capture_output=True, timeout=900)
    except subprocess.TimeoutExpired:
        return 'nothing in 15 minutes', ''
    return r.returncode, r.stdout.decode('utf-8', 'replace') + r.stderr.decode('utf-8', 'replace')


def main():
    program = [os.path.abspath(sys.argv[1]), '--lang', 'dedukti']
    computed = [os.path.abspath(a) for a in sys.argv[2:4]]
    failures = count = 0

    def expect(what, command, wanted):
        nonlocal failures, count
        count += 1
        status, text = run(command)
        if status != wanted:
            failures += 1
            print(f'WRONG: {what}: {status} instead of {wanted}: {text.strip()[-300:]}')
        return text

    with tempfile.TemporaryDirectory() as folder:
        def write(name, text):
            path = os.path.join(folder, name + '.dk')
            with open(path, 'w', encoding='utf-8') as f:
                f.write(text)
            return path

        for name, text, wanted, *options in CASES:
            path = write('case', text)
            options = options[0] if options else []
            expect(name, [*program, '--quiet', *options, path], wanted)
            if computed:
                profile = '-eta' if '--eta' in options else \
                    '-patterns' if '--type-lhs' in options or '--guards' in options else ''
                expect(name + ' (computed from the definition)',
                       [computed[0], '--quiet', '--no-results', '--lang', 'petta', 'tools/check_dedukti.metta',
                        *([] if '--eta' in options else options),
                        os.path.join(computed[1], f'dedukti{profile}.inferences.tcalc'), path], wanted)
        expect('a computation without end', [*program, '--quiet', '--steps', '3000000', write('case', ENDLESS)], UNKNOWN)
        if computed:
            expect('a computation without end (computed from the definition)',
                   [computed[0], '--quiet', '--no-results', '--lang', 'petta', 'tools/check_dedukti.metta',
                    os.path.join(computed[1], 'dedukti.inferences.tcalc'), write('case', ENDLESS)], UNKNOWN)
        for name, files, wanted in MODULES:
            for old in ('first', 'second'):
                if os.path.exists(os.path.join(folder, old + '.dk')):
                    os.unlink(os.path.join(folder, old + '.dk'))
            for module, text in files.items():
                write(module, text)
            expect(name, [*program, '--quiet', os.path.join(folder, 'second.dk')], wanted)
        for text, lines in SHOWN:
            said = expect('answers', [*program, write('case', text)], ACCEPTED)
            count += 1
            if said.splitlines()[:-1] != lines:
                failures += 1
                print('WRONG: answers:', said)
        path = write('case', TYPES)
        wrong = write('wrong', 'A : B.')
        expect('a wrong file among right ones', [*program, '--quiet', path, wrong, path], REFUSED)
        expect('a file that is not there', [*program, os.path.join(folder, 'none.dk')], UNREAD)
        expect('too little work', [*program, '--steps', '2', path], UNKNOWN)
        for bad in ([], ['--steps', 'many', path], ['--eta', 'maybe', path], ['--colour', path], ['--folder']):
            expect(f'wrong use {bad[:2]}', [*program, *bad], USAGE)
        text = expect('one line for a verdict', [*program, '--quiet', path], ACCEPTED)
        if not re.fullmatch(r'\(dk:accepted ".*case\.dk" 10\)\n', text):
            failures += 1
            print('WRONG: the verdict:', text)
    print(f'{"FAIL" if failures else "PASS"}: {count} questions to the kernel of Dedukti, {failures} wrong answers')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
