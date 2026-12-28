#!/usr/bin/env python3
"""How the work on values larger than any walk budget grows in HE.

Linear, at most 2.25x the instructions at 2n as at n: a list built by one
call and passed by let to another, typed and untyped, with the answers
n(n+1)/2; a value that holds n variables, carried unchanged through a fixed
number of calls; a recursion of n steps asked with a free variable, each
step binding variables of its own; a list built and read with a let in an
argument of every step; a recursion whose let in one argument binds the
variable that the next one reads; a recursion
of n steps whose body ends in match, collapse and car-atom, each of which
hands the answer up with the bindings of its step; a recursion that calls a
function over the rest of a list of n cells at every step, one of n steps
that asks a list of n cells for its first element at every step, and one of n
steps that hands on a collapsed tuple of n items; a recursion through a
branch of case over a list of n cells, and one of n steps that asks a stored
list of n cells for its first element: a call is not charged for the size of
the values it is given.  The typed list costs at most 2x the
untyped one per cell: HE checks every call of the typed program against its
types.  A name costs nothing: the untyped program whose constructors are
LCons and LNil, and the one whose functions are sort and last, words of
PeTTa's that HE does not know, cost at most 1.25x the untyped one per cell;
so does the recursion over the stored list, whose function is called first.

Quadratic, at most 4.5x: walking a list whose elements hold variables,
where every step looks at the rest of the list.

Linear too, at most 3x from n to 2n and to 4n elements: values whose types
have variables, given to a function with a type, in
the profiles he and he-compat: a list of symbols that no type is declared
for, written out and built by a call, and pairs nested on both sides whose
type names two variables for each leaf.  A value of n levels, each of which holds the one below
twice, that is built by a call and read by two others, and a list of symbols
that ends with a tuple of tuples, for which no typing is kept from one step to
the next, and a value of n levels above a variable, cost at most quadratic
work: 5x from n to 2n.  A tree that a function
by cases fills, whose leaves are a bare symbol, and a value that a loop carries
whose last call answers now a tuple and now a constructor, cost at most 3x from
n to 2n: no turn looks at the whole value.  At most 3x cost, too: lists beside
an imported module, lists of its constructors, and lists that an isolated
payload builds, whose space lies over the program's; lists whose elements have
several types each, grown by a loop that takes them at the last of twelve,
asked at each step by a function of two signatures, also beside a declaration
of 2,000 parts, and refused at each step with an error for either type; and a
list whose constructor has two types, one of which refuses each cell, asked for
its types at each step.  An expression of n parts with two types each has 2^n
types, and is taken by a function with a type at a cost that grows as n does,
at most 3x from n to 2n, also where the parts share a type which the last one
decides.  The type of a value of n levels, and those of values of n different
types, up to 131,000, cost as much.  (In he-compat the loop that builds such a
value costs quadratic work, whatever its type: there the value stands in the
source, and of the different types there are fewer.)  So do lists whose cells
hold calls of a function with a type, on a symbol without one, whose values
therefore show less than HE's typing of the calls: built by a function that has
no type or by a loop, with one call or several in a constructor of five fields,
and a loop that compares two such calls.  So does a loop through n functions,
each of which calls the next one in both branches: to find out what the first
one answers, each function is read once, not once for each of the 2^n ways to
it.  Thousands of values
of as many such types take at most half as much memory again as values of
closed types do, read once and read ten times.  A loop that reads the types of
the same two values at each turn costs at most 4x per turn what it costs with
values of closed types, and a long one takes at most half as much memory
again.  A loop that calls a function with a type on a number written there costs
at most twice what it costs without the type.  A run may take 30 s of processor
time.
Usage: check_large_values_linear.py BINARY"""
import os
import resource
import subprocess
import sys
import tempfile

BUILD = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
         "(= (sum Nil) 0)\n(= (sum (Cons $x $xs)) (+ $x (sum $xs)))\n"
         "!(let $l (build @N@ Nil) (sum $l))\n")
TYPES = ("(: List (-> Type Type))\n(: Nil (List $a))\n(: Cons (-> $a (List $a) (List $a)))\n"
         "(: build (-> Number (List Number) (List Number)))\n(: sum (-> (List Number) Number))\n")
ARGUMENTS = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (let $c (Cons $n $acc) $c))))\n"
             "(= (sum Nil $total) $total)\n"
             "(= (sum (Cons $x $xs) $total) (sum (let $rest $xs $rest) (+ $x $total)))\n"
             "!(let $l (build @N@ Nil) (sum $l 0))\n")
BESIDE = ("(= (count $n $total)\n"
          "   (if (== $n 0) $total (count (let $m (- $n 1) $m) (+ $m $total))))\n"
          "!(count @N@ 0)\n")
HANDED = ("(fact a)\n"
          "(= (down $q $n) (if (> $n 0)\n"
          "    (let $m (- $n 1)\n"
          "      (match &self (fact $x)\n"
          "        (let ($r) (collapse (car-atom ((down $q $m) $n))) $r)))\n"
          "    (found $q)))\n"
          "!(let (found $answer) (down $q @N@) (== $answer $q))\n")
REST = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
        "(= (sum Nil $total) $total)\n"
        "(= (sum (Cons $x $xs) $total) (sum (let $rest $xs $rest) (next $rest $x $total)))\n"
        "(= (next $rest $x $total) (+ $x $total))\n"
        "!(let $l (build @N@ Nil) (sum $l 0))\n")
FIRST = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
         "(= (first (Cons $x $xs)) $x)\n"
         "(= (ask $n $l $total) (if (== $n 0) $total\n"
         "    (let ($x) (collapse (first $l)) (ask (- $n 1) $l (+ $x $total)))))\n"
         "!(let $l (build @N@ Nil) (ask @N@ $l 0))\n")
TUPLE = ("(= (item) (superpose (@ITEMS@)))\n"
         "(= (hand $n $items) (if (== $n 0) done (hand (- $n 1) $items)))\n"
         "!(let $items (collapse (item)) (hand @N@ $items))\n")
BRANCH = ("(= (build $n $acc) (if (== $n 0) $acc (build (- $n 1) (Cons $n $acc))))\n"
          "(= (walk $l) (case $l ((Nil (Ok Nil)) ((Cons $x $xs)\n"
          "    (case (walk $xs) (((Ok $ys) (Ok (Cons $x $ys))) ($bad $bad)))))))\n"
          "!(let (Ok (Cons $x $l)) (walk (build @N@ Nil)) $x)\n")
STORED = ("(data @LIST@)\n(= (front (Cons $x $xs)) $x)\n"
          "(= (ask $n) (if (== $n 0) done\n"
          "    (let $x (match &self (data $l) (front $l)) (ask (- $n 1)))))\n"
          "!(ask @N@)\n")
CALL_SIZES = (500, 1000)
BRANCH_SIZES = (1000, 2000)
NAMES = {'constructor names': (('Cons', 'LCons'), ('Nil', 'LNil')),
         'function names': (('build', 'sort'), ('sum', 'last'))}
SIZES = (5000, 10000)
CARRY = ("(= (carry 0 $value) $value)\n"
         "(= (carry $n $value) (if (> $n 0) (carry (- $n 1) $value) (empty)))\n"
         "(= (open) (quote (@ITEMS@)))\n"
         "!(let $value (open) (== $value (carry 100 $value)))\n")
OPEN_SIZES = (200, 400)
STEPS = ("(= (walk $q $n) (if (> $n 0) (let $x (+ $n 1) (let $y (s $x) (walk $q (- $n 1))))\n"
         "                     (done $q)))\n"
         "@SECOND@!(let (done $answer) (walk $q @N@) (== $answer $q))\n")
SECOND = "(= (walk $q $n) (if (< $n 0) never (empty)))\n"
WALK = ("(= (size Nil $k) $k)\n(= (size (Cons $x $xs) $k) (size $xs (+ $k 1)))\n"
        "(= (items) (quote @LIST@))\n!(let (quote $l) (items) (size $l 0))\n")

LISTS = ("(: List (-> $t Type))\n(: Nil (List $t))\n(: Cons (-> $t (List $t) (List $t)))\n"
         "(: len (-> (List $t) Number))\n(= (len Nil) 0)\n(= (len (Cons $h $t)) (+ 1 (len $t)))\n")
BUILT = ("(: rep (-> Number (List Sym)))\n"
         "(= (rep $n) (if (== $n 0) Nil (Cons a (rep (- $n 1)))))\n")
PAIRS = ("(: Pair (-> $a $b Type))\n(: pair (-> $a $b (Pair $a $b)))\n"
         "(: leaves (-> (Pair $a $b) Number))\n(= (leaves a) 1)\n"
         "(= (leaves (pair $l $r)) (+ (leaves $l) (leaves $r)))\n")
# Calls whose values show less than their typings.
CALLS = LISTS + ("(: on (-> A A))\n(= (on $x) $x)\n(: Five (-> $a Type))\n"
                 "(: five (-> $a $a $a $a $a (Five $a)))\n"
                 "(= (calls $n) (if (== $n 0) Nil (Cons (on a) (calls (- $n 1)))))\n"
                 "(= (grow $n $l) (if (== $n 0) $l (grow (- $n 1) (Cons (on a) $l))))\n"
                 "(= (fives $n $l) (if (== $n 0) $l"
                 " (fives (- $n 1) (Cons (five (on a) a (on b) a (on c)) $l))))\n"
                 "(= (same $n $s) (if (== $n 0) $s (same (- $n 1) (+ $s (if (== (on a) (on a)) 1 0)))))\n")
CONSTANT = ("(= (next $n) (+ $n 1))\n"
            "(= (steps $n $s) (if (== $n 0) $s (steps (- $n 1) (+ $s (next 0)))))\n!(steps @N@ 0)\n")
# Lists of a symbol that has several types.
LAST = LISTS + ''.join(f'(: a T{i})\n' for i in range(1, 13)) + (
    "(: grow (-> Number (List T12) Number))\n"
    "(= (grow $n $l) (if (== $n 0) (len $l) (grow (- $n 1) (Cons a $l))))\n")
ASKED = LISTS + ("(: a A)\n(: a B)\n(: b B)\n(: ask (-> (List A) Number))\n(: ask (-> (List B) Number))\n"
                 "(= (ask $l) 1)\n(= (grow $n $s $l) (if (== $n 0) $s"
                 " (grow (- $n 1) (+ $s (ask $l)) (Cons a $l))))\n")
REFUSED = LISTS + ("(: a A)\n(: a B)\n(: ask (-> A Number))\n(= (ask $l) 1)\n"
                   "(= (grow $n $s $l) (if (== $n 0) $s (let $errors (collapse (ask $l))"
                   " (grow (- $n 1) (+ $s (if (== (size-atom $errors) 2) 1 0)) (Cons a $l)))))\n")
TYPED = LISTS + ("(: Cons (-> String (List String) Strings))\n(= (types Nil) 0)\n"
                 "(= (types (Cons $x $xs)) (let $t (get-type (Cons $x $xs)) (+ 1 (types $xs))))\n"
                 "(= (grow $n $l) (if (== $n 0) $l (grow (- $n 1) (Cons $n $l))))\n")
PAYLOAD = ("!(let (rho:val $value) (rhometta:run (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval {}))"
           " (rho:recv (rho:quote rho:nil) $y (rho:drop $y)))) $value)\n")
MODULES = {'beside': '(= (beside $x) $x)\n', 'lists': LISTS}
# n levels, each of which holds the one below twice: 2^n paths.
LEVELS = ("(: L (-> $a Type))\n(: leaf (L $t))\n(: d (-> (L $t) (L $t) (L $t)))\n"
          "(= (levels $n) (if (== $n 0) leaf (let $d (levels (- $n 1)) (d $d $d))))\n"
          "(: none (-> (L $t) Number))\n(= (none $x) 0)\n"
          "(: depth (-> (L $t) Number))\n(= (depth leaf) 0)\n"
          "(= (depth (d $x $y)) (+ 1 (depth $x)))\n")
TREES = ("(= (keys $n) (if (== $n 0) Nil (Cons (% (* $n 7919) 10007) (keys (- $n 1)))))\n"
         "(= (put $x Leaf) (Node Leaf $x Leaf))\n"
         "(= (put $x (Node $l $y $r)) (if (< $x $y) (Node (put $x $l) $y $r) (Node $l $y (put $x $r))))\n"
         "(= (fill Nil $t) $t)\n(= (fill (Cons $x $xs) $t) (fill $xs (put $x $t)))\n"
         "(= (count Leaf) 0)\n(= (count (Node $l $y $r)) (+ 1 (+ (count $l) (count $r))))\n")
CARRIED = ("(= (list $n $acc) (if (== $n 0) $acc (list (- $n 1) (Cons $n $acc))))\n"
           "(= (last 0 $v) (collapse (superpose (1 2))))\n(= (last 1 $v) (Cons 1 $v))\n"
           "(= (carry $n $v) (if (== $n 0) (last $n $v) (carry (- $n 1) $v)))\n")
# 2^d values, each of a type of its own, of which every one is read k times.
MANY = LISTS + ("(: L (-> $a Type))\n(: l (-> $a (L $a)))\n(: R (-> $a Type))\n(: r (-> $a (R $a)))\n"
                "(: use (-> (L $t) Number))\n(= (use $x) 1)\n(: all (-> Number $t Number))\n"
                "(= (all $d $x) (if (== $d 0) (use (l $x))"
                " (+ (all (- $d 1) (l $x)) (all (- $d 1) (r $x)))))\n"
                "(= (again $k $d $x) (if (== $k 0) done"
                " (let $u (all $d $x) (again (- $k 1) $d $x))))\n"
                "!(again @K@ @D@ @X@)\n")

LOOP = LISTS + ("(: Two (-> $a $b Type))\n(: two (-> (List $a) (List $b) (Two $a $b)))\n"
                "(: make (-> (List $a) (List $b) (Two $a $b)))\n"
                "(= (make $x $y) (two (Cons (Cons 1 Nil) $x) (Cons (Cons \"s\" Nil) $y)))\n"
                "(: both (-> (List $a) (List $b) (Two $a $b)))\n(= (content (Held $x)) $x)\n"
                "(= (both $x $y) (content (Held (two $x $y))))\n"
                "(: tail (-> (List $t) (List $t)))\n(= (tail (Cons $x $xs)) $xs)\n"
                "(= (turn $n $v $w) (if (== $n 0) done (let $p (make $v $w)"
                " (let $q (both $v $w) (let $r (tail $v) (turn (- $n 1) $v $w))))))\n"
                "!(turn @N@ @VALUES@)\n")
LOOP_VALUES = {'closed': '(Cons (Cons 2 Nil) Nil) (Cons (Cons "t" Nil) Nil)',
               'open': '(Cons (Cons a Nil) Nil) (Cons (Cons a Nil) Nil)'}


# An expression whose parts have two types each has 2^n types.
PARTS = "(: w W1)\n(: w W2)\n(: last W2)\n"
LEVEL = ("(: Z Nat)\n(: S (-> Nat Nat))\n(: ground (-> Nat Number))\n(= (ground $x) 1)\n"
         "(= (above $n $x) (if (== $n 0) $x (above (- $n 1) (S $x))))\n")
# k atoms of as many types, and the k * k pairs of them, each of a type of its own.
DIFFERENT = ("(: P (-> $a $b (Pair $a $b)))\n(: use (-> (Pair $a $b) Number))\n(= (use $x) 1)\n"
             "(= (row $x Nil) 0)\n(= (row $x (cons $y $ys)) (+ (use (P $x $y)) (row $x $ys)))\n"
             "(= (all Nil $l) 0)\n(= (all (cons $x $xs) $l) (+ (row $x $l) (all $xs $l)))\n")


def different(n):
    k = round(n ** 0.5)
    return (DIFFERENT + ''.join(f'(: c{i} T{i})\n(= (from {i}) (cons c{i} (from {i + 1})))\n' for i in range(k)) +
            f'(= (from {k}) Nil)\n!(let $l (from 0) (all $l $l))\n')


# n functions, n even, each of which calls the next one in both branches: 2^n ways to the last.
BOTH = ("(= (turns $k $v) (if (== $k 0) $v (turns (- $k 1) (step 0 1))))\n"
        "(= (step 0 $x) (call0 $x))\n!(turns 20 0)\n")


def both_branches(n):
    return (''.join(f'(= (call{i} $x) (if (== $x 0) (call{i + 1} 1) (call{i + 1} 0)))\n' for i in range(n)) +
            f'(= (call{n} $x) (+ $x {n - 1}))\n' + BOTH)


def nested(n):
    return 'a' if n == 1 else f'(pair {nested(n // 2)} {nested(n - n // 2)})'


# family: the program with n leaves, the sizes, the largest growth from one to the next,
# and the profiles that take other sizes.
OPEN = {
    'list written out': (
        lambda n: LISTS + '!(len ' + '(Cons a ' * n + 'Nil' + ')' * n + ')\n', (256, 512, 1024), 3.0),
    'list built by a call': (lambda n: LISTS + BUILT + f'!(len (rep {n}))\n', (256, 512, 1024), 3.0),
    'list built by a call beside a module': (
        lambda n: '!(import! &self beside)\n' + LISTS + BUILT + f'!(len (rep {n}))\n', (256, 512, 1024), 3.0),
    'list of a module built by a call': (
        lambda n: '!(import! &self lists)\n' + BUILT + f'!(len (rep {n}))\n', (256, 512, 1024), 3.0),
    'list built by an isolated payload': (
        lambda n: '!(import! &self rhometta)\n' + LISTS + BUILT + PAYLOAD.format(f'(len (rep {n}))'),
        (64, 128, 256), 3.0),
    'list taken at the last type of its elements': (
        lambda n: LAST + f'!(grow {n} Nil)\n', (256, 512, 1024), 3.0),
    'list asked by two signatures at each step': (
        lambda n: ASKED + f'!(grow {n} 0 (Cons b Nil))\n', (256, 512, 1024), 3.0),
    'list asked at each step beside a long declaration': (
        lambda n: '(: long (Row' + ' T' * 2000 + '))\n' + ASKED + f'!(grow {n} 0 (Cons b Nil))\n',
        (256, 512, 1024), 3.0),
    'list refused at each step': (
        lambda n: REFUSED + f'!(grow {n} 0 (Cons a Nil))\n', (256, 512, 1024), 3.0),
    'list asked for its types at each step': (
        lambda n: TYPED + f'!(let $l (grow {n} Nil) (types $l))\n', (256, 512, 1024), 3.0),
    'pairs nested on both sides': (lambda n: PAIRS + f'!(leaves {nested(n)})\n', (256, 512, 1024), 3.0),
    'value that holds each part twice': (
        lambda n: LEVELS + f'!(let $d (levels {n}) (+ (none $d) (depth $d)))\n', (16, 32, 64), 5.0),
    'list that ends with a tuple': (
        lambda n: LISTS + '!(len ' + '(Cons a ' * (n - 1) + '(Cons ((a b) 2) Nil)' + ')' * (n - 1) + ')\n',
        (16, 32, 64), 5.0),
    'tree filled by cases': (lambda n: TREES + f'!(count (fill (keys {n}) Leaf))\n', (500, 1000, 2000), 3.0),
    'value carried by a loop': (
        lambda n: CARRIED + f'!(let $v (list {n} Nil) (let $_ (carry {n} $v) {n}))\n', (500, 1000, 2000), 3.0),
    'tuple whose parts have two types each': (
        lambda n: PARTS + f'(: f (-> ({"W2 " * n}) Number))\n(= (f $x) {n})\n!(f ({"w " * n}))\n',
        (256, 512, 1024), 3.0),
    'tuple of parts whose type the last one decides': (
        lambda n: PARTS + f'(: f (-> ({"$t " * n}) Number))\n(= (f $x) {n})\n!(f ({"w " * (n - 1)} last))\n',
        (256, 512, 1024), 3.0),
    'value of many levels': (
        lambda n: LEVEL + f'!(let $x (above {n} Z) (let $t (get-type $x) (let 1 (ground $x) {n})))\n',
        (10000, 20000, 40000), 3.0, {'he-compat': ()}),
    'value of many levels written out': (
        lambda n: LEVEL + f'(= (value) (quote {"(S " * n}Z{")" * n}))\n'
        f'!(let (quote $x) (value) (let $t (get-type $x) (let 1 (ground $x) {n})))\n',
        (1000, 2000, 4000), 3.0),
    'value of many levels above a variable': (
        lambda n: LEVEL + f'!(let 1 (ground (above {n} $y)) {n})\n', (100, 200, 400), 5.0),
    'values of as many types': (different, (181 ** 2, 256 ** 2, 362 ** 2), 3.0,
                                {'he-compat': (90 ** 2, 128 ** 2, 181 ** 2)}),
    'list of calls of a typed function': (
        lambda n: CALLS + f'!(len (calls {n}))\n', (256, 512, 1024), 3.0),
    'list of such calls grown by a loop': (
        lambda n: CALLS + f'!(len (grow {n} Nil))\n', (256, 512, 1024), 3.0),
    'list of five fields around such calls': (
        lambda n: CALLS + f'!(len (fives {n} Nil))\n', (256, 512, 1024), 3.0),
    'loop that compares such calls': (
        lambda n: CALLS + f'!(same {n} 0)\n', (256, 512, 1024), 3.0),
    'functions that call the next one in both branches': (both_branches, (16, 32, 64), 3.0),
}


def limit_processor():
    resource.setrlimit(resource.RLIMIT_CPU, (30, 30))


def write(directory, name, text):
    path = os.path.join(directory, name.replace(' ', '_') + '.metta')
    with open(path, 'w') as handle:
        handle.write(text)
    return path


def measure(binary, directory, name, text, profile='he'):
    path = write(directory, name, text)
    counts = path + '.perf'
    run = subprocess.run(['perf', 'stat', '-x,', '-e', 'instructions:u', '-o', counts,
                          '--', binary, '--lang', 'he', '--profile', profile, path],
                         capture_output=True, text=True, preexec_fn=limit_processor)
    instructions = None
    with open(counts) as handle:
        for line in handle:
            fields = line.split(',')
            if len(fields) > 2 and 'instructions' in fields[2] and fields[0].isdigit():
                instructions = int(fields[0])
    return run.stdout.strip(), instructions


def renamed(names):
    text = BUILD
    for name, other in names:
        text = text.replace(name, other)
    return lambda n: (text.replace('@N@', str(n)), n * (n + 1) // 2)


def peak_memory(binary, directory, name, text):
    """The answer and the largest resident memory in MB."""
    with open(write(directory, name, text) + '.out', 'w+') as out:
        run = subprocess.Popen([binary, '--lang', 'he', out.name[:-len('.out')]], stdout=out,
                               stderr=subprocess.STDOUT, preexec_fn=limit_processor)
        used = os.wait4(run.pid, 0)[2]
        out.seek(0)
        return out.read().strip(), used.ru_maxrss / 1024


def main():
    binary = sys.argv[1]
    with tempfile.TemporaryDirectory(prefix='large-values-linear-') as directory:
        failures = check(binary, directory) + check_open_types(binary, directory)
        failures += check_open_loop(binary, directory)
        failures += check_constant_calls(binary, directory)
        # Typings that grow out of measure would take the machine's memory.
        failures = failures or check_open_memory(binary, directory)
    if failures:
        print('FAIL: ' + '; '.join(failures))
        return 1
    print('PASS: large HE values cost linear work, typed and untyped, and types at most as much again; '
          'so do values with variables, recursions asked with a free variable, values whose types have variables, '
          'trees filled by cases, and values that a loop carries; a list whose elements have variables costs '
          'at most quadratic work; names that HE does not know cost nothing')
    return 0


def check(binary, directory):
    failures = []
    slopes = {}
    linear, quadratic = 2.25, 4.5
    families = (
        ('untyped', SIZES, linear, lambda n: (BUILD.replace('@N@', str(n)), n * (n + 1) // 2)),
        ('typed', SIZES, linear, lambda n: (TYPES + BUILD.replace('@N@', str(n)),
                                          n * (n + 1) // 2)),
        ('let in arguments', SIZES, linear, lambda n: (ARGUMENTS.replace('@N@', str(n)),
                                                     n * (n + 1) // 2)),
        ('variable of an argument', OPEN_SIZES, linear, lambda n: (
            BESIDE.replace('@N@', str(n)), n * (n - 1) // 2)),
        ('open', OPEN_SIZES, linear, lambda n: (CARRY.replace(
            '@ITEMS@', ' '.join(f'(p $a{i} $b{i})' for i in range(n))), 'True')),
        ('steps', OPEN_SIZES, linear, lambda n: (STEPS.replace('@SECOND@', '').replace(
            '@N@', str(n)), 'True')),
        ('branching steps', OPEN_SIZES, linear, lambda n: (STEPS.replace(
            '@SECOND@', SECOND).replace('@N@', str(n)), 'True')),
        ('handed up', OPEN_SIZES, linear, lambda n: (HANDED.replace('@N@', str(n)), 'True')),
        ('call over the rest', CALL_SIZES, linear, lambda n: (
            REST.replace('@N@', str(n)), n * (n + 1) // 2)),
        ('call over a list', CALL_SIZES, linear, lambda n: (FIRST.replace('@N@', str(n)), n)),
        ('tuple handed on', CALL_SIZES, linear, lambda n: (TUPLE.replace(
            '@ITEMS@', ' '.join(f'(p {i})' for i in range(n))).replace('@N@', str(n)), 'done')),
        ('branch of case', BRANCH_SIZES, linear, lambda n: (BRANCH.replace('@N@', str(n)), 1)),
        ('stored list', BRANCH_SIZES, linear, lambda n: (STORED.replace(
            '@LIST@', '(Cons 1 ' * n + 'Nil' + ')' * n).replace('@N@', str(n)), 'done')),
        ('stored list of first', BRANCH_SIZES, linear, lambda n: (STORED.replace(
            'front', 'first').replace('@LIST@', '(Cons 1 ' * n + 'Nil' + ')' * n).replace(
            '@N@', str(n)), 'done')),
        ('open list', OPEN_SIZES, quadratic, lambda n: (WALK.replace(
            '@LIST@', ''.join(f'(Cons (p $a{i} $b{i}) ' for i in range(n))
            + 'Nil' + ')' * n), n)),
        *((family, SIZES, linear, renamed(names)) for family, names in NAMES.items()),
    )
    for family, sizes, bound, program in families:
        counts = []
        for n in sizes:
            text, expected = program(n)
            answer, instructions = measure(binary, directory,
                                           f'{family}_{n}'.replace(' ', '_'), text)
            if answer != f'[{expected}]' or instructions is None:
                failures.append(f'{family} n={n}: answer {answer!r}')
            counts.append(instructions or 0)
        ratio = counts[1] / counts[0] if counts[0] else float('inf')
        print(f'{family}: {counts[0]:,} -> {counts[1]:,} instructions '
              f'({ratio:.2f}x, at most {bound}x)')
        if ratio > bound:
            failures.append(f'{family}: {ratio:.2f}x from {sizes[0]} to {sizes[1]} cells')
        slopes[family] = (counts[1] - counts[0]) / (sizes[1] - sizes[0])
    if slopes['untyped'] > 0:
        per_cell = slopes['typed'] / slopes['untyped']
        print(f'per cell: typed {slopes["typed"]:,.0f}, untyped '
              f'{slopes["untyped"]:,.0f} ({per_cell:.2f}x)')
        if per_cell > 2.0:
            failures.append(f'typed costs {per_cell:.2f}x untyped per cell')
        for family, plain in (*((family, 'untyped') for family in NAMES),
                              ('stored list of first', 'stored list')):
            per_cell = slopes[family] / slopes[plain]
            print(f'per cell: {family} {slopes[family]:,.0f} ({per_cell:.2f}x)')
            if per_cell > 1.25:
                failures.append(f'{family}: {per_cell:.2f}x {plain} per cell')
    return failures


def check_constant_calls(binary, directory):
    failures = []
    for profile in ('he', 'he-compat'):
        slopes = {}
        for kind, prefix in (('untyped', ''), ('typed', '(: next (-> Number Number))\n')):
            counts = []
            for turns in (5000, 10000):
                answer, instructions = measure(binary, directory, f'constant_{kind}_{turns}',
                                               prefix + CONSTANT.replace('@N@', str(turns)), profile)
                if answer != f'[{turns}]' or instructions is None:
                    failures.append(f'{profile}, {kind} calls on a number, {turns} turns: '
                                    f'answer {answer[:80]!r}')
                counts.append(instructions or 0)
            slopes[kind] = (counts[1] - counts[0]) / 5000
        print(f'{profile}, a turn that calls a function on a number: typed {slopes["typed"]:,.0f}, '
              f'untyped {slopes["untyped"]:,.0f} instructions')
        if slopes['typed'] > 2 * slopes['untyped']:
            failures.append(f'{profile}: a typed call on a number costs '
                            f'{slopes["typed"] / max(slopes["untyped"], 1):.1f}x the untyped one')
    return failures


def check_open_types(binary, directory):
    failures = []
    for name, text in MODULES.items():
        write(directory, name, text)
    for profile in ('he', 'he-compat'):
        for family, (program, sizes, limit, *others) in OPEN.items():
            sizes = others[0].get(profile, sizes) if others else sizes
            if not sizes:
                continue
            counts = []
            for n in sizes:
                answer, instructions = measure(binary, directory, f'{family}_{n}', program(n), profile)
                if answer.split('\n')[-1] != f'[{n}]' or instructions is None:
                    failures.append(f'{profile}, {family}, n={n}: answer {answer[:80]!r}')
                    break
                counts.append(instructions)
            ratios = [after / before for before, after in zip(counts, counts[1:])]
            print(f'{profile}, {family}: ' + ' -> '.join(f'{count:,}' for count in counts) +
                  ' instructions (' + ', '.join(f'{ratio:.2f}x' for ratio in ratios) + ')')
            failures += [f'{profile}, {family}: {ratio:.2f}x' for ratio in ratios if ratio > limit]
    return failures


def check_open_memory(binary, directory):
    failures = []
    for depth in (11, 13):
        for times in (1, 10):
            sizes = []
            for kind, start in (('closed', '0'), ('open', 'Nil')):
                answer, size = peak_memory(
                    binary, directory, f'many_{kind}', MANY.replace('@K@', str(times))
                    .replace('@D@', str(depth)).replace('@X@', start))
                if answer != '[done]':
                    failures.append(f'{2 ** depth} {kind} types: answer {answer[:80]!r}')
                sizes.append(size)
            print(f'{2 ** depth} values read {times}x: {sizes[0]:.0f} MB of closed types, '
                  f'{sizes[1]:.0f} MB of types with variables')
            if sizes[1] > 1.5 * sizes[0]:
                failures.append(f'{2 ** depth} types with variables take {sizes[1]:.0f} MB, '
                                f'closed ones {sizes[0]:.0f} MB')
    return failures


def check_open_loop(binary, directory):
    failures = []
    slopes = {}
    sizes = {}
    for kind, values in LOOP_VALUES.items():
        counts = []
        for turns in (2000, 4000):
            answer, instructions = measure(
                binary, directory, f'loop_{kind}_{turns}',
                LOOP.replace('@N@', str(turns)).replace('@VALUES@', values))
            if answer != '[done]' or instructions is None:
                return failures + [f'a loop over values of {kind} types: answer {answer[:80]!r}']
            counts.append(instructions)
        slopes[kind] = (counts[1] - counts[0]) / 2000
        answer, sizes[kind] = peak_memory(
            binary, directory, f'loop_{kind}',
            LOOP.replace('@N@', '100000').replace('@VALUES@', values))
        if answer != '[done]':
            return failures + [f'a long loop over values of {kind} types: answer {answer[:80]!r}']
    print(f'a turn that reads the types of two values: closed {slopes["closed"]:,.0f}, with variables '
          f'{slopes["open"]:,.0f} instructions; 100000 turns {sizes["closed"]:.0f} MB and {sizes["open"]:.0f} MB')
    if slopes['open'] > 4 * slopes['closed']:
        failures.append(f'a turn costs {slopes["open"] / slopes["closed"]:.1f}x with types that have variables')
    if sizes['open'] > 1.5 * sizes['closed']:
        failures.append(f'100000 turns take {sizes["open"]:.0f} MB with types that have variables, '
                        f'{sizes["closed"]:.0f} MB with closed ones')
    return failures


if __name__ == '__main__':
    sys.exit(main())
