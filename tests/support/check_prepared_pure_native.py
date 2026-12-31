#!/usr/bin/env python3
"""The native image of a prepared pure program answers what its register
code answers (src/prepared_pure_native.c).

Random programs of two kinds.  Integer programs: functions of one to three
parameters whose bodies are arithmetic (with remainders by divisors that
include zero and the word's edges), comparisons, conditionals, values with
a name (let, let*, case), answers that may be missing with a case whose arm
Empty takes them, and calls of earlier functions; a counting loop by tail
calls; a tree recursion; heads of literal equations beside one guarded
variable equation; and a head whose pattern has a literal beside a variable.
Queries call them on small arguments and on arguments near the edges of a
64-bit word, where an exact result leaves the word and the native code
declines to the register code; every fourth runs in the PeTTa lane, whose `%`
is the floor modulo where HE's is the truncating remainder, and every fourth
in the Relay lane.  Term programs: lists built, appended,
reversed, mapped, filtered and summed; search trees; pairs taken apart by
patterns and by let; symbols compared; literal lists as arguments; integers
in terms near the edge of what a term word holds; in the HE lane.  Last,
fixed programs over long lists, whose heaps are collected many times, which
the native code must answer alone, never declining.  Each program runs twice, natively and with
CETTA_PREPARED_PURE_NATIVE=0, and the two outputs must be equal; the native
run compiles at a program's first run (CETTA_PREPARED_PURE_NATIVE=eager), and
counts how many programs each lane lowered, so a lowering that quietly
refuses everything fails.  The fixed programs compile at their first run
too.  By default a program is compiled once its register code has spent
what a compile costs; last, that rule itself: a short recursion and a step
entered many times that makes no call of its own are never compiled, a long
recursion is, and many short recursions on one program earn the same
opportunity. Each answers as its register code does.

usage: check_prepared_pure_native.py CETTA [--programs N] [--seed S] [--borrowed-entry] [--scalar-slots]"""
import argparse
import concurrent.futures
import itertools
import os
import random
import subprocess
import sys
import tempfile

# Random programs are run side by side; each is its own two processes.
WORKERS = int(os.environ.get("CETTA_SUITE_FIXTURE_JOBS") or min(6, os.cpu_count() or 1))
# Seconds after which a run counts as hanging; the answers decide the test.
HANGS = 600
EDGES = ["0", "1", "-1", "2", "7", "-13", "100",
         "3037000499", "3037000500", "-3037000500",
         "4611686018427387903", "4611686018427387904",
         "9223372036854775806", "-9223372036854775807"]
DIVISORS = ["0", "1", "-1", "2", "-3", "7", "-10", "9223372036854775807",
            "-9223372036854775807"]


NAMES = itertools.count()


def expression(rng, params, functions, depth):
    """An integer-valued expression over the parameters."""
    if depth <= 0 or rng.random() < 0.25:
        return rng.choice(params + [str(rng.randint(-9, 9))])
    choice = rng.random()
    if choice < 0.35:
        op = rng.choice(["+", "-", "*"])
        return "(%s %s %s)" % (op, expression(rng, params, functions, depth - 1),
                               expression(rng, params, functions, depth - 1))
    if choice < 0.45:
        divisor = (rng.choice(DIVISORS) if rng.random() < 0.5
                   else expression(rng, params, functions, depth - 1))
        return "(%% %s %s)" % (expression(rng, params, functions, depth - 1),
                               divisor)
    if choice < 0.7:
        return "(if %s %s %s)" % (condition(rng, params, functions, depth - 1),
                                  expression(rng, params, functions, depth - 1),
                                  expression(rng, params, functions, depth - 1))
    if choice < 0.8:
        return named(rng, params, functions, depth - 1)
    if choice < 0.87:
        return absent(rng, params, functions, depth - 1)
    if functions:
        name, arity = rng.choice(functions)
        args = " ".join(expression(rng, params, functions, depth - 1)
                        for _ in range(arity))
        return "(%s %s)" % (name, args)
    return rng.choice(params)


def named(rng, params, functions, depth):
    """A value with a name, which the rest uses never, once or often; now and
    then the name has a value already, and the let compares."""
    first, second = ("$v%d" % next(NAMES) for _ in range(2))
    value = expression(rng, params, functions, depth)
    choice = rng.random()
    if choice < 0.1:
        return "(let %s %s %s)" % (rng.choice(params), value, expression(rng, params, functions, depth))
    if choice < 0.5:
        return "(let %s %s %s)" % (first, value, expression(rng, params + [first, first], functions, depth))
    if choice < 0.75:
        return "(let* ((%s %s) (%s %s)) %s)" % (
            first, value, second, expression(rng, params + [first], functions, depth),
            expression(rng, params + [first, second], functions, depth))
    return "(case %s ((%d %s) (%s %s)))" % (
        value, rng.randint(-2, 2), expression(rng, params, functions, depth),
        first, expression(rng, params + [first], functions, depth))


def absent(rng, params, functions, depth):
    """A key that may have no answer, by itself or through an operand, and a case
    whose arm Empty takes that; now and then the arm has none either."""
    name = "$v%d" % next(NAMES)
    key = "(if %s %s (empty))" % (condition(rng, params, functions, depth),
                                  expression(rng, params, functions, depth))
    if rng.random() < 0.4:
        key = "(%s %s %s)" % (rng.choice(["+", "-"]),
                              *rng.sample([key, expression(rng, params, functions, depth)], 2))
    instead = "(empty)" if rng.random() < 0.15 else expression(rng, params, functions, depth)
    arms = ["(Empty %s)" % instead,
            "(%s %s)" % (name, expression(rng, params + [name], functions, depth))]
    if rng.random() < 0.3:
        arms.insert(1, "(%d %s)" % (rng.randint(-2, 2), expression(rng, params, functions, depth)))
    return "(case %s (%s))" % (key, " ".join(arms))


def condition(rng, params, functions, depth):
    op = rng.choice(["<", ">", "<=", ">=", "=="])
    return "(%s %s %s)" % (op, expression(rng, params, functions, depth),
                           expression(rng, params, functions, depth))


def program(rng):
    lines = []
    functions = []
    if rng.random() < 0.3:
        lines.append("(= (some $a) (if (> $a %d) $a (empty)))" % rng.randint(-9, 3))
        functions.append(("some", 1))
    for k in range(rng.randint(1, 4)):
        arity = rng.randint(1, 3)
        params = ["$a", "$b", "$c"][:arity]
        name = "f%d" % k
        body = expression(rng, params, functions, 3)
        lines.append("(= (%s %s) %s)" % (name, " ".join(params), body))
        functions.append((name, arity))
    # A loop by tail calls, adding to its accumulator a step of $n alone, so
    # that its values stay small enough to compute exactly either way.
    step = expression(rng, ["$n"], [], 2)
    lines.append("(= (loop $n $acc) (if (<= $n 0) $acc (loop (- $n 1) (+ $acc %s))))" % step)
    # A tree recursion.
    lines.append("(= (tree $n) (if (< $n 2) $n (+ (tree (- $n 1)) (tree (- $n 2)))))")
    # Literal equations beside a guarded variable equation.
    lines.append("(= (lit 0) %d)" % rng.randint(-5, 5))
    lines.append("(= (lit 1) %d)" % rng.randint(-5, 5))
    lines.append("(= (lit $n) (if (> $n 1) (+ (lit (- $n 1)) (lit (- $n 2))) (empty)))")
    # A literal beside a variable in one pattern.
    lines.append("(= (mix 0 $b) $b)")
    lines.append("(= (mix $a $b) (if (> $a 0) (mix (- $a 1) (+ $b %s)) (empty)))"
                 % expression(rng, ["$a"], [], 2))
    # Every level waits for one that may have no answer.
    lines.append("(= (deep $n) (if (== $n 0) (empty) (case (deep (- $n 1)) "
                 "((Empty %s) ($x (+ $x 1))))))" % expression(rng, ["$n"], [], 2))
    # Truth values through mutual recursion.
    lines.append("(= (ev $n) (if (== $n 0) True (od (- $n 1))))")
    lines.append("(= (od $n) (if (== $n 0) False (ev (- $n 1))))")
    queries = []
    for name, arity in functions:
        for _ in range(3):
            pool = EDGES if rng.random() < 0.4 else [str(rng.randint(-20, 20))]
            args = " ".join(rng.choice(pool) for _ in range(arity))
            queries.append("!(%s %s)" % (name, args))
    queries.append("!(loop %d %s)" % (rng.randint(0, 3000), rng.choice(EDGES[:7])))
    queries.append("!(tree %d)" % rng.randint(-2, 18))
    queries.append("!(lit %d)" % rng.randint(-2, 25))
    queries.append("!(ev %d)" % rng.randint(0, 400))
    queries.append("!(deep %d)" % rng.randint(0, 400))
    queries.append("!(mix %d %s)" % (rng.randint(-2, 300), rng.choice(EDGES[:7])))
    return "\n".join(lines + queries) + "\n"


def term_program(rng):
    """Lists, trees, pairs and symbols over integers."""
    x_expr = expression(rng, ["$x"], [], 2)
    n_expr = expression(rng, ["$n"], [], 2)
    cond = condition(rng, ["$x"], [], 1)
    lines = [
        "(= (mk $n) (if (> $n 0) (Cons %s (mk (- $n 1))) Nil))" % n_expr,
        "(= (app Nil $ys) $ys)",
        "(= (app (Cons $x $xs) $ys) (Cons $x (app $xs $ys)))",
        "(= (rev Nil) Nil)",
        "(= (rev (Cons $x $xs)) (app (rev $xs) (Cons $x Nil)))",
        "(= (len Nil) 0)",
        "(= (len (Cons $x $xs)) (+ 1 (len $xs)))",
        "(= (sum Nil) 0)",
        "(= (sum (Cons $x $xs)) (+ $x (sum $xs)))",
        "(= (mapf Nil) Nil)",
        "(= (mapf (Cons $x $xs)) (Cons %s (mapf $xs)))" % x_expr,
        "(= (filt Nil) Nil)",
        "(= (filt (Cons $x $xs)) (if %s (Cons $x (filt $xs)) (filt $xs)))" % cond,
        "(= (ins $x Leaf) (Node Leaf $x Leaf))",
        "(= (ins $x (Node $l $y $r)) (if (< $x $y) (Node (ins $x $l) $y $r)"
        " (if (> $x $y) (Node $l $y (ins $x $r)) (Node $l $y $r))))",
        "(= (tolist Leaf $acc) $acc)",
        "(= (tolist (Node $l $y $r) $acc) (tolist $l (Cons $y (tolist $r $acc))))",
        "(= (tree Nil $t) $t)",
        "(= (tree (Cons $x $xs) $t) (tree $xs (ins $x $t)))",
        "(= (first (Pair $a $b)) $a)",
        "(= (swap (Pair $a $b)) (Pair $b $a))",
        "(= (tag $x) (if (< $x 0) Neg (if (== $x 0) Zero Pos)))",
        "(= (same-tag $x $y) (== (tag $x) (tag $y)))",
        "(= (unpair $p) (let (Pair $a $b) $p (+ $a $b)))",
        "(= (nth Nil $n) (empty))",
        "(= (nth (Cons $x $xs) $n) (if (== $n 0) $x (nth $xs (- $n 1))))",
    ]
    small = lambda: rng.randint(-20, 20)
    edge = lambda: rng.choice(EDGES + [str(small())])
    queries = [
        "!(len (mk %d))" % rng.randint(0, 300),
        "!(sum (mapf (mk %d)))" % rng.randint(0, 300),
        "!(rev (mk %d))" % rng.randint(0, 12),
        "!(len (rev (mk %d)))" % rng.randint(0, 250),
        "!(filt (mk %d))" % rng.randint(0, 15),
        "!(tolist (tree (mk %d) Leaf) Nil)" % rng.randint(0, 15),
        "!(sum (tolist (tree (mapf (mk %d)) Leaf) Nil))" % rng.randint(0, 200),
        "!(swap (Pair %s %s))" % (rng.choice(["A", "B", "Nil"]), small()),
        "!(first (swap (Pair %d (Cons %d Nil))))" % (small(), small()),
        "!(same-tag %s %s)" % (edge(), edge()),
        "!(unpair (Pair %s %s))" % (edge(), edge()),
        "!(len (Cons 1 (Cons 2 (Cons 3 Nil))))",
        "!(nth (mk %d) %d)" % (rng.randint(0, 20), rng.randint(-1, 22)),
        "!(== (mk %d) (mk %d))" % (rng.randint(0, 3), rng.randint(0, 3)),
        "!(== (tag %d) Pos)" % small(),
        "!(mapf (Cons %s (Cons %s Nil)))" % (edge(), edge()),
    ]
    rng.shuffle(queries)
    return "\n".join(lines + queries) + "\n"


# Programs the native code answers itself, without declining to the
# register code anywhere: lists long enough that the heap is collected many
# times, answers copied out whole.  A decline here is a fault of the native
# tier (a collection that lost a value reads as a mismatch and declines).
SUM = "(= (ordinary-sum $n) (if (<= $n 0) 0 (+ $n (ordinary-sum (- $n 1)))))\n"
STEP = "(= (fold-step $x $acc) (+ $acc $x))\n"
TIERED = [
    ("short-recursion", "petta", SUM + "!(ordinary-sum 100)\n!(ordinary-sum 0)\n", False),
    # Each call makes 30 inner calls and 30 returns. No single invocation
    # reaches a second poll. Credit is spent at the next entry.
    ("below-threshold", "he", SUM + "!(ordinary-sum 30)\n" * 18, False),
    ("repeated-short-he", "he", SUM + "!(ordinary-sum 30)\n" * 19, True),
    ("repeated-short-petta", "petta", SUM + "!(ordinary-sum 30)\n" * 19, True),
    ("long-recursion", "petta", SUM + "!(ordinary-sum 20000)\n", True),
    ("long-recursion-he", "he", SUM + "!(ordinary-sum 20000)\n", True),
    # A sum that is still to be made is both operands of the remainder.
    ("remainder-by-itself", "petta",
     "(= (rest $n $s) (if (== $n 0) $s"
     " (let $m (+ $n 3) (rest (- $n 1) (+ $s (% $m $m))))))\n!(rest 20000 0)\n", True),
    ("step-entered-often", "petta",
     STEP + "!(foldl fold-step (" + " ".join(str(i) for i in range(1, 3001)) + ") 0)\n", False),
]

# PeTTa heads whose parameters have a structure or a function for their type:
# the call that enters such a head is checked, and its loop runs in the image.
# The same image is entered with arguments that meet the type and that miss it.
TYPED = [
    ("typed-function", """(: inc (-> Number Number))
(: flip (-> Bool Bool))
(: app (-> Number (-> Number Number) Number Number))
(= (inc $x) (+ $x 1))
(= (flip $x) (not $x))
(= (app $n $f $acc) (if (== $n 0) $acc (app (- $n 1) $f ($f $acc))))
!(app 10000 inc 0)
!(app 3 flip 0)
!(app 5 inc 9223372036854775805)
""", "10000\n9223372036854775810\n"),
    ("typed-structure", """(: Box (-> Type Type))
(: MkBox (-> $t (Box $t)))
(: carry (-> Number (Box Number) (Box Number)))
(= (carry $n $value) (if (<= $n 0) $value (carry (- $n 1) $value)))
(: twice (-> Number (Box Number) (Box Number)))
(= (twice $n $value) (carry $n (carry $n $value)))
!(carry 1800 (MkBox 4))
!(carry 1800 (MkBox True))
!(carry 1800 (MkBox 5))
!(carry 1800 7)
!(carry 2 (MkBox 6))
!(collapse (carry 3 (MkBox "text")))
!(twice 1500 (MkBox 8))
!(collapse (twice 1500 (MkBox False)))
""", "(MkBox 4)\n(MkBox 5)\n(MkBox 6)\n()\n(MkBox 8)\n()\n"),
]

# Each case must try the optimizer, then allow ordinary calls between
# attempts. A declined input cannot decide another call's result.
RETRY_CASES = [
    ("he", """(: Wrap (-> Number Boxed))
(= (wrap $n $x) (if (== $n 0) (Wrap $x) (wrap (- $n 1) $x)))
!(collapse (wrap 1800 5))
!(collapse (wrap 50 True))
!(collapse (wrap 50 1))
!(collapse (wrap 50 2))
""", "a constructor's arguments are outside its declared type"),
    ("petta", """(= (inc $x) (+ $x 1))
(= (apply-one $f $x) ($f $x))
(= (sum-many $n $a)
   (if (<= $n 0) $a (sum-many (- $n 1) (+ $a (apply-one inc 1)))))
!(sum-many 65 0)
!(apply-one Box 42)
""", "a bound head is not data"),
    ("relay", """(= (speak $x) (repr $x))
(= (repeat $n)
   (if (<= $n 0) 7 (let $s (speak $n) (repeat (- $n 1)))))
!(repeat 65)
""", "equation body is outside the pure machine fragment"),
]

# Lowering a binding changes both the register program and its native
# image. Check concrete answers as well as agreement between the two.
LET_CASES = [
    ("receive-call", """(= (gap $x) (+ $x 7))
(= (iter $n $a)
   (if (<= $n 0) $a (let $b (gap $a) (iter (- $n 1) $b))))
!(iter 2048 3)
!(iter 0 42)
""", (14339, 42)),
    ("receive-branch", """(= (choose $x)
   (let* (($y (if (> $x 0) (+ $x 2) (- $x 2))) ($z (* $y 3))) (- $z $y)))
!(choose 19)
!(choose -3)
""", (42, -10)),
    ("compare", """(= (meet $a $b) (let $a $b 42))
!(meet 1 1)
!(meet 1 2)
!(meet True 1)
!(meet (pair 2 3) (pair 2 3))
!(meet (pair 2 3) (pair 2 4))
""", (42, 42)),
    ("unused", """(= (accept 0) 10)
(= (always $x) (let $unused (accept $x) 42))
!(always 0)
!(always 1)
!(always 0)
""", (42, 42)),
]
PICK = """(= (pick $a $b $n) (if (<= $n 0) $a (pick $b $a (- $n 1))))
!(pick (Left (Payload A)) (Right (Payload B)) 0)
!(pick (Left (Payload A)) (Right (Payload B)) 1)
!(pick 7 15 1)
!(pick (Left (Payload C)) (Right (Payload D)) 2)
!(pick (Left (Payload A)) (Right (Payload B)) 3)
"""

# Each case must reach the native compiler. Shape tests and equality need
# expression contents, so those images must use the existing heap format.
BORROWING = [
    ("pick-he", "he", PICK, 4),
    ("pick-petta", "petta@1.0.6", PICK, 4),
    ("open-expression", "he", """(= (second (Pair $a $b)) $b)
!(second (Pair (Tree A) (Tree B)))
""", 0),
    ("compare-expression", "petta@1.0.6", """(= (same-value $a $b) (== $a $b))
!(same-value (Tree A) (Tree A))
!(same-value (Tree A) (Tree B))
""", 0),
    ("build-expression", "he", """(= (wrap $x) (Box $x))
!(wrap (Tree A))
""", 0),
]

SCALAR_SLOTS = [
    ("parallel-tail", """(= (finish $a $b) (- $a $b))
(= (walk $n $a $b)
   (if (<= $n 5) (finish $a $b) (walk (- $n 1) $b (+ $n $a))))
!(walk 1800 17 42)
!(walk 18 123 456)
"""),
    ("late-bignum", """(= (accumulate $n $delta $a)
   (if (<= $n 0) $a (accumulate (- $n 1) $delta (+ $a $delta))))
!(accumulate 30 1 9223372036854775801)
!(accumulate 30 -1 -9223372036854775801)
"""),
    ("held-value", """(= (carry $n $value)
   (if (<= $n 0) $value (carry (- $n 1) $value)))
!(carry 1800 (Payload (Leaves Left Right)))
!(carry 1800 15)
"""),
]

STRUCTURAL_LOOP = """(= (walk $n $box $acc)
   (if (<= $n 0) $acc
       (let (Wrapped $item) $box (walk (- $n 1) $box (+ $acc $item)))))
!(walk 1800 (Wrapped 4) 0)
"""

TAIL_HANDOFFS = [
    ("native-tail-answer", """(= (carry $n $left $right)
   (if (<= $n 0) $left (carry (- $n 1) $right $left)))
!(carry 5001 (Payload (Leaves Left)) (Payload (Leaves Right)))
""", True),
    ("native-tail-refusal", """(= (accumulate $n $a)
   (if (<= $n 0) $a (accumulate (- $n 1) (+ $a 1))))
!(accumulate 5000 9223372036854774300)
""", False),
]

ANSWERED = [
    """(= (app Nil $ys) $ys)
(= (app (Cons $x $xs) $ys) (Cons $x (app $xs $ys)))
(= (rvs Nil) Nil)
(= (rvs (Cons $x $xs)) (app (rvs $xs) (Cons $x Nil)))
(= (count Nil $acc) $acc)
(= (count (Cons $x $xs) $acc) (count $xs (+ $acc 1)))
(= (mk $n) (if (> $n 0) (Cons $n (mk (- $n 1))) Nil))
!(count (rvs (mk 400)) 0)
""",
    """(= (mk $n) (if (> $n 0) (Cons (% (* $n 7919) 1000) (mk (- $n 1))) Nil))
(= (total Nil $acc) $acc)
(= (total (Cons $x $xs) $acc) (total $xs (+ $acc $x)))
(= (mapf Nil) Nil)
(= (mapf (Cons $x $xs)) (Cons (- (* 3 $x) 1) (mapf $xs)))
(= (filt Nil) Nil)
(= (filt (Cons $x $xs)) (if (> $x 500) (Cons $x (filt $xs)) (filt $xs)))
!(total (filt (mapf (mk 50000))) 0)
""",
    """(= (mk $n) (if (> $n 0) (Cons (% (* $n 7919) 1009) (mk (- $n 1))) Nil))
(= (ins $x Leaf) (Node Leaf $x Leaf))
(= (ins $x (Node $l $y $r)) (if (< $x $y) (Node (ins $x $l) $y $r) (if (> $x $y) (Node $l $y (ins $x $r)) (Node $l $y $r))))
(= (tree Nil $t) $t)
(= (tree (Cons $x $xs) $t) (tree $xs (ins $x $t)))
(= (tolist Leaf $acc) $acc)
(= (tolist (Node $l $y $r) $acc) (tolist $l (Cons $y (tolist $r $acc))))
(= (rvs-acc Nil $acc) $acc)
(= (rvs-acc (Cons $x $xs) $acc) (rvs-acc $xs (Cons $x $acc)))
!(rvs-acc (tolist (tree (mk 3000) Leaf) Nil) Nil)
""",
    """(= (swap (Pair $a $b)) (Pair $b $a))
(= (unpair $p) (let (Pair $a $b) $p (+ $a $b)))
(= (tag $x) (if (< $x 0) Neg (if (== $x 0) Zero Pos)))
(= (pairs $n) (if (> $n 0) (Cons (Pair $n (tag (- $n 5))) (pairs (- $n 1))) Nil))
(= (firsts Nil) Nil)
(= (firsts (Cons (Pair $a $b) $rest)) (Cons (swap (Pair $b $a)) (firsts $rest)))
!(unpair (Pair 20 22))
!(firsts (pairs 8))
!(swap (Pair A (Cons 1 Nil)))
""",
]


def staged_operands():
    """Rotate a tail call's operands and read them back with repetition."""
    lines, answers = [], []
    for n in (1, 2, 3, 15, 16, 17, 64):
        names = [f"$p{i}" for i in range(n)]
        params = " ".join(names)
        tail = " ".join(names[-1:] + names[:-1])
        fields = " ".join(names[::-1] + names[:1])
        lines.append(f"(= (record{n} {params}) (Report {fields}))")
        lines.append(f"(= (shift{n} {params}) (record{n} {tail}))")
        args = [str(i + 1) for i in range(n)]
        lines.append(f"!(shift{n} {' '.join(args)})")
        moved = args[-1:] + args[:-1]
        answers.append("(Report " + " ".join(moved[::-1] + moved[:1]) + ")")
    return "\n".join(lines) + "\n", answers


def check_guard_delivery(cetta):
    """A Boolean operation and a forwarded comparison both stay prepared."""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    path = os.path.join(root, "benchmarks", "compiled", "guard_delivery.metta")
    for mode in ("0", "eager"):
        env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1", CETTA_PREPARED_PURE_NATIVE=mode)
        result = subprocess.run([cetta, "--lang", "he", path], env=env,
                                capture_output=True, text=True, timeout=HANGS)
        if (result.returncode or result.stdout != "[100003]\n[100007]\n"
                or "the HE marks of its answers are not decided" in result.stderr
                or "runtime decline" in result.stderr
                or result.stderr.count("bodies lowered to register code") < 2
                or (mode == "eager" and "register code lowered to native code" not in result.stderr)):
            print(f"FAIL: HE Boolean delivery ({mode}): {result.stdout!r} {result.stderr[:300]!r}")
            return False
    return True


def run(cetta, path, lang, native, extra=(), scalar_slots=None):
    env = dict(os.environ)
    env["CETTA_PREPARED_PURE_DEBUG"] = "1"
    env["CETTA_PREPARED_PURE_NATIVE"] = "eager" if native else "0"
    if scalar_slots is not None:
        env["CETTA_PREPARED_SCALAR_SLOTS"] = str(int(scalar_slots))
    result = subprocess.run([cetta, "--lang", lang, *extra, path], env=env,
                            capture_output=True, text=True, timeout=HANGS)
    lowered = result.stderr.count("register code lowered to native code")
    borrowed = result.stderr.count("native: borrowed entry term")
    unboxed = sum(int(line.rsplit(" ", 1)[1]) for line in result.stderr.splitlines()
                  if line.startswith("prepared-pure register: unboxed tail steps "))
    return result.returncode, result.stdout, lowered, borrowed, unboxed


def compare(args, work, index, lang, source):
    """One random program natively and on its register code: a report of the
    difference or None, and the number of native images."""
    path = os.path.join(work, "p%d.metta" % index)
    with open(path, "w") as handle:
        handle.write(source)
    native = run(args.cetta, path, lang, True)
    reference = run(args.cetta, path, lang, False)
    if native[:2] != reference[:2]:
        return ("FAIL: program %d (--lang %s): the native image and the register "
                "code differ\n%s\n--- register code\n%s--- native\n%s"
                % (index, lang, source, reference[1], native[1])), native[2]
    if args.scalar_slots:
        boxed = run(args.cetta, path, lang, False, scalar_slots=False)
        if boxed[:2] != reference[:2]:
            return ("FAIL: program %d (--lang %s): scalar slot readback differs\n%s\n"
                    "--- boxed\n%s--- unboxed\n%s"
                    % (index, lang, source, boxed[1], reference[1])), native[2]
    return None, native[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("cetta")
    parser.add_argument("--programs", type=int, default=200)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--borrowed-entry", action="store_true",
                        help="require borrowed entries in a term-loan build")
    parser.add_argument("--scalar-slots", action="store_true",
                        help="compare boxed and unboxed execution in a scalar-slot build")
    args = parser.parse_args()
    if not check_guard_delivery(args.cetta):
        return 1
    rng = random.Random(args.seed)
    lowered = {"he": 0, "petta": 0, "relay": 0, "terms": 0}
    with tempfile.TemporaryDirectory() as work:
        programs = []
        for index in range(args.programs):
            terms = index % 2 == 1
            source = term_program(rng) if terms else program(rng)
            lang = "he" if terms else {6: "petta", 2: "relay"}.get(index % 8, "he")
            programs.append((index, lang, source))
        with concurrent.futures.ThreadPoolExecutor(WORKERS) as pool:
            outcomes = pool.map(lambda case: compare(args, work, *case), programs)
            for (index, lang, _), (difference, images) in zip(programs, outcomes):
                if difference:
                    pool.shutdown(cancel_futures=True)
                    print(difference)
                    return 1
                lowered["terms" if index % 2 == 1 else lang] += images
        # A two-operand instruction and a call wider than the inline
        # staging area both read all their inputs before reusing a slot.
        source, answers = staged_operands()
        path = os.path.join(work, "operands.metta")
        with open(path, "w") as handle:
            handle.write(source)
        for lang in ("he", "petta", "relay"):
            expected = "".join(f"{v}\n" if lang == "petta" else f"[{v}]\n"
                               for v in answers)
            for mode in ("0", "eager"):
                env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1",
                           CETTA_PREPARED_PURE_NATIVE=mode)
                result = subprocess.run([args.cetta, "--lang", lang, path], env=env,
                                        capture_output=True, text=True, timeout=HANGS)
                if (result.returncode or result.stdout != expected
                        or result.stderr.count("bodies lowered to register code") < len(answers)):
                    print(f"FAIL: operand staging ({lang}, {mode}): {result.stdout!r}")
                    return 1
        for name, source, values in LET_CASES:
            path = os.path.join(work, name + ".metta")
            with open(path, "w") as handle:
                handle.write(source)
            for lang in ("he", "petta", "relay"):
                # Relay shadows a name already in scope. Its source checker
                # leaves this case on the ordinary evaluator.
                answers = values
                if name == "compare" and lang == "relay":
                    answers = (42,) * 5
                if name == "unused" and lang != "petta":
                    answers = (42,) * 3
                expected = "".join(f"{n}\n" if lang == "petta" else f"[{n}]\n"
                                   for n in answers)
                native = run(args.cetta, path, lang, True)
                reference = run(args.cetta, path, lang, False)
                required = name != "compare" or lang != "relay"
                if (native[:2] != (0, expected) or native[:2] != reference[:2]
                        or (required and not native[2])):
                    print(f"FAIL: let {name} ({lang}): expected {expected!r}, "
                          f"register {reference!r}, native {native!r}")
                    return 1
        for index, source in enumerate(ANSWERED):
            path = os.path.join(work, "answered%d.metta" % index)
            with open(path, "w") as handle:
                handle.write(source)
            env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1",
                       CETTA_PREPARED_PURE_NATIVE="eager")
            result = subprocess.run([args.cetta, "--lang", "he", path], env=env,
                                    capture_output=True, text=True, timeout=HANGS)
            reference = run(args.cetta, path, "he", False)
            if (result.returncode, result.stdout) != reference[:2] or \
                    "run declined" in result.stderr or \
                    "register code lowered to native code" not in result.stderr:
                print("FAIL: answered program %d: the native code did not answer it alone"
                      % index)
                print(source)
                print("--- register code\n%s--- native\n%s" % (reference[1], result.stdout))
                print("\n".join(l for l in result.stderr.splitlines() if "native" in l))
                return 1
        # Checked signed arithmetic overflow is a per-call decline only: an
        # overflowing call falls back to exact bigint arithmetic, and a
        # subsequent in-range call on the same prepared function still runs
        # natively without recompiling or declining.
        overflow_path = os.path.join(work, "overflow_per_call.metta")
        with open(overflow_path, "w") as handle:
            handle.write(
                "(= (add-pair $x $y) (+ $x $y))\n"
                "!(add-pair 10 20)\n"
                "!(add-pair 9223372036854775807 3)\n"
                "!(add-pair 40 2)\n"
            )
        for lang, expected_out in (
            ("petta", "30\n9223372036854775810\n42\n"),
            ("he", "[30]\n[9223372036854775810]\n[42]\n"),
        ):
            env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1",
                       CETTA_PREPARED_PURE_NATIVE="eager")
            result = subprocess.run([args.cetta, "--lang", lang, overflow_path], env=env,
                                    capture_output=True, text=True, timeout=HANGS)
            if (result.returncode != 0 or result.stdout != expected_out or
                    result.stderr.count("register code lowered to native code") != 1 or
                    result.stderr.count("run declined: signed arithmetic overflowed 64-bit word") != 1 or
                    result.stderr.count("run declined") != 1):
                print(f"FAIL: overflow per-call decline (--lang {lang})")
                print(f"--- stdout\n{result.stdout}--- stderr\n{result.stderr}")
                return 1
        for name, source, answers in TYPED:
            path = os.path.join(work, name + ".metta")
            with open(path, "w") as handle:
                handle.write(source)
            native = run(args.cetta, path, "petta", True)
            reference = run(args.cetta, path, "petta", False)
            if native[:2] != (0, answers) or reference[:2] != (0, answers) or native[2] == 0:
                print(f"FAIL: {name}: {native[2]} native images; expected\n{answers}"
                      f"--- register code\n{reference[1]}--- native\n{native[1]}")
                return 1
        for name, lang, source, expected in BORROWING:
            if not args.borrowed_entry:
                expected = 0
            path = os.path.join(work, name + ".metta")
            with open(path, "w") as handle:
                handle.write(source)
            native = run(args.cetta, path, lang, True)
            reference = run(args.cetta, path, lang, False)
            if native[:2] != reference[:2] or native[2] == 0 or native[3] != expected:
                print(f"FAIL: {name}: expected {expected} borrowed entries, saw {native[3]} "
                      f"across {native[2]} lowered images")
                print(f"--- register code\n{reference[1]}--- native\n{native[1]}")
                return 1
            native_cut = run(args.cetta, path, lang, True, ("--fuel", "8"))
            reference_cut = run(args.cetta, path, lang, False, ("--fuel", "8"))
            if native_cut[:2] != reference_cut[:2] or native_cut[3] != 0:
                print(f"FAIL: {name}: borrowed entry changed finite-fuel evaluation")
                return 1
        if args.scalar_slots:
            for name, source in SCALAR_SLOTS:
                path = os.path.join(work, name + ".metta")
                with open(path, "w") as handle:
                    handle.write(source)
                for lang in ("he", "petta@1.0.6"):
                    boxed = run(args.cetta, path, lang, False, scalar_slots=False)
                    unboxed = run(args.cetta, path, lang, False, scalar_slots=True)
                    if boxed[:2] != unboxed[:2] or boxed[4] != 0 or unboxed[4] == 0:
                        print(f"FAIL: {name} (--lang {lang}): unboxed path or readback")
                        print(f"--- boxed\n{boxed[1]}--- unboxed\n{unboxed[1]}")
                        return 1
                    boxed = run(args.cetta, path, lang, False, ("--fuel", "16"), False)
                    unboxed = run(args.cetta, path, lang, False, ("--fuel", "16"), True)
                    if boxed[:2] != unboxed[:2] or unboxed[4] != 0:
                        print(f"FAIL: {name} (--lang {lang}): unboxed path changed the finite cut")
                        return 1
            structural = os.path.join(work, "structural-loop.metta")
            with open(structural, "w") as handle:
                handle.write(STRUCTURAL_LOOP)
            for lang in ("he", "petta@1.0.6"):
                boxed = run(args.cetta, structural, lang, False, scalar_slots=False)
                unboxed = run(args.cetta, structural, lang, False, scalar_slots=True)
                if boxed[:2] != unboxed[:2] or unboxed[4] != 0 or "7200" not in boxed[1]:
                    print(f"FAIL: structural loop (--lang {lang}): scalar admission")
                    return 1
            for name, source, answered in TAIL_HANDOFFS:
                path = os.path.join(work, name + ".metta")
                with open(path, "w") as handle:
                    handle.write(source)
                for lang in ("he", "petta@1.0.6"):
                    reference = run(args.cetta, path, lang, False, scalar_slots=False)
                    env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1",
                               CETTA_PREPARED_PURE_NATIVE="by-work",
                               CETTA_PREPARED_SCALAR_SLOTS="1")
                    auto = subprocess.run([args.cetta, "--lang", lang, path], env=env,
                                          capture_output=True, text=True, timeout=HANGS)
                    expected = ("native: reached tail entry" if answered
                                else "native: run declined")
                    if ((auto.returncode, auto.stdout) != reference[:2]
                            or auto.stderr.count(expected) != 1
                            or "register: unboxed tail steps " not in auto.stderr
                            or "native: restarting root" in auto.stderr):
                        print(f"FAIL: {name} (--lang {lang}): reached native handoff")
                        print(f"--- boxed\n{reference[1]}--- automatic\n{auto.stdout}")
                        print(auto.stderr)
                        return 1
                    reference = run(args.cetta, path, lang, False, ("--fuel", "24"), False)
                    auto = subprocess.run([args.cetta, "--lang", lang, "--fuel", "24", path],
                                          env=env, capture_output=True, text=True, timeout=HANGS)
                    if ((auto.returncode, auto.stdout) != reference[:2]
                            or "reached tail entry" in auto.stderr
                            or "register code lowered to native code" in auto.stderr):
                        print(f"FAIL: {name} (--lang {lang}): finite native handoff")
                        return 1
    for kind, count in lowered.items():
        if count == 0:
            print("FAIL: no %s program was lowered to native code" % kind)
            return 1
    with tempfile.TemporaryDirectory(prefix="cetta-native-tier-") as work:
        for lang, source, refusal in RETRY_CASES:
            path = os.path.join(work, "retry-" + lang + ".metta")
            with open(path, "w") as handle:
                handle.write(source)
            env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1",
                       CETTA_PREPARED_PURE_NATIVE="by-work")
            command = [args.cetta, "--lang", lang, path]
            auto = subprocess.run(command, env=env, capture_output=True,
                                  text=True, timeout=HANGS)
            env["CETTA_PREPARED_PURE_REFERENCE"] = "1"
            ordinary = subprocess.run(command, env=env, capture_output=True,
                                      text=True, timeout=HANGS)
            attempts = auto.stderr.count(refusal)
            if (auto.returncode or ordinary.returncode or not ordinary.stdout
                    or auto.stdout != ordinary.stdout or not 1 <= attempts <= 24):
                print(f"FAIL: retry ({lang}): {attempts} refusals, "
                      f"ordinary {ordinary.stdout!r}, automatic {auto.stdout!r}")
                return 1
            if lang == "he" and ("outside the native fragment" not in auto.stderr
                                 or "native: restarting root" in auto.stderr):
                print("FAIL: HE should resume the current frame on compiler refusal")
                return 1
        for name, lang, source, compiled in TIERED:
            path = os.path.join(work, name + ".metta")
            with open(path, "w") as handle:
                handle.write(source)
            env = dict(os.environ, CETTA_PREPARED_PURE_DEBUG="1")
            env.pop("CETTA_PREPARED_PURE_NATIVE", None)
            result = subprocess.run([args.cetta, "--lang", lang, path],
                                    env=env, capture_output=True, text=True, timeout=HANGS)
            reference = run(args.cetta, path, lang, False)
            lowered_here = "register code lowered to native code" in result.stderr
            if (result.returncode, result.stdout) != reference[:2] or lowered_here != compiled:
                print("FAIL: tier %s: %s, answering %s" % (
                    name, "compiled" if lowered_here else "not compiled",
                    "alike" if (result.returncode, result.stdout) == reference[:2]
                    else "otherwise than its register code"))
                return 1
    print("PASS: %d random programs answer alike natively and on the register code "
          "(lowered to native code: integers %d in HE, %d in PeTTa, %d in Relay; terms %d); "
          "short runs stay on the register code, long ones and repeated short ones are compiled; "
          "plain bindings reach native code; "
          "entry transport agrees on structural observations and finite fuel"
          % (args.programs, lowered["he"], lowered["petta"], lowered["relay"], lowered["terms"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
