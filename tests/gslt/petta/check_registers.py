#!/usr/bin/env python3
"""Functions of whole numbers as programs of the processor.

    check_registers.py CETTA LOWER_WORDS TISARUN [COUNT [SEED]]

lib/gslt_registers.metta makes a kernel of an equation, by the definition
langdef/basis/Registers.module, and LOWER_WORDS makes t-ISA of the kernel. TISARUN runs
that on its reference machine and on the processor and compares both with what is wanted.
What is wanted says the small model here. It evaluates the equation turn by turn with
Python's integers and knows nothing of the definition: the answer, the parameters after a
given number of turns, that a result is no signed 64-bit word, or that the turn comes to
something that only the language knows. A function that needs the value of a call of itself
has a stack. Its runs also end after every few turns and go on, in a program made with cc,
and have to come to the same.

Then PeTTa is the judge: every call comes to the same, a value or an error, whether PeTTa
runs the function or (registers:native f n) has put it on the processor.
"""
import os
import random
import re
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
LEAST, MOST = -2**63, 2**63 - 1
sys.setrecursionlimit(30000)
threading.stack_size(256 << 20)  # the model recurses as the functions do
FIXED = [
    ("(= (count $n $s) (if (== $n 0) $s (count (- $n 1) (+ $s $n))))", "", [(10, 0), (0, 7), (3, MOST - 4), (3, MOST - 5), (-1, 0)]),
    ("(= (swap $a $b $n) (if (== $n 0) $a (swap $b $a (- $n 1))))", "", [(7, 9, 5), (7, 9, 4)]),
    # three values in a circle beside one that nobody reads
    ("(= (round $a $b $c $n) (if (< $n 1) (- $a $b) (round $b $c $a (- $n 1))))", "", [(1, 20, 300, k) for k in range(4)]),
    ("(= (fib $a $b $n) (if (< $n 1) $a (let $c (+ $a $b) (fib $b $c (- $n 1)))))", "", [(0, 1, 50), (0, 1, 92), (0, 1, 93)]),
    ("(= (gcd $a $b) (if (== $a $b) $a (if (< $a $b) (gcd $a (- $b $a)) (gcd (- $a $b) $b))))", "", [(1071, 462), (17, 5)]),
    ("(= (power $x $n $r) (if (<= $n 0) $r (power $x (- $n 1) (* $r $x))))", "", [(-2, 63, 1), (-2, 64, 1), (3, 39, 1), (3, 40, 1)]),
    ("(= (sides $x $y) (if (> $x $y) (let* (($d (- $x $y)) ($e (* $d $d))) (sides (- $x $e) $e)) (if (>= $x -5) $x -9)))", "",
     [(5, 1), (0, -3), (-3, 4), (-8, 0), (MOST, -1)]),
    # nothing changes, so it goes on for as long as somebody pays
    ("(= (stays $x $y) (if (== $x $y) 1 (stays $x $y)))", "", [(1, 2), (2, 2)]),
    # helpers in operands, in a condition, one inside of the other
    ("(= (top $n $m) (if (and (> $n 0) (not (== $m 7))) (top (- $n 1) (larger $m (larger $n 3))) $m))",
     "(= (larger $a $b) (if (< $a $b) $b $a))", [(9, 4), (2, 1), (3, 7), (0, 0)]),
    ("(= (near $n $m) (if (or (< (apart $n $m) 3) (== $n 0)) (apart $m $n) (near (- $n (twice 1)) (+ $m 1))))",
     "(= (apart $a $b) (let $d (- $a $b) (if (< $d 0) (- 0 $d) $d))) (= (twice $a) (+ $a $a))", [(20, 1), (1, 20), (5, 5)]),
    # what only the language knows: the last turn, a value on one side of a choice, a call of itself that is not last
    ("(= (loud $n) (if (== $n 0) (println! done) (loud (- $n 1))))", "", [(3,), (0,)]),
    ("(= (half $x $n) (if (== $n 0) $x (half (if (< $x 100) (+ $x $x) (/ $x 2)) (- $n 1))))", "", [(30, 1), (30, 2), (30, 3), (101, 1)]),
    # quotients that are whole numbers, that are not, by zero, and the one that is no word; remainders with the divisor's sign
    ("(= (quot $a $b $n) (if (== $n 0) $a (quot (/ $a $b) $b (- $n 1))))", "", [(8, 2, 3), (7, 2, 1), (5, 0, 1), (-9, 3, 1), (LEAST, -1, 1), (LEAST, 1, 2), (MOST, -1, 1)]),
    ("(= (euclid $a $b) (if (== $b 0) $a (euclid $b (% $a $b))))", "", [(1071, 462), (-1071, 462), (1071, -462), (5, 0), (LEAST, -1), (LEAST, 3)]),
    ("(= (digits $n $k) (if (== $n 0) $k (digits (/ (- $n (% $n 10)) 10) (+ $k 1))))", "", [(12345, 0), (0, 3), (-7, 0), (MOST, 0)]),
    ("(= (bounds $n $a $b) (if (== $n 0) (- $a $b) (bounds (- $n 1) (max $a (- $n 5)) (min $b (abs-math (- $n 9))))))", "", [(20, 0, 0), (3, -9, 9), (0, 1, 2), (1, 5, LEAST)]),
    ("(= (constant $n $s) (if (== $n 0) $s (constant (- $n 1) (+ (% $s 7) (+ (% $s -5) (+ (% $s 1) (+ (% $s -1) (- (/ $s 1) (/ $s -1)))))))))", "", [(1, 100), (3, -13), (2, 6), (1, LEAST)]),
    ("(= (odd $n) (if (== $n 0) 1 (seen (odd (- $n 1)))))", "", [(0,), (1,)]),
    ("(= (big $x) (if (== $x 0) 0 (big 9223372036854775808)))", "", [(0,), (1,)]),
]
# With a stack
CALLS = [
    ("(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))", "", [(0,), (1,), (2,), (9,), (12,)]),
    ("(= (ack $m $n) (if (== $m 0) (+ $n 1) (if (== $n 0) (ack (- $m 1) 1) (ack (- $m 1) (ack $m (- $n 1))))))", "", [(0, 3), (1, 2), (2, 3), (2, 0)]),
    ("(= (product $n) (if (== $n 0) 1 (* $n (product (- $n 1)))))", "", [(0,), (5,), (20,), (21,)]),
    # three calls, one inside of another, names from before and between them
    ("(= (tak $x $y $z) (if (< $y $x) (tak (tak (- $x 1) $y $z) (tak (- $y 1) $z $x) (tak (- $z 1) $x $y)) $z))", "", [(7, 4, 1), (3, 5, 1)]),
    # a call in a condition, on one side of a choice, and in what a helper gets
    ("(= (odd $n $k) (if (< $n 1) $k (let $a (if (< (odd (- $n 2) 1) $k) (odd (- $n 1) (+ $k 1)) (- $k $n)) (larger $a (+ $n (odd (- $n 3) $a))))))",
     "(= (larger $a $b) (if (< $a $b) $b $a))", [(0, 3), (4, 1), (7, 2), (9, 0)]),
    # a name that is read once, and one after it that is read again behind the call
    ("(= (kept $n $k) (if (< $n 1) $k (let $p (+ $k 1) (let $q (+ $p $n) (let $a (kept (- $n 1) $q) (- $a (+ $q $q)))))))", "", [(0, 5), (1, 5), (4, -2)]),
    # a sum that is no word, needed only behind the call
    ("(= (early $n $k) (if (< $n 1) 0 (let $x (+ $k 1) (let $y (early (- $n 1) 0) (+ $x $y)))))", "", [(3, 4), (100, MOST), (0, MOST)]),
    # the place behind a call lies under seventy choices
    ("(= (under $n) (if (== $n 0) 0 " + "".join(f"(if (== $n {k}) {k} " for k in range(1000, 1070)) + "(+ 1 (under (- $n 1)))" + ")" * 72, "", [(0,), (3,), (1003,), (1071,)]),
    # the language's own word behind a call
    ("(= (told $n) (if (< $n 1) 0 (let $a (told (- $n 1)) (if (== $a 3) (seen $a) (+ $a 1)))))", "", [(0,), (3,), (4,)]),
]
# Here nothing can be done: another call around its own, a pattern, one parameter twice.
NOT_THESE = [
    "(= (len $xs) (if (== $xs ()) 0 (+ 1 (len (cdr-atom $xs)))))",
    "(= (shows $x) (let $y (println! $x) (+ $x 1)))",
    "(= (twins $x $x) (twins 1 $x))",
]

# ---- the model ----
class NoWord(Exception): pass
class Unknown(Exception): pass
class TooMuch(Exception): pass


def read(text):
    stack = [[]]
    for token in text.replace("(", " ( ").replace(")", " ) ").split():
        if token == "(": stack.append([])
        elif token == ")": stack[-2].append(stack.pop())
        else: stack[-1].append(int(token) if token.lstrip("-").isdigit() else token)
    return stack[0][0]


def number(me, term, known):
    if isinstance(term, int):
        if not LEAST <= term <= MOST: raise Unknown
        value = term
    elif isinstance(term, str):
        if term not in known: raise Unknown
        value = known[term]
    elif term and term[0] in ("+", "-", "*") and len(term) == 3:
        a, b = number(me, term[1], known), number(me, term[2], known)
        value = a + b if term[0] == "+" else a - b if term[0] == "-" else a * b
    elif term and term[0] in ("/", "%") and len(term) == 3:
        a, b = number(me, term[1], known), number(me, term[2], known)
        if b == 0 or (term[0] == "/" and a % b): raise Unknown
        value = a // b if term[0] == "/" else a % b
    elif term and term[0] in ("max", "min", "abs-math"):
        value = {"max": max, "min": min, "abs-math": abs}[term[0]](*(number(me, a, known) for a in term[1:]))
    else: return me.value(term, known)
    if not LEAST <= value <= MOST: raise NoWord
    return value


def holds(me, term, known):
    if not isinstance(term, list): raise Unknown
    if term[0] == "and": return holds(me, term[1], known) & holds(me, term[2], known)
    if term[0] == "or": return holds(me, term[1], known) | holds(me, term[2], known)
    if term[0] == "not": return not holds(me, term[1], known)
    if term[0] not in ("==", "<", "<=", ">", ">="): raise Unknown
    a, b = number(me, term[1], known), number(me, term[2], known)
    return {"==": a == b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[term[0]]


class Function:
    def __init__(self, text, others):
        _, (self.name, *self.parameters), self.body = read(text)
        self.helpers = {head[0]: (head[1:], body) for _, head, body in read(f"({others})")}
        self.calls = self.depth = 0

    def one_turn(self, term, known):
        """The answer, or the operands of the next turn as a list."""
        while isinstance(term, list):
            if term[0] == "if": term = term[2] if holds(self, term[1], known) else term[3]
            elif term[0] == "let": known, term = {**known, term[1]: number(self, term[2], known)}, term[3]
            elif term[0] == "let*":
                for x, a in term[1]: known = {**known, x: number(self, a, known)}
                term = term[2]
            elif term[0] == self.name and len(term) - 1 == len(self.parameters): return [number(self, a, known) for a in term[1:]]
            elif term[0] in self.helpers and len(term) - 1 == len(self.helpers[term[0]][0]):
                parameters, body = self.helpers[term[0]]
                known, term = dict(zip(parameters, [number(self, a, known) for a in term[1:]])), body
            elif term[0] in ("+", "-", "*", "/", "%", "max", "min", "abs-math"): break
            else: raise Unknown
        return number(self, term, known)

    def value(self, term, known):
        """The value of a term with all calls of the function in it."""
        self.depth += 1
        now = self.one_turn(term, known)
        while not isinstance(now, int):
            self.calls += 1
            if self.calls > 5000 or self.depth > 300: raise TooMuch
            now = self.one_turn(self.body, dict(zip(self.parameters, now)))
        self.depth -= 1
        return now

    def run(self, values, allowance):
        """(OUTCOME, RETURNED, FRAME) after at most ALLOWANCE turns. A function with a stack runs to its end."""
        now = list(values)
        for _ in range(allowance):
            try: next_one = self.one_turn(self.body, dict(zip(self.parameters, now)))
            except NoWord: return 5, 5, list(values)
            except Unknown: return 1, 2, list(values)
            if isinstance(next_one, int): return 1, 0, [next_one, *values[1:]]
            now = next_one
        return 1, 1, now


# ---- random functions ----
# A function that the program has and the definition does not know, nor the model here
SEEN = ["(= (seen $a) (cons-atom seen ($a)))", "(= (seen $a $b) (cons-atom seen ($a $b)))"]
HELPERS = ["(= (larger $a $b) (if (< $a $b) $b $a))", "(= (next $a) (+ $a 1))",
           "(= (apart $a $b) (let $d (- $a $b) (if (< $d 0) (- 0 $d) $d)))", "(= (between $a $b $c) (larger $a (- $b (next $c))))"]


def random_function(rng, name, knows):
    """With KNOWS all is arithmetic, up to the last word. Otherwise the numbers stay small, and there are things
    that only the language knows. So one run never meets both, in an order that would be the model's."""
    parameters = ["$" + c for c in "abcdefghijkl"[:rng.choice([1, 2, 2, 3, 3, 4, 4, 5, 9, 12])]]
    fresh = iter("pqrstuvw")
    numbers = [0, 1, 2, -1, 3, -7, 100, LEAST, MOST] if knows else [0, 1, 2, -1, 3, -7]

    def term(known, depth):
        r = rng.random()
        if depth == 0 or r < 0.3: return rng.choice(known) if rng.random() < 0.7 else str(rng.choice(numbers))
        if r < 0.45:
            helper, count = rng.choice([("larger", 2), ("next", 1), ("apart", 2), ("between", 3)])
            return f"({' '.join([helper, *(term(known, depth - 1) for _ in range(count))])})"
        if r < 0.52: return f"(if {condition(known, 1)} {term(known, depth - 1)} {term(known, depth - 1)})"
        if r < 0.62 and not knows: return f"({rng.choice(['seen ', name + ' '])}{term(known, 0)} 2)"
        if r < 0.72 and not knows: return f"({rng.choice('/%%')} {term(known, depth - 1)} {rng.choice([term(known, 0), '2', '3', '-2', '1', '-1'])})"
        return f"({rng.choice('++--*' if knows else '+-')} {term(known, depth - 1)} {term(known, depth - 1)})"

    def condition(known, depth):
        r = rng.random()
        if depth and r < 0.15: return f"(not {condition(known, depth - 1)})"
        if depth and r < 0.35: return f"({rng.choice(['and', 'or'])} {condition(known, depth - 1)} {condition(known, depth - 1)})"
        return f"({rng.choice(['==', '<', '<=', '>', '>='])} {term(known, 1)} {term(known, 1)})"

    def body(known, depth):
        r = rng.random()
        if depth and r < 0.45: return f"(if {condition(known, 1)} {body(known, depth - 1)} {body(known, depth - 1)})"
        if depth and r < 0.6:
            x = "$" + next(fresh, "z")
            return f"(let {x} {term(known, 2)} {body([*known, x], depth - 1)})"
        if r < 0.7: return term(known, 2)
        return "(" + " ".join([name, *(term(known, rng.choice([0, 1, 1, 2])) for _ in parameters)]) + ")"

    return f"(= ({' '.join([name, *parameters])}) {body(parameters, 3)})"


def random_calls(rng, name):
    """Its first parameter goes down with every call."""
    parameters = ["$" + c for c in "nabcdefgh"[:rng.choice([1, 2, 3, 3, 4, 9])]]
    fresh = iter("pqrstuvw")
    left = [3]

    def call(known, depth):
        left[0] -= 1
        return f"({' '.join([name, f'(- $n {rng.choice([1, 1, 2])})', *(term(known, depth) for _ in parameters[1:])])})"

    def term(known, depth):
        r = rng.random()
        if left[0] > 0 and r < 0.3: return call(known, max(0, depth - 1))
        if depth == 0 or r < 0.55: return rng.choice(known) if rng.random() < 0.8 else str(rng.choice([0, 1, 2, -3]))
        if r < 0.65: return f"(larger {term(known, depth - 1)} {term(known, depth - 1)})"
        if r < 0.75: return f"(if (< {term(known, 0)} {term(known, depth - 1)}) {term(known, depth - 1)} {term(known, depth - 1)})"
        return f"({rng.choice('+-')} {term(known, depth - 1)} {term(known, depth - 1)})"

    def body(known, depth):
        r = rng.random()
        if depth and r < 0.35: return f"(if (< {term(known, 1)} {term(known, 1)}) {body(known, depth - 1)} {body(known, depth - 1)})"
        if depth and r < 0.75:
            x = "$" + next(fresh, "z")
            return f"(let {x} {term(known, 2)} {body([*known, x], depth - 1)})"
        if depth and r < 0.9:
            x, y, z = ("$" + next(fresh, "z") for _ in range(3))
            return f"(let {x} {term(known, 1)} (let {y} (+ {x} {term(known, 0)}) (let {z} {call([*known, y], 1)} (- {z} {term([y, y, *known], 1)}))))"
        return term(known, 2)

    return f"(= ({' '.join([name, *parameters])}) (if (< $n 1) {term(parameters[1:] or ['$n'], 0)} {body(parameters, 3)}))"


def never_begins(function):
    """Whether every run hands its first turn back."""
    text, others, inputs, _ = function
    return all(Function(text, others).run(values, 1)[1] == 2 for values in inputs)


def some_values(rng, count, knows):
    near = [0, 1, -1, 2, 5, 10, -10, *([2**31, 2**32, LEAST, MOST, MOST - 1] if knows else [])]
    return tuple(rng.choice(near) if rng.random() < 0.6 else rng.randint(-1000, 1000) for _ in range(count))


# ---- runs that end after every few turns and go on ----
RUNNER = """#include "tisa_ref.h"
#include <stdio.h>
#include <string.h>
typedef uint64_t (*Entry)(TcIsaRuntimeFrame *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
DECLARED
static const Entry entries[] = {ENTRIES};
int main(void) {
    static uint64_t words[4096], stack[1u << 16], start[4096];
    int which, given, size, outcome, returned, line = 0;
    while (scanf("%d %d %d", &which, &given, &size) == 3) {
        long long value;
        memset(start, 0, sizeof start);
        for (int i = 0; i < given; ++i) { if (scanf("%lld", &value) != 1) return 2; start[i] = (uint64_t)value; }
        if (scanf("%d %d %lld", &outcome, &returned, &value) != 3) return 2;
        static const uint64_t slices[] = {1, 3, 50};
        for (int k = 0; k < 3; ++k) {
            TcIsaRuntimeFrame f;
            memcpy(words, start, sizeof words);
            memset(stack, 0x55, sizeof stack);
            do {
                memset(&f, 0, sizeof f);
                f.s0_ptr = (uint64_t)(uintptr_t)words; f.s0_len = 8u * (uint64_t)size;
                f.s1_ptr = (uint64_t)(uintptr_t)stack; f.s1_len = sizeof stack;
                f.fuel_budget = slices[k];
                entries[which](&f, 0, 0, 0, 0, 0);
            } while (f.status == 1 && f.ret_val == 1);
            if ((int)f.status != outcome || (int)f.ret_val != returned || (returned == 0 && (long long)words[0] != value))
                printf("%d %d %d %d %lld\\n", line, k, (int)f.status, (int)f.ret_val, (long long)words[0]);
        }
        ++line;
    }
    return 0;
}
"""


def in_slices(folder, which, lines, texts):
    """The functions that come to something else when their runs are cut into slices."""
    if not lines: return []
    place = {i: k for k, i in enumerate(which)}
    main = os.path.join(folder, "slices.c")
    with open(main, "w", encoding="utf-8") as f:
        f.write(RUNNER.replace("DECLARED", "\n".join(f"extern uint64_t f{i}(TcIsaRuntimeFrame *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);" for i in which))
                      .replace("ENTRIES", ", ".join(f"f{i}" for i in which)))
    made = subprocess.run([os.environ.get("CC", "cc"), "-O1", f"-I{ROOT}/native/tcalc/tisa", f"-I{ROOT}/native/tcalc", main,
                           *(os.path.join(folder, f"{i}.S") for i in which), "-o", main[:-2]], capture_output=True, text=True)
    if made.returncode: return ["the program for slices is not made\n" + made.stderr[-600:]]
    given = "\n".join(" ".join([str(place[int(line.split()[0])]), *line.split()[1:]]) for line in lines)
    ran = subprocess.run([main[:-2]], input=given + "\n", capture_output=True, text=True, timeout=600)
    wrong = [line.split() for line in ran.stdout.splitlines()]
    return [f"{texts[int(lines[int(w[0])].split()[0])]}\nin slices: wanted {lines[int(w[0])]}, comes to {w[1:]}" for w in wrong] + \
        ([f"the program for slices ended with {ran.returncode}"] if ran.returncode else [])


# ---- the language itself as the judge ----
def ends(text):
    """The function with one more parameter, which goes down with every turn, so that it ends."""
    name, *parameters = read(text)[1]
    body = text[4:].split(")", 1)[1].strip()[:-1].replace(f"({name} ", f"({name} (- $down 1) ")
    return f"(= ({name} $down {' '.join(parameters)}) (if (< $down 1) {parameters[0]} {body}))"


def soon(text, values):
    """Whether the model comes to an end."""
    try: return Function(text, HELPERS[0]).run(values, 2000)[1] != 1
    except TooMuch: return False


def in_the_language(cetta, folder, functions):
    """Those that come to something else on the processor than in PeTTa."""
    def said(native):
        program = ["!(import! &self (library gslt_registers))", *HELPERS, *SEEN]
        for i, (text, inputs) in enumerate(functions):
            name, *parameters = read(text)[1]
            program.append(text)
            if native: program.append(f"!(registers:native {name} {len(parameters)})")
            program += [f"!(println! ({i} {' '.join(map(str, values))} is (catch ({name} {' '.join(map(str, values))}))))" for values in inputs]
        path = os.path.join(folder, "native.metta" if native else "plain.metta")
        with open(path, "w", encoding="utf-8") as f: f.write("\n".join(program) + "\n")
        ran = subprocess.run([cetta, "--quiet", "--no-results", "--lang", "petta", "--profile", "extended", path],
                             cwd=ROOT, capture_output=True, text=True, timeout=900)
        lines = [re.sub(r"\$\w+", "$x", line) for line in ran.stdout.splitlines()]
        if ran.returncode or len(lines) != sum(len(inputs) for _, inputs in functions):
            sys.exit(f"FAIL: {path} ended with {ran.returncode} after {len(lines)} answers\n{ran.stderr[-600:]}")
        return lines
    plain, native = said(False), said(True)
    texts = [text for text, inputs in functions for _ in inputs]
    kinds = ["(Error" in a for a in plain].count(True), [bool(re.search(r"\d{20}|\d\.\d|seen|/", a)) for a in plain].count(True)
    return [f"{t}\nin PeTTa     {a}\nin registers {b}" for t, a, b in zip(texts, plain, native) if a != b], len(plain), kinds


# ---- through the definition to the processor ----
def main():
    cetta, lower, machine = map(os.path.abspath, sys.argv[1:4])
    count, seed = (int(a) for a in (sys.argv[4:6] + ["60", "1"][len(sys.argv[4:6]):]))
    rng = random.Random(seed)
    functions = [(text, others, inputs, (0, 1, 2, 3, 7, 200)) for text, others, inputs in FIXED]
    for i in range(count):
        knows = i % 3 > 0
        text = random_function(rng, f"f{i}", knows)
        functions.append((text, " ".join(HELPERS), [some_values(rng, len(read(text)[1]) - 1, knows) for _ in range(6)],
                          (0, 1, 2, 3, 7, 200) if knows else (0, 1, 2, 3, 7)))
    functions += [(text, others, inputs, ()) for text, others, inputs in CALLS]
    for i in range(count):
        text = random_calls(rng, f"c{i}")
        functions.append((text, HELPERS[0], [(n, *(rng.randint(-9, 9) for _ in read(text)[1][2:])) for n in (0, 1, 2, 4, 6)], ()))
    texts = [text for text, *_ in functions] + NOT_THESE
    with tempfile.TemporaryDirectory() as folder:
        driver = os.path.join(folder, "all.metta")
        with open(driver, "w", encoding="utf-8") as f:
            f.write("!(import! &self (library gslt_registers))\n!(import! &self (library fs))\n"
                    "(= (made $file $equation $others) (let $p (registers:program-of $equation $others) (made-of $file $p)))\n"
                    "(= (made-of $file (Program $k $kinds)) (let* (($t (registers:text (Program $k $kinds))) ($_ (fs:write $file $t))) made))\n"
                    "(= (made-of $file (Stays $e)) stays)\n")
            for i, text in enumerate(texts): f.write(f'!(let $r (made "{folder}/{i}.tcalc" (quote {text}) (quote ({functions[i][1] if i < len(functions) else ""} {" ".join(SEEN)}))) (println! ({i} $r)))\n')
        made = subprocess.run([cetta, "--quiet", "--no-results", "--lang", "petta", "--profile", "extended", driver],
                              cwd=ROOT, capture_output=True, text=True, timeout=900)
        said = made.stdout.splitlines()
        # A random function can be one that cannot begin.
        begins = [i for i in range(len(functions)) if f"({i} made)" in said]
        missing = [t for i, t in enumerate(texts) if not (f"({i} {'made' if i < len(functions) else 'stays'})" in said or
                                                          len(FIXED) <= i < len(functions) and f"({i} stays)" in said and never_begins(functions[i]))]
        if missing or len(said) != len(texts):
            sys.exit(f"FAIL: {len(missing)} of {len(texts)} equations\n" + "\n".join(missing[:4]) + f"\n{made.stderr[-600:]}")

        def check(i):
            text, others, inputs, allowances = functions[i]
            at, cases, seen, slices = os.path.join(folder, str(i)), [], [], []
            low = subprocess.run([lower, at + ".tcalc", f"f{i}", at + ".S", at + ".h"], capture_output=True, text=True)
            if low.returncode: return f"{text}\n{low.stderr[-300:]}", [], []
            with open(at + ".tisa", "w", encoding="utf-8") as f: f.write(low.stdout)
            with open(at + ".h", encoding="utf-8") as f: size = int(f.read().split(".min_byte_len=")[1].split("}")[0])
            with open(at + ".tcalc", encoding="utf-8") as f: stack = '"stack"' in f.read()
            for values in inputs:
                # How often a function with a stack pauses, and where, is its own affair.
                for allowance in ((10**9,) if stack else allowances):
                    try:
                        function = Function(text, others)
                        outcome, returned, frame = function.run(values, 5000 if stack else allowance)
                    except TooMuch: continue
                    if stack and returned == 1: continue
                    seen.append(20 + returned if stack else outcome if outcome == 5 else 10 + returned)
                    if stack: slices += [f"{i} {len(values)} {size // 8} {' '.join(map(str, values))} {outcome} {returned} {frame[0]}"]
                    cases += [f"case {len(cases)}", f"region 0 {size}", *(["region 1 65536"] if stack else []),
                              "words 0 0 " + " ".join(str(v % 2**64) for v in values),
                              f"budget {allowance}", f"expect {'OVERFLOW' if outcome == 5 else 'FIRED'} {returned}",
                              *(f"want 0 {8 * k} {v % 2**64}" for k, v in enumerate(frame)), "run"]
            if not cases: return "", seen, slices
            with open(at + ".cases", "w", encoding="utf-8") as f: f.write("\n".join(cases) + "\n")
            ran = subprocess.run([machine, "--quiet", at + ".tisa", at + ".cases"], capture_output=True, text=True)
            return (f"{text}\n{(ran.stdout + ran.stderr)[-400:]}" if ran.returncode else ""), seen, slices

        with ThreadPoolExecutor(4) as pool: results = list(pool.map(check, begins))
        slices = [line for _, _, lines in results for line in lines]
        paused = in_slices(folder, sorted({int(line.split()[0]) for line in slices}), slices, texts)
        asked = []
        for i in range(count):
            text = ends(random_function(rng, f"g{i}", i % 3 > 0))
            # A product of products is soon too long for any memory.
            asked.append((text, [(rng.randint(0, 3 if i % 3 else 9), *some_values(rng, len(read(text)[1]) - 2, i % 3 > 0)) for _ in range(5)]))
            text = random_calls(rng, f"h{i}")
            asked.append((text, [v for v in ((n, *(rng.randint(-9, 9) for _ in read(text)[1][2:])) for n in (0, 1, 3, 5)) if soon(text, v)]))
        elsewhere, calls, (errors, others) = in_the_language(cetta, folder, asked)
    wrong = [r for r, _, _ in results if r] + paused + elsewhere
    if wrong: sys.exit(f"FAIL: {len(wrong)} of {len(begins)} functions\n" + "\n".join(wrong[:3]))
    kinds = [k for _, seen, _ in results for k in seen]
    print(f"PASS: {len(begins)} functions in registers, {len(kinds)} runs: {kinds.count(10)} answers, "
          f"{kinds.count(11)} pauses, {kinds.count(5)} results that are no word, {kinds.count(12)} turns for the language; "
          f"with a stack {len(slices)} runs, each also in slices of 1, 3 and 50 turns; "
          f"{calls} calls in PeTTa come to the same on the processor, {errors} of them to an error and {others} to what is no 64-bit number")


if __name__ == "__main__": main()
