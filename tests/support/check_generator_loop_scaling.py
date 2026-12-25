#!/usr/bin/env python3
"""A generator nested to the right, a loop of removals, a count in a loop and a long let* keep their growth,
a list is compared without being copied, and a collection keeps the locals that the rest of a call reads.

Seven findings, fixed, kept fixed here:

* A right-nested `superpose` generator,
  `(= (range $a $b) (if (>= $a $b) (empty) (superpose ($a (range (+ $a 1) $b)))))`,
  handed each answer back through every pending alternative: 32,000
  answers took 1.81 s (exponent 2.11).  Collected for N and for 4 N, its
  work may grow at most sixfold, where a cost per answer growing with the
  depth grows it sixteenfold; and its answers, sorted, are exactly 0 to
  N - 1, each once.
* A recursive loop of `remove-atom` calls slowed as it ran: 64k to 512k
  calls took 0.1 to 1.17 s.  Removing N atoms from a space of N rows, and
  then 4 N from 4 N, its work may grow at most sixfold as well, and the
  space ends empty.
* A `let*` whose variable is only counted, in a `map-atom` over N items,
  looked through all bindings of the program at every item: 4,000 items
  took 19 times the instructions of a loop without it.  From N/16 to N/4
  items its time may grow at most sixfold.
* A `let*` in an equation cost the cube of its length: 4,000 bindings took
  20 s.  From N/128 to N/32 bindings its time may grow at most 24-fold: the
  square of its length has room, the cube has not.
* A loop that builds a list with `cons` and compares it at every turn copied
  the whole list for each comparison and for each `cdr-atom`: 16,000 turns
  took 21 thousand million instructions.  From N/32 to N/8 turns its time may
  grow at most sixfold.
* So did a loop that asks a list of N elements N times whether it is `!=` the
  empty one: from N/128 to N/32 its time may grow at most sixfold.
* A collection must keep the locals that the rest of a call reads.  If it
  drops one, the prepared machine gives the call up and another evaluator
  answers it, 38 times dearer.  Its tree interpreter may take at most four
  times as long as its register code.

The times are processor times.

Work is counted in user-space instructions, start-up taken off, so one run
at each size decides, whatever the machine's load; N is 16,000.

Usage: check_generator_loop_scaling.py CETTA [N]
"""
import sys

from instruction_count import instructions, startup

GROWTH = 6.0

RANGE = ("(= (range $a $b) (if (>= $a $b) (empty)"
         " (superpose ($a (range (+ $a 1) $b)))))\n")


def nested(n):
    return RANGE + f"!(size-atom (collapse (range 0 {n})))\n"


def law(n):
    every = " ".join(str(i) for i in range(n))
    return RANGE + f"!(== (sort-atom (collapse (range 0 {n}))) ({every}))\n"


def removals(n):
    rows = "".join(f"(x {i})\n" for i in range(1, n + 1))
    return (rows +
            "(= (drop $n) (if (== $n 0) done"
            " (let $_ (remove-atom &self (x $n)) (drop (- $n 1)))))\n"
            f"!(drop {n})\n!(size-atom (collapse (match &self (x $i) $i)))\n")


def counts(n):
    return (RANGE + "(= (three $x) ($x $x $x))\n"
            f"!(size-atom (map-atom (collapse (range 0 {n})) $x"
            " (let* (($list (three $x)) ($k (size-atom $list))) $k)))\n")


def bindings(n):
    pairs = " ".join(f"($v{i} (+ $v{i - 1} 1))" for i in range(1, n + 1))
    return f"(= (long $v0) (let* ({pairs}) $v{n}))\n!(long 0)\n"


def grown(n):
    return ("(= (grow $n $l) (if (== $n 0) (size-atom $l)"
            " (if (== $l ()) (grow (- $n 1) (cons $n $l))"
            " (if (== (cdr-atom $l) $l) wrong (grow (- $n 1) (cons $n $l))))))\n"
            f"!(grow {n} ())\n")


def asked(n):
    return ("(= (upto $n) (if (== $n 0) () (cons $n (upto (- $n 1)))))\n"
            "(= (ask $k $l) (if (== $k 0) done"
            " (if (!= $l ()) (ask (- $k 1) $l) wrong)))\n"
            f"!(ask {n} (upto {n}))\n")


def collected():
    return ("(= (upto $n) (if (== $n 0) () (cons $n (upto (- $n 1)))))\n"
            "(= (sum $l $acc) (if (== $l ()) $acc"
            " (sum (cdr-atom $l) (+ $acc (car-atom $l)))))\n"
            "(= (long $k $acc) (if (== $k 0) $acc"
            " (long (- $k 1) (+ $acc (sum (upto 100) 0)))))\n"
            "(= (both $n) (let $y (upto $n) (pair (long 1000 0) (sum $y 0))))\n"
            "!(both 5)\n")


def ladder(cetta, base, name, program, n, expected, growth=GROWTH):
    small = instructions(cetta, program(n), expected(n)) - base
    large = instructions(cetta, program(4 * n), expected(4 * n)) - base
    ratio = large / max(small, 1)
    verdict = "PASS" if ratio <= growth else "FAIL"
    print(f"{verdict}: {name} from {n} to {4 * n}: {small / 1e6:.0f}M to "
          f"{large / 1e6:.0f}M instructions ({ratio:.1f}x, at most {growth:.0f}x)")
    return verdict == "PASS"


def two_routes(cetta, base):
    """One program on the prepared machine's register code and on its tree interpreter."""
    answer = ["(pair", "5050000", "15)"]
    code = instructions(cetta, collected(), answer) - base
    tree = instructions(cetta, collected(), answer,
                        environment={"CETTA_PREPARED_PURE_CODE_REFERENCE": "1"}) - base
    ratio = tree / max(code, 1)
    verdict = "PASS" if ratio <= 4.0 else "FAIL"
    print(f"{verdict}: a call with collections, on register code and on the tree interpreter: "
          f"{code / 1e6:.0f}M and {tree / 1e6:.0f}M instructions ({ratio:.1f}x, at most 4x)")
    return verdict == "PASS"


def main():
    cetta = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 16000
    base = startup(cetta)
    ok = ladder(cetta, base, "a right-nested superpose generator", nested, n,
                lambda m: [str(m)])
    ok = ladder(cetta, base, "a loop of removals", removals, n,
                lambda m: ["done", "0"]) and ok
    ok = ladder(cetta, base, "a count in a loop", counts, n // 16,
                lambda m: [str(m)]) and ok
    ok = ladder(cetta, base, "a let* in an equation", bindings, n // 128,
                lambda m: [str(m)], growth=24.0) and ok
    ok = ladder(cetta, base, "a list compared in the loop that builds it", grown, n // 32,
                lambda m: [str(m)]) and ok
    ok = ladder(cetta, base, "a list asked whether it is not the empty one", asked, n // 128,
                lambda m: ["done"]) and ok
    ok = two_routes(cetta, base) and ok
    # The sorted answers must be 0 to 4095, each once; a mismatch fails here.
    instructions(cetta, law(4096), ["true"])
    print("PASS: the right-nested generator answers 0 to 4095, each once")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
