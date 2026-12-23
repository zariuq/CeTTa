#!/usr/bin/env python3
"""Building a list by repeated cons-atom, filtering it, and mapping over it
grow memory with the list's length.  At twice the length the growth above an empty program's
footprint is about twice as large, not four times (a copied tail) or
exponential (a filter term that doubles at every kept item).  The sizes keep
even a regression small."""

import os
import signal
import sys
import tempfile
import time

BUILD = ("(= (build $n $acc) (if (== $n 0) $acc "
         "(build (- $n 1) (cons-atom $n $acc))))\n")
CASES = (
    ("cons-atom", "!(size-atom (build {n} ()))\n", (5000, 10000),
     lambda n: str(n)),
    # 100 items fail the test; the kept items are the ones above 100.
    ("filter-atom",
     "!(let $l (build {n} ()) "
     "(size-atom (filter-atom $l (|-> ($x) (> $x 100)))))\n",
     (108, 116), lambda n: str(n - 100)),
    # A tail walked again at each step would also run past the time limit.
    ("map by two equations",
     "(= (mapped $f ()) ())\n"
     "(= (mapped $f (cons $x $xs)) (cons ($f $x) (mapped $f $xs)))\n"
     "!(length (mapped (+ 1) (build {n} ())))\n",
     (16000, 32000), str),
    # Lists that end in a list value, so every element is a cell of its own.
    # Copying the cells for each count would run past the time limit.
    ("size-atom at each step of an append over cells",
     "!(import! &self (library list))\n"
     "(= (cells $n) (if (== $n 0) (list:from ()) "
     "(let $t (cells (- $n 1)) (cons-atom (item $n (of $n)) $t))))\n"
     "(= (joined $a $b) (if (== (size-atom $a) 0) $b "
     "(let ($h $t) (decons-atom $a) (cons-atom $h (joined $t $b)))))\n"
     "(= (onto-one $n) (joined (cells $n) (cons-atom x (list:from ()))))\n"
     "!(size-atom (onto-one {n}))\n",
     (3000, 6000), lambda n: f"true\n{n + 1}"),
    # A counted copy runs each remaining tail once. Reading the copied part
    # again at each step would run past the time limit.
    ("a counted copy by car-atom, cdr-atom and cons-atom",
     "(= (down $n) (if (== $n 0) () (cons $n (down (- $n 1)))))\n"
     "(= (copy $l) (if (== $l ()) () "
     "(cons-atom (car-atom $l) (copy (cdr-atom $l)))))\n"
     "!(let $l (copy (down {n})) (size-atom $l))\n",
     (100000, 200000), str),
    # A step that reads a list it has just made longer looks at one cell of
    # it. Copying the list to answer would run past the time limit.
    ("car-atom and size-atom at each step of a growing list",
     "(= (grow $n $l) (if (== $n 0) (size-atom $l) "
     "(grow (- $n 1) ({cons} (+ 1 (car-atom $l)) $l))))\n"
     "!(grow {n} (cons 1 ()))\n",
     (24000, 48000), lambda n: str(n + 1)),
    ("a case at each step of a growing list",
     "(= (grow $n $l) (if (== $n 0) (size-atom $l) "
     "(case $l ((() none) ($some (grow (- $n 1) ({cons} $n $some)))))))\n"
     "!(grow {n} (cons 1 ()))\n",
     (24000, 48000), lambda n: str(n + 1)),
    # The tail is taken off a list the call below has just returned.
    ("a cons pattern on each returned list",
     "(= (up (cons $h $t)) (cons (+ $h 1) (cons $h $t)))\n"
     "(= (grow $n) (if (== $n 1) (cons 1 ()) (up (grow (- $n 1)))))\n"
     "!(car-atom (grow {n}))\n",
     (24000, 48000), str),
    ("a case with a cons pattern on each returned list",
     "(= (grow $n) (if (== $n 0) () (let $l (grow (- $n 1)) "
     "(case $l (((cons $h $t) (cons $n $l)) ($_ (cons $n ())))))))\n"
     "!(length (grow {n}))\n",
     (24000, 48000), str),
)
SLACK_KB = 8 * 1024
TIMEOUT_SECONDS = 60


def measure(binary, source):
    with tempfile.NamedTemporaryFile(
            "w", suffix=".metta", dir="runtime", delete=False) as handle:
        handle.write(source)
        path = handle.name
    try:
        pid = os.fork()
        if pid == 0:
            devnull = os.open(os.devnull, os.O_WRONLY)
            out = os.open(path + ".out", os.O_WRONLY | os.O_CREAT, 0o600)
            os.dup2(out, 1)
            os.dup2(devnull, 2)
            os.execv(binary, [binary, "--lang", "petta", path])
        deadline = time.monotonic() + TIMEOUT_SECONDS
        while True:
            waited, status, usage = os.wait4(pid, os.WNOHANG)
            if waited == pid:
                break
            if time.monotonic() > deadline:
                os.kill(pid, signal.SIGKILL)
                os.wait4(pid, 0)
                os.unlink(path + ".out")
                sys.exit(f"FAIL: {source.strip()!r} ran past "
                         f"{TIMEOUT_SECONDS} s")
            time.sleep(0.02)
        with open(path + ".out") as result:
            answer = result.read().strip()
        os.unlink(path + ".out")
        if status != 0:
            sys.exit(f"FAIL: {source.strip()!r} exited with status {status}")
        return answer, usage.ru_maxrss
    finally:
        os.unlink(path)


def main():
    binary = os.path.abspath(sys.argv[1])
    _, base = measure(binary, "!(+ 1 2)\n")
    cases = [(f"{name}, by {cons}" if "{cons}" in query else name,
              query.replace("{cons}", cons), sizes, expected)
             for name, query, sizes, expected in CASES
             for cons in (("cons", "cons-atom") if "{cons}" in query else ("",))]
    for name, query, (small, large), expected in cases:
        growth = {}
        for n in (small, large):
            answer, rss = measure(binary, BUILD + query.format(n=n))
            if answer != expected(n):
                sys.exit(f"FAIL: {name} at {n}: answer {answer!r}, "
                         f"expected {expected(n)!r}")
            growth[n] = max(rss - base, 0)
        if growth[large] > 3 * growth[small] + SLACK_KB:
            sys.exit(f"FAIL: {name} grows superlinearly: "
                     f"{growth[small]} KB at {small}, "
                     f"{growth[large]} KB at {large}")
    print("PASS: building, filtering and mapping a list grow with its length")


if __name__ == "__main__":
    main()
