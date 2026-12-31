#!/usr/bin/env python3
"""What a transaction rests on while other branches act.

In each program one branch is a transaction that reads something, gives a sign outside
and waits for the sign of the other branch, which changes a space in between.  A change
that leaves what the transaction has used as it was is made at once; any other waits for
the transaction as long as its claim lasts, and then the transaction reads again.  What
it has done outside stays done: it is given the answers it had, and nothing is done twice.

The transaction waits here for the very branch that waits for it, and nobody can see that
from inside: so its claim has to end some time, a second after it first acted.  A claim
that lasted until the transaction is over would never end."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

FRAME = """!(import! &self (library fs))
!(import! &self (library io))
!(import! &self (library lib_transform))
{setup}
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
(= (step)
   (transaction
     (let* (($found {body})
            ($_ (fs:append-text READ "x"))
            ($sign (until CHANGED 4000)))
       (found $sign $found))))
(= (other)
   (let* (($sign (until READ 4000))
          ($before (current-time))
          ($_ {change})
          ($after (current-time))
          ($_ (fs:append-text CHANGED "x")))
     (changed $sign (- $after $before))))
!(collapse (hyperpose ((step) (other))))
"""
FIXTURE = f"{Path(__file__).parent.parent}/petta/fixtures/outside_answers.pl"
PARTS = Path(__file__).parent.parent / "waiting/parts"
TOKENS = "!(add-atom &s (tok 1))\n!(add-atom &s (tok 2))\n!(add-atom &s (one 1))\n!(add-atom &s (cap 5))"
ACTING = TOKENS + """
(= (acting $left)
   (if (== $left 0) never
       (if (fs:exists CHANGED) seen
           (progn (collapse (match &s (asked $left $x) $x)) (fs:append-text READ "x") (io:sleep 5)
                  (acting (- $left 1))))))"""
RELATIONS = TOKENS + f"""
!(import! &self (library lib_import))
!(import! &self (library system))
!(import_prolog_functions_from_file "{FIXTURE}" (rolls either numbers nobody list_note raises))
!(import_prolog_function exists_file)
(= (rolled $file) (let $r (rolls $file $y) ($y $r)))
(= (looked-up $value) (let $r (system:getenv-or-default "NO_SUCH_NAME" (set $x)) (let $x $value $r)))"""

REMEMBERS = TOKENS + """
!(import! &self (library lib_tabling))
!(import! &self (library lib_memo))
(= (tokens) (length (collapse (match &s (tok $x) $x))))
(= (tabled-tokens) (let $n (tokens) (let $_ (progn (fs:append-text READ "x") (until CHANGED 4000)) $n)))
!(tabled (tabled-tokens))
(= (kept-tokens) (tokens))
!(memoize kept-tokens)"""


LAID = "\n!(add-atom &b (tok 2))\n!(add-atom &b (tok 3))"
PAIRS = "((1 1) (1 2) (2 1) (2 2))"


def pairs(then, patterns="(tok $x) (tok $y)"):
    """All pairs of tokens, where THEN writes to their space after each."""
    return f"(collapse (let $p (match &s (, {patterns}) ($x $y)) (let $_ {then} $p)))"


def answers(asked, right):
    """The transaction reads all tokens, $all of them, and asks a relation that writes a line."""
    return RELATIONS, f"(let $all (collapse (match &s (tok $x) $x)) ($all {asked}))", \
        "(add-atom &s (tok 9))", True, right if right.startswith("OutsideEffect") else f"((1 2 9) {right})"


# What is there, what the transaction reads, what changes meanwhile, whether that touches
# what the transaction has used, and what it finds in the end.
STEPS = {
    # One match is enough, whatever else comes or goes.
    "once, one more comes": (TOKENS, "(once (match &s (tok $x) $x))", "(add-atom &s (tok 9))", False, "1"),
    "once, another goes": (TOKENS, "(once (match &s (tok $x) $x))", "(remove-atom &s (tok 2))", False, "1"),
    "once, and then none": (
        TOKENS, "(case (let $x (once (match &s (tok $x) $x)) (if (> $x 5) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (tok 9))", False, "none"),
    "the first answer": (TOKENS, "(match &s (tok $x) $x)", "(add-atom &s (tok 9))", False, "1"),
    "the second match, one more comes": (
        TOKENS, "(let $x (match &s (tok $x) $x) (if (> $x 1) $x (empty)))", "(add-atom &s (tok 9))", False, "2"),
    "the last of many": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) done (let $x (match &s (tok $x) $x) (deep (- $n 1)))))",
        "(once (deep 100))", "(add-atom &s (tok 9))", False, "done"),
    "there is one": (TOKENS, "(case (match &s (tok $x) $x) (($x some)))", "(add-atom &s (tok 9))", False, "some"),
    "the only one there is": (TOKENS, "(match &s (one $x) $x)", "(add-atom &s (one 9))", False, "1"),
    "a transform reads": (TOKENS, "(once (transform &s (read (tok $x)) $x))", "(add-atom &s (tok 9))", False, "1"),
    "a transform takes": (TOKENS, "(once (transform &s (take (tok $x)) $x))",
                          "(progn (add-atom &s (tok 9)) (remove-atom &s (tok 2)))", False, "1"),
    "a transform takes one of two": (
        "!(add-atom &s (tok 1))\n!(add-atom &s (tok 2))", "(once (transform &s (take (tok $x)) $x))",
        "(add-atom &s (tok 9))", False, "1"),
    "it writes to a space that was not there": (
        TOKENS, "(add-atom &made (tok 1))", "(add-atom &made (tok 2))", False, "true"),
    "a transform fires twice": (
        TOKENS, "(let $x (transform &s (read (tok $x)) $x) (if (> $x 1) $x (empty)))",
        "(add-atom &s (tok 9))", False, "2"),
    "a transform calls a function": (
        TOKENS + "\n(= (first) (once (match &s (tok $x) $x)))",
        "(once (transform &s (, (take (one $n)) (let $x (first))) ($n $x)))", "(add-atom &s (cap 9))", False, "(1 1)"),
    "one of each": (TOKENS, "(let $c (match &s (cap $c) $c) (once (match &s (tok $x) ($c $x))))",
                    "(progn (add-atom &s (cap 9)) (add-atom &s (tok 9)))", False, "(5 1)"),
    "a conjunction": (TOKENS, "(once (match &s (, (tok $x) (cap $c)) ($x $c)))",
                      "(progn (add-atom &s (tok 9)) (add-atom &s (cap 9)) (remove-atom &s (tok 2)))", False, "(1 5)"),
    "a conjunction in the own space": (
        "(tok 1)\n(tok 2)\n(cap 5)", "(once (match &self (, (tok $x) (cap $c)) ($x $c)))",
        "(progn (add-atom &self (tok 9)) (add-atom &self (cap 9)) (remove-atom &self (tok 2)))", False, "(1 5)"),
    # What a call reads of the program are its definitions, and a plain atom is none.
    "it calls a function, an atom comes to the own space": (
        TOKENS + "\n(= (double $x) (* 2 $x))", "(double 4)", "(add-atom &self (tok 9))", False, "8"),
    "it calls switch, an atom comes to the own space": (
        TOKENS, "(switch 3 ((3 three) ($x other)))", "(add-atom &self (tok 9))", False, "three"),
    # Some have gone from the space, and it closes up when it is counted.
    "two are counted, another kind comes": (
        TOKENS + "\n!(add-atom &s (gone 1))\n!(remove-atom &s (gone 1))",
        "(length (collapse (match &s (tok $x) $x)))", "(add-atom &s (cap 9))", False, "2"),
    "it removes one and counts the others, another kind comes": (
        TOKENS, "(let $_ (remove-atom &s (tok 1)) (length (collapse (match &s (tok $x) $x))))",
        "(add-atom &s (cap 9))", False, "1"),
    # What a match of several patterns finds is what was there when it began, also once
    # the transaction has written there itself.
    "it notes each pair, another kind comes": (
        TOKENS, pairs("(add-atom &s (seen $x $y))"), "(add-atom &s (cap 9))", False, PAIRS),
    "each pair is another token, another kind comes": (
        TOKENS, pairs("(add-atom &s (tok 7))"), "(add-atom &s (cap 9))", False, PAIRS),
    "it takes a token at the first pair, another kind comes": (
        TOKENS, pairs("(if (== ($x $y) (1 1)) (remove-atom &s (tok 2)) ())"), "(add-atom &s (cap 9))", False, PAIRS),
    "it notes each pair, and one comes": (
        TOKENS, pairs("(add-atom &s (seen $x $y))"), "(add-atom &s (tok 9))", True,
        "((1 1) (1 2) (1 9) (2 1) (2 2) (2 9) (9 1) (9 2) (9 9))"),
    "it notes the first of three, and another kind comes before the last": (
        TOKENS, pairs("(progn (add-atom &s (seen $x $y)) (if (== ($x $y) (1 1)) (progn WAIT) ()))",
                      "(one $o) (tok $x) (tok $y)"), "(add-atom &s (cap 9))", False, PAIRS),
    "a token goes between its first pair and what it notes of it": (
        TOKENS, pairs("(progn (if (== ($x $y) (1 1)) (progn WAIT) ()) (add-atom &s (seen $x $y)))"),
        "(remove-atom &s (tok 2))", True, "((1 1))"),
    "a transaction within it notes each pair": (
        TOKENS, pairs("(transaction (add-atom &s (seen $x $y)))"), "(add-atom &s (cap 9))", False, PAIRS),
    "a transaction within it fails after each pair": (
        TOKENS, pairs("(collapse (transaction (let $_ (add-atom &s (seen $x $y)) (empty))))"),
        "(add-atom &s (cap 9))", False, PAIRS),
    "all of it in a transaction within": (
        TOKENS, f"(transaction {pairs('(add-atom &s (seen $x $y))')})", "(add-atom &s (cap 9))", False, PAIRS),
    "all of it in a transaction within, after a write": (
        TOKENS, f"(let $_ (add-atom &s (tok 3)) (transaction {pairs('(add-atom &s (seen $x $y))')}))",
        "(add-atom &s (cap 9))", False, "((1 1) (1 2) (1 3) (2 1) (2 2) (2 3) (3 1) (3 2) (3 3))"),
    # What is laid together, or kept as it was at one moment, was read as a whole.
    "two spaces are read as one, and one more comes": (
        TOKENS + LAID, "(msort (collapse (match (space-union &s &b) (tok $x) $x)))", "(add-atom &b (tok 9))", True, "(1 2 2 3 9)"),
    "what two spaces have is read, and one goes": (
        TOKENS + LAID, "(collapse (match (space-intersection &s &b) (tok $x) $x))", "(remove-atom &b (tok 2))", True, "()"),
    # The match itself, that there is none, and what comes after it, are used.
    "the match goes": (TOKENS, "(once (match &s (tok $x) $x))", "(remove-atom &s (tok 1))", True, "2"),
    "there was none": (TOKENS, "(case (once (match &s (none $x) $x)) (($x some) (Empty none)))",
                       "(add-atom &s (none 1))", True, "some"),
    "the second match goes": (TOKENS, "(let $x (match &s (tok $x) $x) (if (> $x 1) $x (empty)))",
                              "(transaction (progn (remove-atom &s (tok 2)) (add-atom &s (tok 3))))", True, "3"),
    "all of many fail": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) (match &s (none $x) $x) (let $x (match &s (one $x) $x) (deep (- $n 1)))))",
        "(case (once (deep 100)) (($x $x) (Empty none)))", "(add-atom &s (none 7))", True, "7"),
    "the last of many tried goes": (
        "\n".join(f"!(add-atom &s (num {n}))" for n in range(40)),
        "(let $x (match &s (num $x) $x) (if (> $x 30) $x (empty)))", "(remove-atom &s (num 31))", True, "32"),
    "one comes after two failed around a choice of many": (
        TOKENS + "\n(= (deep $n) (if (== $n 0) done (let $x (match &s (cap $x) $x) (deep (- $n 1)))))\n!(add-atom &s (cap 6))",
        "(case (let $x (match &s (tok $x) $x) (let $done (once (deep 100)) (if (> $x 2) $x (empty))))"
        " (($x $x) (Empty none)))", "(add-atom &s (tok 3))", True, "3"),
    "one comes for one of many that fail": (
        "\n".join(f"!(add-atom &s (level {n} 0))" for n in range(1, 61))
        + "\n(= (deep $n $sum) (if (== $n 0) (if (> $sum 0) $sum (empty))"
        " (let $x (match &s (level $n $x) $x) (deep (- $n 1) (+ $sum $x)))))",
        "(case (once (deep 60 0)) (($x $x) (Empty none)))", "(add-atom &s (level 30 7))", True, "7"),
    "one comes after the only one failed": (
        TOKENS, "(case (let $x (match &s (one $x) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (one 3))", True, "3"),
    "what a transform read goes": (TOKENS, "(once (transform &s (read (tok $x)) $x))",
                                   "(remove-atom &s (tok 1))", True, "2"),
    "a transform fires no more": (
        TOKENS, "(case (let $x (transform &s (read (one $x)) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &s (one 3))", True, "3"),
    "no transform fired": (TOKENS, "(case (once (transform &s (take (none $x)) $x)) (($x $x) (Empty none)))",
                           "(add-atom &s (none 7))", True, "7"),
    "a later leg's match goes": (TOKENS, "(once (match &s (, (tok $x) (cap $c)) ($x $c)))",
                                 "(transaction (progn (remove-atom &s (cap 5)) (add-atom &s (cap 6))))", True, "(1 6)"),
    "a later leg's match goes in the own space": (
        "(tok 1)\n(tok 2)\n(cap 5)", "(once (match &self (, (tok $x) (cap $c)) ($x $c)))",
        "(transaction (progn (remove-atom &self (cap 5)) (add-atom &self (cap 6))))", True, "(1 6)"),
    "a later leg's match goes before it is read": (
        TOKENS + "\n!(add-atom &s (cap 1))\n!(add-atom &s (cap 2))",
        "(case (let $x (match &s (, (tok $x) (cap $x)) $x) (if (== $x 1) (progn WAIT (empty)) $x))"
        " (($x $x) (Empty none)))", "(remove-atom &s (cap 2))", True, "none"),
    "one goes in the own space before it is read": (
        "(tok 1)\n(tok 2)\n(cap 1)\n(cap 2)\n(cap 5)",
        "(case (let $x (match &self (, (tok $x) (cap $x)) $x) (if (== $x 1) (progn WAIT (empty)) $x))"
        " (($x $x) (Empty none)))", "(remove-atom &self (cap 2))", True, "none"),
    "no two went together": (
        TOKENS, "(case (once (match &s (, (tok $x) (cap $x)) $x)) (($x $x) (Empty none)))",
        "(add-atom &s (tok 5))", True, "5"),
    "one comes after the only one of its space failed": (
        "!(add-atom &o (one 1))",
        "(case (let $x (match &o (one $x) $x) (if (> $x 1) $x (empty))) (($x $x) (Empty none)))",
        "(add-atom &o (one 3))", True, "3"),
    "one comes and all are counted, where some have gone": (
        TOKENS + "\n!(add-atom &s (gone 1))\n!(remove-atom &s (gone 1))",
        "(length (collapse (match &s (tok $x) $x)))", "(add-atom &s (tok 9))", True, "3"),
    "one comes and all are counted": (TOKENS, "(length (collapse (match &s (tok $x) $x)))",
                                      "(add-atom &s (tok 9))", True, "3"),
    # What a function answered before the transaction reads again is not kept.
    "one comes while a tabled function is evaluated": (
        REMEMBERS, "(tabled-tokens)", "(add-atom &s (tok 9))", True, "3"),
    "one comes when a memoized function has answered": (
        REMEMBERS, "(let $n (kept-tokens) ($n (tokens)))", "(add-atom &s (tok 9))", True, "(3 3)"),
    # Its time is not longer because it asks something else and acts again meanwhile.
    "it asks and acts on and on": (
        ACTING, "(let* (($all (collapse (match &s (tok $x) $x))) ($_ (acting 4000))) $all)",
        "(add-atom &s (tok 9))", True, "(1 2 9)"),
    # A relation of Prolog that acts outside is asked once, and all its answers stand.
    "answers that bind": answers('(collapse (rolled NOTES))', "((one 1) (two 2) (three 3))"),
    "an answer that is chosen": answers('(let 2 (rolls NOTES $y) $y)', "two"),
    "answers with a condition": answers(
        '(collapse (let $r (either NOTES $y) (let $y (superpose (one two)) ($y $r))))',
        "((one (open one)) (two (open two)) (two other))"),
    "answers to a value with a condition": answers(
        '(let $_ (callPredicate (Predicate (dif $y two))) (collapse (let $r (rolls NOTES $y) $r)))', "(1 3)"),
    "no answer": answers('(collapse (nobody NOTES))', "()"),
    "answers of a name like a library's": answers('(collapse (list_note NOTES))', "(a b)"),
    "an error": answers('(catch (collapse (raises NOTES)))', "(Error late control)"),
    "a reply with a variable": answers('(looked-up 5)', "(set 5)"),
    "another answer is chosen": answers('(let $n (length $all) (let $n (numbers NOTES) $n))', "3"),
    "an answer to what is wanted": answers(f'(collapse (let "{FIXTURE}" (exists_file) there))', "(there)"),
    # Told something else it answers otherwise: the step cannot go on.
    "another answer is wanted": answers(
        f'(let* (($file (if (== (length $all) 2) "{FIXTURE}" none)) ($file (exists_file))) there)',
        r'OutsideEffectRemains \(\(exists_file\) \("\S+"\)\)'),
    "another condition": answers(
        '(let $not (if (== (length $all) 2) one two) (let $_ (callPredicate (Predicate (dif $y $not))) (collapse (rolls NOTES $y))))',
        r'OutsideEffectRemains \(\(rolls "\S+" \$\S+\) \(2 3\)\)'),
}


# Two workers take jobs.  One acts, and has to wait for the other, which has asked
# what this one changes in the end.
WORKERS = """!(import! &self (library fs))
!(import! &self (library io))
!(import! &self (library lib_transform))
!(collapse (let $n (superpose (JOBS)) (add-atom &jobs (job $n))))
!(add-atom &marks (mark 0))
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
(= (work) (case (once (transform &jobs (take (job $n)) $n)) (($n $n) (Empty none))))
(= (waiting)
   (transaction
     (let* (($n (work))
            ($_ (fs:append-text READ "x"))
            ($sign (until CHANGED 4000))
            ($_ (add-atom &marks (mark 1))))
       (took $n $sign))))
"""
ONLY = WORKERS.replace("JOBS", "1") + """
(= (asked)
   (let $sign (until READ 4000)
     (transaction
       (let* (($marks (collapse (match &marks (mark $m) $m)))
              ($_ (fs:append-text CHANGED "x"))
              ($_ (io:sleep 200))
              ($n (work)))
         (took $n $sign)))))
"""

# The one that KEEPS the job begins again, and has to wait for the long one for more than
# a second.  The job is still its own.
KEEPS = WORKERS.replace("JOBS", "1") + """
!(add-atom &s (tok 1))
(= (long)
   (transaction
     (let* (($all (collapse (match &s (tok $x) $x))) ($_ (fs:append-text READ "x")) ($_ (io:sleep 2000)))
       (read (length $all)))))
(= (keeps) (let* (($sign (until CHANGED 4000)) ($_ (io:sleep 1150)) ($n KEEPS)) (kept $n)))
(= (others)
   (let* (($_ (until READ 4000)) ($_ (add-atom &s (tok 5))) ($_ (fs:append-text CHANGED "x"))
          ($sign (until NOTES 4000)) ($_ (io:sleep 50)) ($_ (add-atom &late (is 1)))
          ($_ (io:sleep 1400)) ($n (transaction (work))))
     (found $n $sign)))
!(collapse (hyperpose ((long) (keeps) (others))))"""
BOTH = WORKERS + """
(= (both $own $other $sign $wanted)
   (transaction
     (let* (($n (once (transform &jobs (take (job $own)) $own)))
            ($_ (fs:append-text $sign "x"))
            ($_ (until $wanted 4000))
            ($m (case (once (transform &jobs (take (job $other)) $other)) (($m $m) (Empty none)))))
       (has $n $m))))
!(let $began (current-time)
   (let $all (collapse (hyperpose (BRANCHES)))
     (println! (ended $all in (if (< (- (current-time) $began) 5) time (- (current-time) $began))))))"""
LOADS = """!(import! &self (library fs))
!(import! &self (library io))
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
(= (loads) (transaction (progn (import! &self parts/FILE) SIGN (until CHANGED 4000) THEN)))
(= (other) (let $_ WAIT (progn OTHER (fs:append-text CHANGED "x") other)))
!(collapse (hyperpose ((loads) (other))))
!(msort (collapse (match &self (row $x) $x)))
!(length (collapse (match &shelf (another) once)))"""


def loads(file, other, then="ended", quiet=False):
    """A transaction loads FILE, and does what THEN says once another branch has done OTHER.
    QUIET: it does nothing outside."""
    text = LOADS.replace("SIGN", "()" if quiet else '(fs:append-text READ "x")')
    text = text.replace("WAIT", "(io:sleep 200)" if quiet else "(until READ 4000)")
    return text.replace("FILE", file).replace("OTHER", other).replace("THEN", then).replace("parts", str(PARTS))


TRIES = WORKERS + """
(= (tries $n) (let $_ (fs:append-text NOTES (atom_concat $n "\\n")) (if (== $n 2) ok no)))
"""
REMAINS = r"\(Error .*OutsideEffectRemains.*\)"
# One that has the job 1 and has acted STAYS until CHANGED is there, or for a second or two: the
# others give the sign while that job is kept.
STAYS = """!(import! &self (library fs))
!(import! &self (library io))
!(import! &self waiting)
!(add-atom &jobs (job 1))
!(add-atom &marks (mark 0))
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
(= (stays)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (fs:append-text READ "x")) ($sign (until CHANGED 200)))
       (stayed $n $sign))))
(= (gets) (case (once (transform &jobs (take (job $n)) $n)) (($n $n) (Empty none))))
(= (tells $what)
   (let* (($_ (until READ 4000)) ($_ (io:sleep 100)) ($_ (add-atom &jobs $what)) ($_ (io:sleep 50))
          ($_ (fs:append-text CHANGED "x")))
     told))
"""
KEPT = r"^\(\(read 2\) \(kept 1\) \(found none seen\)\)$"
QUESTIONS = """(let $late (collapse (match &late (is $x) $x)))
     (let $_ (fs:append-text NOTES (atom_concat $n "\\n"))) (let $_ (add-atom &s (tok 7)))"""
# One that has acted for the job 1 takes the job 2 only after that, and stays for so long.
LATER = STAYS + """!(add-atom &jobs (job 2))
(= (takes-more $sign $ms)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (fs:append-text NOTES "acted\\n")) ($_ (until $sign 4000))
            ($more (remove-atom &jobs (job 2))) ($_ (io:sleep $ms)))
       (has $n $more))))
(= (keeps $ends)
   (let $_ (until NOTES 4000)
     (transaction
       (let* (($n (once (transform &jobs (take (job 2)) 2))) ($_ (fs:append-text READ "x")) ($_ (io:sleep 150))
              ($marks (collapse (match &marks (mark $m) $m))) ($_ (io:sleep 50)))
         (if (== $ends stands) (kept $n $marks) (empty))))))
(= (wants $ms)
   (let* (($_ (until NOTES 4000)) ($_ (io:sleep $ms)) ($n (case (once (transform &jobs (take (job 2)) 2)) (($n $n) (Empty none)))))
     (found $n)))
"""
# And two queues, where one that STAYS has the first job of the one.
ORDERED = """!(bind! &one (new-space queue))
!(bind! &two (new-space queue))
!(progn (add-atom &one (job 3)) (add-atom &one (job 4)) (add-atom &two (job 5)))
!(progn (add-atom &desks (at &one)) (add-atom &desks (at &two)))
(= (stays-first)
   (transaction
     (let* (($n (once (transform &one (take (job $x)) $x))) ($_ (fs:append-text READ "x")) ($sign (until CHANGED 200)))
       (stayed $n $sign))))
"""
# All branches of these run at once.
AT_ONCE = {
    # A search that has waited for it does not go before the one who keeps it, whatever has
    # come, and is answered when it is known.
    "the second alternative wants what another keeps, and the first can happen": (STAYS + """
(= (looks)
   (let* (($_ (until READ 4000))
          ($r (else (choose (transform &jobs (take sign) signed) (transform &jobs (take (job $n)) (got $n))) nothing)))
     (looked $r)))
!(collapse (hyperpose ((catch (stays)) (looks) (tells sign))))""",
        r"^\(\(stayed 1 seen\) \(looked signed\) told\)$", []),
    "another job comes while it waits for what another keeps": (STAYS + """
(= (takes) (let* (($_ (until READ 4000)) ($n (gets))) (took $n)))
!(collapse (hyperpose ((catch (stays)) (takes) (tells (job 2)))))""",
        r"^\(\(stayed 1 seen\) \(took 2\) told\)$", []),
    # The question is told of the mark and asks on.  So neither ends before the other, and the
    # one that comes last goes on.
    "a question asks for ever for what another keeps, who wants what it keeps": (STAYS + """
!(add-atom &jobs (job 2))
!(add-atom &marks (cap 1))
(= (asks-on) (case (once (transform &jobs (take (job 1)) 1)) (($n $n) (Empty (asks-on)))))
(= (inside)
   (let* (($n (once (transform &jobs (take (job 2)) 2))) ($all (collapse (match &marks (mark $m) $m)))
          ($_ (fs:append-text NOTES "x")) ($_ (until READ 4000)) ($_ (io:sleep 100)))
     (asks-on)))
(= (asks) (once (transform &marks (, (read (cap 1)) (let $n (inside))) (asked $n))))
(= (wants)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (fs:append-text READ "x")) ($_ (io:sleep 300))
            ($m (case (once (transform &jobs (take (job 2)) 2)) (($m $m) (Empty none)))))
       (has $n $m))))
(= (marks) (let* (($_ (until READ 4000)) ($_ (io:sleep 50)) ($_ (add-atom &marks (mark 1)))) marked))
!(collapse (hyperpose ((asks) (wants) (marks))))""", r"^\(\(has 1 2\) marked\)$", ["x"]),
    # It looks again once one of them has ended, whichever it found first, and also where that
    # one ends while it still looks: the question about the third takes longer.
    **{f"a rule wants what two others keep, and the {which} ends": (STAYS + f"""
!(add-atom &there (job 2))
!(add-atom &third (job 3))
!(progn {" ".join(f"(add-atom &desks (at {space}))" for space in spaces)})
(= (slowly $n) (if (== $n 3) (progn (fs:append-text NOTES "slowly\\n") (io:sleep 250) no) ok))
(= (fails)
   (transaction
     (let* (($_ (once (transform &there (take (job 2)) 2))) ($_ (fs:append-text NOTES "acted\\n")) ($_ (io:sleep 400)))
       (empty))))
!(await (transform &desks (, (read (at $s)) (take $s (job $n)) (read open) (let ok (slowly $n)))
                          (progn (println! (did $n)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take one) (println! (catch (stays)))))
!(await (transform &go (take two) (let $r (collapse (fails)) (println! (failed $r)))))
!(await (transform &go (take news) (let* (($_ (until READ 4000)) ($_ (until NOTES 4000)) ($_ (add-atom &desks open))) ())))
!(progn (add-atom &go one) (add-atom &go two) (add-atom &go news))
!(collapse (get-atoms &there))""",
        r"(?s)\A(?=.*^\(failed \(\)\)$).*^\(did 2\)\n.*^\(stayed 1 seen\)\n.*^\(\)$", wanted)
       for which, spaces, wanted in (("first it finds", ("&there", "&jobs"), ["acted"]),
                                     ("second it finds", ("&jobs", "&there"), ["acted"]),
                                     ("second it has found", ("&jobs", "&there", "&third"), ["acted", "slowly"]))},
    # A rule that a file leaves waits for the turn of another as any rule does.
    "a file leaves a rule, one job is kept, and it is somebody's turn for the other": (STAYS + """
!(add-atom &jobs (job 2))
(= (fails)
   (let $_ (until READ 4000)
     (transaction
       (let* (($_ (once (transform &jobs (take (job 2)) 2))) ($all (collapse (match &marks (mark $m) $m))) ($_ (io:sleep 200)))
         (empty)))))
(= (marks) (let* (($_ (until READ 4000)) ($_ (io:sleep 100)) ($_ (add-atom &marks (mark 1))) ($_ (io:sleep 200))) marked))
(= (leaves) (let* (($_ (marks)) ($_ (import! &self parts/wants)) ($_ (fs:append-text CHANGED "x"))) left))
!(collapse (hyperpose ((catch (stays)) (collapse (fails)) (leaves))))
!(collapse (get-atoms &jobs))""".replace("parts", str(PARTS)),
        r"(?s)\A\(did 2\)\n.*^\(\(stayed 1 seen\) \(\) left\)\n\(\)$", []),
    # The one that has read the tool has acted and stands in the line before the keeper.
    "a file leaves a rule that wants what one keeps and what another has read": (STAYS + """
!(add-atom &jobs (tool 1))
(= (looks)
   (transaction
     (let* (($all (collapse (match &jobs (tool $k) $k))) ($_ (fs:append-text NOTES "looked\\n")) ($_ (until CHANGED 4000)))
       (saw $all))))
(= (leaves) (let* (($_ (until READ 4000)) ($_ (import! &self parts/wants_both)) ($_ (fs:append-text CHANGED "x"))) left))
!(collapse (hyperpose ((catch (looks)) (let $_ (until NOTES 4000) (catch (stays))) (leaves))))
!(add-atom &jobs (job 2))""".replace("parts", str(PARTS)),
        r"(?s)\A\(did 2 1\)\n.*^\(\(saw \(1\)\) \(stayed 1 seen\) left\)$", ["looked"]),
    # What is first in the queue is free, and so is another job.
    "a rule wants what is first in a queue, and a job that another keeps": (STAYS + ORDERED + """
!(add-atom &jobs (job 2))
!(await (transform &jobs (, (take &one (job $k)) (take (job $n)) (read open)) (progn (println! (did $n $k)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take news) (let* (($_ (until READ 4000)) ($_ (add-atom &jobs open))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &one))""", r"(?s)^\(did 2 3\)\n.*^\(stayed 1 seen\)\n.*^\(\(job 4\)\)$", []),
    # Only that queue stands still, and only for the atoms it gives.
    # Whoever pops a queue or cuts it off waits as well, and then takes what is there.
    **{f"somebody {what} a queue whose first another keeps, who {ends}": (STAYS + ORDERED + f"""
(= (goes) (let* (($_ (until READ 4000)) ($r {does})) (done $r)))
(= (ends) (let* (($_ (until READ 4000)) ($_ (io:sleep 200)) ($_ (fs:append-text CHANGED "x"))) ended))
!(collapse (hyperpose ({keeper} (goes) (ends))))
!(collapse (get-atoms &one))""", rf"^\({said} \(done {gets}\) ended\)\n\({left}\)$", [])
       for ends, keeper, said in (("stands", "(catch (stays-first))", r"\(stayed 3 seen\)"),
                                  ("fails", "(collapse (transaction (let $_ (stays-first) (empty))))", r"\(\)"))
       for what, does, gets, left in (
           ("pops", "(space-pop &one)", *((r"\(job 4\)", "") if ends == "stands" else (r"\(job 3\)", r"\(job 4\)"))),
           ("cuts off", "(let $_ (space-truncate &one 0) all)", "all", ""))},
    # Two that have acted take one each, and the second stays longer: after the first job the
    # next one is another's, too.
    "somebody pops a queue, and of its first two jobs each is kept": (STAYS + ORDERED + """
!(add-atom &one (job 6))
(= (keeps $n $sign $ms)
   (transaction
     (let* (($_ (fs:append-text $sign "x")) ($r (remove-atom &one (job $n))) ($_ (until CHANGED 4000)) ($_ (io:sleep $ms)))
       (kept $n $r))))
(= (goes $ms) (let* (($_ (until READ 4000)) ($_ (until NOTES 4000)) ($_ (io:sleep $ms))) now))
!(collapse (hyperpose ((catch (keeps 3 READ 0)) (catch (keeps 4 NOTES 200))
                       (let* (($_ (goes 100)) ($next (space-pop &one))) (popped $next))
                       (let* (($_ (goes 200)) ($_ (fs:append-text CHANGED "x"))) ended))))""",
        r"^\(\(kept 3 true\) \(kept 4 true\) \(popped \(job 6\)\) ended\)$", ["x"]),
    "one has acted, and takes a job after that, which somebody else wants": (LATER + """
!(collapse (hyperpose ((catch (takes-more NOTES 1300)) (wants 100))))""", r"^\(\(has 1 true\) \(found none\)\)$", ["acted"]),
    # The same with a state: the other one has read it and set it first.
    "one has acted, and sets a state after that, for which another has acted": (STAYS + """
!(progn (change-state! left 1) (change-state! right 1))
(= (sets-more)
   (transaction
     (let* (($a (get-state left)) ($_ (change-state! left 2)) ($_ (fs:append-text NOTES "acted\\n")) ($_ (until READ 4000))
            ($b (get-state right)) ($_ (change-state! right (+ $b 10))) ($_ (io:sleep 400)))
       (had $a $b))))
(= (sets)
   (let $_ (until NOTES 4000)
     (transaction
       (let* (($b (get-state right)) ($_ (change-state! right (+ $b 1))) ($_ (fs:append-text READ "x")) ($_ (io:sleep 150))
              ($marks (collapse (match &marks (mark $m) $m))) ($_ (io:sleep 50)))
         (had $b $marks)))))
!(await (transform &go (take one) (println! (catch (sets-more)))))
!(await (transform &go (take two) (println! (catch (sets)))))
!(progn (add-atom &go one) (add-atom &go two))
!(now (get-state left) (get-state right))""", r"(?s)^\(had 1 \(0\)\)\n\(had 1 2\)\n.*^\(now 2 12\)$", ["acted"]),
    # Who sets it without having read it waits, too, however long that one stays.
    "somebody sets a state that another has read and set, and has acted for": (STAYS + """
!(change-state! left 1)
(= (counts)
   (transaction
     (let* (($a (get-state left)) ($_ (change-state! left (+ $a 1))) ($_ (fs:append-text READ "x")) ($sign (until CHANGED 4000)))
       (had $a $sign))))
(= (sets) (let* (($_ (until READ 4000)) ($_ (change-state! left 5))) set))
(= (ends) (let* (($_ (until READ 4000)) ($_ (io:sleep 1300)) ($_ (fs:append-text CHANGED "x"))) ended))
!(await (transform &go (take one) (println! (catch (counts)))))
!(await (transform &go (take two) (println! (sets))))
!(await (transform &go (take three) (println! (ends))))
!(progn (add-atom &go one) (add-atom &go two) (add-atom &go three))
!(now (get-state left))""", r"(?s)\A(?=.*^\(had 1 seen\)$)(?=.*^set$).*^\(now 5\)$", []),
    # Another job like it is no news to the one who has it, and may be what he waits for.
    "somebody adds the same job once more, and the one who keeps it waits for that": (STAYS + """
(= (stays-long)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1))) ($_ (fs:append-text READ "x")) ($sign (until CHANGED 4000)))
       (stayed $n $sign))))
(= (adds) (let* (($_ (until READ 4000)) ($_ (add-atom &jobs (job 1))) ($_ (fs:append-text CHANGED "x"))) added))
!(collapse (hyperpose ((catch (stays-long)) (adds))))
!(collapse (get-atoms &jobs))""", r"^\(\(stayed 1 seen\) added\)\n\(\(job 1\)\)$", []),
    # The first has taken it, too, before somebody else wants it, and has acted.
    "one that has acted for a job gives it up, and another has taken it, and somebody wants it": (LATER + """
!(collapse (hyperpose ((catch (takes-more READ 1500)) (collapse (keeps fails)) (wants 100))))""",
        r"^\(\(has 1 true\) \(\) \(found none\)\)$", ["acted"]),
    "a rule wants what is first in one of two queues, and another keeps it": (STAYS + ORDERED + """
!(await (transform &desks (, (read (at $s)) (take $s (job $n)) (read open)) (progn (println! (did $n)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take keeper) (println! (catch (stays-first)))))
!(await (transform &go (take news) (let* (($_ (until READ 4000)) ($_ (add-atom &desks open))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &one))""", r"(?s)^\(did 5\)\n.*^\(stayed 3 seen\)\n.*^\(\(job 4\)\)$", []),
    "a rule reads the queue whose first another keeps, and wants what is first in one of two": (STAYS + ORDERED + """
!(await (transform &desks (, (read &one (job $k)) (read (at $s)) (take $s (job $n)) (read open)) (progn (println! (did $k $n)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take keeper) (println! (catch (stays-first)))))
!(await (transform &go (take news) (let* (($_ (until READ 4000)) ($_ (add-atom &desks open))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &one))""", r"(?s)^\(did 3 5\)\n.*^\(stayed 3 seen\)\n.*^\(\(job 4\)\)$", []),
    "a rule wants a job that another keeps, and what is first in a queue": (STAYS + ORDERED + """
!(add-atom &jobs (job 2))
!(await (transform &jobs (, (take (job $n)) (take &one (job $k)) (read open)) (progn (println! (did $n $k)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take news) (let* (($_ (until READ 4000)) ($_ (add-atom &jobs open))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &one))""", r"(?s)^\(did 2 3\)\n.*^\(stayed 1 seen\)\n.*^\(\(job 4\)\)$", []),
    # One who has only read the queue stands in the line before the one who keeps its first.
    "a search wants what is first in a queue, which one has read and another keeps": (STAYS + ORDERED + """
(= (reads) (transaction (let* (($all (collapse (match &one (job $x) $x))) ($_ (fs:append-text NOTES "read\\n")) ($_ (io:sleep 600))) (saw $all))))
(= (takes) (let* (($_ (until READ 4000)) ($n (once (transform &one (take (job $x)) $x)))) (took $n)))
!(collapse (hyperpose ((catch (reads)) (let $_ (until NOTES 4000) (catch (stays-first))) (takes))))""",
        rf"^\((?:\(saw \(3 4\)\)|{REMAINS}) \(stayed 3 never\) \(took 4\)\)$", ["read"]),
    # What it does itself is no news to it: its question is asked once before the job goes, and
    # once more since it has gone.
    "a rule wants what another keeps, and has asked in vain about another job": (STAYS + """
!(add-atom &jobs (job 3))
(= (asks $n) (if (== $n 3) (progn (fs:append-text NOTES "asked\\n") no) ok))
!(await (transform &jobs (, (take (job $n)) (read open) (let ok (asks $n))) (println! (did $n))))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take news)
   (let* (($_ (until READ 4000)) ($_ (add-atom &jobs open)) ($_ (until NOTES 4000)) ($_ (io:sleep 200))
          ($_ (fs:append-text CHANGED "x"))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &jobs))""", r"(?s)^\(stayed 1 seen\)\n.*^\(\(job 3\) open\)$", ["asked", "asked"]),
    # The other's turn is over soon, and that is said to nobody but those who wait for it.
    **{f"{what} finds one job kept, and somebody whose turn it is for the other": (STAYS + """
!(add-atom &jobs (job 2))
(= (fails)
   (let $_ (until READ 4000)
     (transaction
       (let* (($_ (once (transform &jobs (take (job 2)) 2))) ($all (collapse (match &marks (mark $m) $m))) ($_ (io:sleep 200)))
         (empty)))))
(= (marks) (let* (($_ (until READ 4000)) ($_ (io:sleep 100)) ($_ (add-atom &marks (mark 1))) ($_ (io:sleep 200))) marked))
""" + rest, answer, [])
       for what, rest, answer in (
           ("a search", """(= (takes) (let* (($_ (marks)) ($n (gets)) ($_ (fs:append-text CHANGED "x"))) (took $n)))
!(collapse (hyperpose ((catch (stays)) (collapse (fails)) (takes))))""", r"^\(\(stayed 1 seen\) \(\) \(took 2\)\)$"),
           ("a rule", """!(await (transform &jobs (, (take (job $n)) (read open)) (progn (println! (did $n)) (fs:append-text CHANGED "x"))))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take other) (let $r (collapse (fails)) (println! (failed $r)))))
!(await (transform &go (take news) (let* (($_ (marks)) ($_ (add-atom &jobs open))) ())))
!(progn (add-atom &go keeper) (add-atom &go other) (add-atom &go news))
!(collapse (get-atoms &jobs))""", r"(?s)\A(?=.*^\(failed \(\)\)$).*^\(did 2\)\n.*^\(stayed 1 seen\)\n.*^\(open\)$"))},
    # Its question waits, and its thread with it.  The others at its space have their turns.
    "a rule asks for what another keeps, and one beside it wants something else": (STAYS + """
!(await (transform &go (, (take ask) (let $n (gets))) (println! (asked $n))))
!(await (transform &go (take sign) (fs:append-text CHANGED "x")))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take news)
   (let* (($_ (until READ 4000)) ($_ (add-atom &go ask)) ($_ (io:sleep 100)) ($_ (add-atom &go sign))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &jobs))""", r"(?s)\A(?=.*^\(stayed 1 seen\)$).*^\(asked none\)\n.*^\(\)$", []),
    "what waits for its next try is kept": (KEEPS.replace("KEEPS", """(transaction
     (let* (($n (work)) ($late (collapse (match &late (is $x) $x)))
            ($_ (fs:append-text NOTES (atom_concat $n "\\n"))) ($_ (add-atom &s (tok 7))) ($_ (io:sleep 100)))
       $n))"""), KEPT, ["1"]),
    "what waits for its next try is kept by a transform": (KEEPS.replace("KEEPS",
        "(once (transform &marks (, (read (mark 0)) (let $n (work)) " + QUESTIONS + " (let $_ (io:sleep 100))) $n))"),
        KEPT, ["1"]),
    "what waits for its next try is kept by a commit": (KEEPS.replace("KEEPS",
        "(once (transform &jobs (, (take (job $n)) " + QUESTIONS + ") $n))"), KEPT, ["1"]),
    "each wants what the next keeps": (BOTH.replace("JOBS", "1 2 3").replace("BRANCHES",
        "(catch (both 1 2 READ CHANGED)) (catch (both 2 3 CHANGED NOTES)) (catch (both 3 1 NOTES READ))"),
        f"^\\(ended \\((?:\\(has 1 2\\) {REMAINS} \\(has 3 none\\)|\\(has 1 none\\) \\(has 2 3\\) {REMAINS}|"
        f"{REMAINS} \\(has 2 none\\) \\(has 3 1\\))\\) in time\\)$", ["x"]),
    # The third waits for the first only, which has asked what this one changes: it is
    # the third that goes on, and nobody has worked in vain.
    "one of them waits for less": (BOTH.replace("JOBS", "1 2 3").replace("BRANCHES", "(asks) (both 2 3 CHANGED NOTES) (changes)")
        .replace("!(let $began", """(= (asks)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1)))
            ($marks (collapse (match &marks (mark $m) $m)))
            ($_ (fs:append-text READ "x")) ($_ (until NOTES 4000)) ($_ (io:sleep 200))
            ($m (case (once (transform &jobs (take (job 2)) 2)) (($m $m) (Empty none)))))
       (has $n $m))))
(= (changes)
   (let $_ (until READ 4000)
     (transaction
       (let* (($n (once (transform &jobs (take (job 3)) 3)))
              ($_ (fs:append-text NOTES "x")) ($_ (until CHANGED 4000)) ($_ (add-atom &marks (mark 1))))
         (has $n $n)))))
!(let $began""", 1), r"^\(ended \(\(has 1 none\) \(has 2 none\) \(has 3 3\)\) in time\)$", ["x"]),
}
# Whole programs, and what they print.
PROGRAMS = {
    # The other one took it first and acted then, so it is that one's, whoever ends first.
    "one has acted, and takes a job after that, which another has acted for": (LATER + """
!(collapse (hyperpose ((catch (takes-more READ 400)) (catch (keeps stands)))))
!(collapse (get-atoms &jobs))""", r"^\(\(has 1 false\) \(kept 2 \(0\)\)\)$", ["acted"]),
    # A rule does not stay for what another keeps, and the others at its space have their turns.
    "a rule wants what another keeps, and one beside it something else": (STAYS + """
!(await (transform &jobs (, (take (job $n)) (read open)) (println! (did $n))))
!(await (transform &jobs (take sign) (fs:append-text CHANGED "x")))
!(await (transform &go (take keeper) (println! (catch (stays)))))
!(await (transform &go (take news)
   (let* (($_ (until READ 4000)) ($_ (add-atom &jobs open)) ($_ (io:sleep 100)) ($_ (add-atom &jobs sign))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &jobs))""", r"(?s)^\(stayed 1 seen\)\n.*^\(open\)$", []),
    # It waits for the end of the other's turn, who then acts and keeps the job.  A turn is
    # waited for twice as long as its owner has lost before.  Nobody sees from outside that
    # it has begun, and its owner cannot say so without acting: so the first try, which the
    # mark ends, is a long one, and the second acts as soon as the rule wants the job.
    "a rule wants what another comes to keep, and one beside it something else": (STAYS + """
(= (keeps)
   (let $_ (fs:append-text BEGUN "x")
     (transaction
       (let* (($n (once (transform &jobs (take (job 1)) 1))) ($all (collapse (match &marks (mark $m) $m)))
              ($_ (if (== $all (0)) (until CHANGED 4000) (until OPENED 4000)))
              ($_ (fs:append-text READ "x")) ($sign (until CHANGED 4000)))
         (stayed $n $sign)))))
!(await (transform &jobs (, (take (job $n)) (read open)) (println! (did $n))))
!(await (transform &jobs (take sign) (fs:append-text CHANGED "x")))
!(await (transform &go (take keeper) (println! (catch (keeps)))))
!(await (transform &go (take news)
   (let* (($_ (until BEGUN 4000)) ($_ (io:sleep 1000)) ($_ (add-atom &marks (mark 1))) ($_ (io:sleep 500))
          ($_ (add-atom &jobs open)) ($_ (add-atom &jobs sign)) ($_ (fs:append-text OPENED "x"))) ())))
!(progn (add-atom &go keeper) (add-atom &go news))
!(collapse (get-atoms &jobs))""", r"(?s)^\(stayed 1 seen\)\n.*^\(open\)$", []),
    "an await wants what another keeps": (STAYS + """
(= (leaves)
   (let* (($_ (until READ 4000)) ($_ (await (transform &jobs (take (job $n)) (println! (did $n)))))
          ($_ (fs:append-text CHANGED "x")))
     left))
!(collapse (hyperpose ((catch (stays)) (leaves))))
!(add-atom &jobs (job 2))""", r"(?s)\A\(did 2\)\n.*^\(\(stayed 1 seen\) left\)$", []),
    # It waits until that one has ended, who waits in vain for the file to be loaded.
    "a file takes what another keeps": (STAYS + """
(= (loads)
   (let* (($_ (until READ 4000)) ($_ (import! &self parts/takes)) ($_ (fs:append-text CHANGED "x"))) loaded))
!(collapse (hyperpose ((catch (stays)) (loads))))
!(collapse (match &marks (taken $n) $n))""".replace("parts", str(PARTS)),
        r"^\(\(stayed 1 never\) loaded\)\n\(\)$", []),
    "a file leaves a rule for what another keeps": (STAYS + """
(= (leaves)
   (let* (($_ (until READ 4000)) ($_ (import! &self parts/wants)) ($_ (fs:append-text CHANGED "x"))) left))
!(collapse (hyperpose ((catch (stays)) (leaves))))
!(add-atom &jobs (job 2))""".replace("parts", str(PARTS)), r"(?s)\A\(did 2\)\n.*^\(\(stayed 1 seen\) left\)$", []),
    # The second begins again while the first waits for it: the job of the first is not
    # free, and there is its own.
    "what another keeps is left to it": (WORKERS.replace("JOBS", "1 2") + """
(= (asked)
   (let $sign (until READ 4000)
     (transaction
       (let* (($n (work))
              ($marks (collapse (match &marks (mark $m) $m)))
              ($late (collapse (match &late (is $x) $x)))
              ($_ (fs:append-text NOTES (atom_concat $n "\\n")))
              ($_ (fs:append-text CHANGED "x"))
              ($_ (io:sleep 600)))
         (took $n $sign)))))
(= (late) (let* (($sign (until CHANGED 4000)) ($_ (io:sleep 200)) ($_ (add-atom &late (is 1)))) (told $sign)))
!(collapse (hyperpose ((waiting) (asked) (late))))
!(collapse (get-atoms &jobs))""", r"^\(\(took 1 seen\) \(took 2 seen\) \(told seen\)\)\n\(\)$", ["2"]),
    # There is no other job: then the first, which has worked on it, goes on.
    "there is only what another keeps": (ONLY + """
!(collapse (hyperpose ((waiting) (asked))))
!(collapse (get-atoms &jobs))""", r"^\(\(took 1 seen\) \(took none seen\)\)\n\(\)$", []),
    "there is only what another keeps, for three": (ONLY + """
!(collapse (hyperpose ((waiting) (asked) (asked) (asked))))
!(collapse (get-atoms &jobs))""",
        r"^\(\(took 1 seen\) \(took none seen\) \(took none seen\) \(took none seen\)\)\n\(\)$", []),
    # Each keeps one, and one waits for that of the other, which only wants any: a third.
    "each keeps one, and another is free": (WORKERS.replace("JOBS", "1 2 3") + """
(= (any)
   (transaction
     (let* (($n (once (transform &jobs (take (job 1)) 1)))
            ($_ (fs:append-text READ "x")) ($_ (until CHANGED 4000)) ($_ (io:sleep 200)) ($m (work)))
       (has $n $m))))
(= (this)
   (transaction
     (let* (($n (once (transform &jobs (take (job 2)) 2)))
            ($_ (fs:append-text CHANGED "x")) ($_ (until READ 4000))
            ($m (case (once (transform &jobs (take (job 1)) 1)) (($m $m) (Empty none)))))
       (has $n $m))))
!(collapse (hyperpose ((any) (this))))""", r"^\(\(has 1 3\) \(has 2 none\)\)$", []),
    # Both have worked, and none can go on without what the other has: one is told that
    # it cannot, at once.
    "each wants what the other keeps": (BOTH.replace("JOBS", "1 2")
        .replace("BRANCHES", "(catch (both 1 2 READ CHANGED)) (catch (both 2 1 CHANGED READ))"),
        f"^\\(ended \\((?:\\(has 1 2\\) {REMAINS}|{REMAINS} \\(has 2 1\\))\\) in time\\)$", []),
    # The question has refused both of the first kind, and has noted it: it is not asked
    # again where the search looks again, since it had to wait or since another has come.
    "what is refused is not asked again after a wait": (TRIES.replace("JOBS", "1 1 2") + """
(= (gives-up)
   (transaction
     (let* (($n (once (transform &jobs (take (job 2)) 2))) ($_ (fs:append-text READ "x")) ($_ (io:sleep 600)))
       (empty))))
(= (waits)
   (let $_ (until READ 4000)
     (transaction (let $n (once (transform &jobs (, (take (job $n)) (let ok (tries $n))) $n)) (did $n)))))
!(collapse (hyperpose ((gives-up) (waits))))
!(collapse (get-atoms &jobs))""", r"^\(\(did 2\)\)\n\(\(job 1\) \(job 1\)\)$", ["1", "1", "2"]),
    "what is refused is not asked again when another comes": (TRIES.replace("JOBS", "1") + """
(= (slowly $n) (progn (fs:append-text READ "x") (io:sleep 400) (tries $n)))
(= (finds)
   (transaction (let $n (once (transform &jobs (, (take (job $n)) (let ok (slowly $n))) $n)) (did $n))))
(= (comes) (let* (($_ (until READ 4000)) ($_ (io:sleep 100)) ($_ (add-atom &jobs (job 2)))) came))
!(collapse (hyperpose ((finds) (comes))))
!(collapse (get-atoms &jobs))""", r"^\(\(did 2\) came\)\n\(\(job 1\)\)$", ["1", "2"]),
    # A file that another branch has loaded meanwhile is loaded: the step begins again, and
    # has loaded nothing.
    "a file that it has loaded is loaded by another": (
        loads("rows", "(import! &self parts/rows)"), r"^\(ended other\)\n\(1 2 3 40\)\n1$", []),
    "a file that it has loaded is loaded by another transaction": (
        loads("rows", "(transaction (import! &self parts/rows))"), r"^\(ended other\)\n\(1 2 3 40\)\n1$", []),
    "a file that it has loaded is loaded by a file": (
        loads("rows", "(transaction (import! &self parts/both))"), r"^\(ended other\)\n\(1 2 3 5 40\)\n1$", []),
    # Such a file leaves nothing in the space that would tell it so.
    "a file that says something, which it has loaded, is loaded by another": (
        loads("says", "(import! &self parts/says)", quiet=True), r"\A\(loaded now\)\n(true\n)*\(ended other\)\n\(\)\n0$", []),
    "a file that says something, which it has loaded, is loaded by another transaction": (
        loads("says", "(transaction (import! &self parts/says))", quiet=True),
        r"\A\(loaded now\)\n(true\n)*\(ended other\)\n\(\)\n0$", []),
    # What the file has read there is read by the step.
    "what a file has read, which it has loaded, is changed by another": (
        loads("notes", "(add-atom &self (row 9))", "(collapse (match &self (noted $rows) $rows))"),
        r"^\(\(\(9\)\) other\)\n\(9\)\n0$", []),
    # What it has loaded nobody else finds before it stands.
    "a file that it has loaded is loaded by another, and it fails": (
        loads("rows", "(transaction (import! &self parts/rows))", "(empty)"),
        r"^\(other\)\n\(1 2 3 40\)\n1$", []),
    # Whoever takes the same waits as long as it takes: each is taken once.
    "work of more than a second": ("""!(import! &self (library fs))
!(import! &self (library io))
!(collapse (let $n (superpose (1 2 3)) (add-atom &jobs (job $n))))
(= (work)
   (transaction
     (let* (($n (once (match &jobs (job $n) $n)))
            ($_ (remove-atom &jobs (job $n)))
            ($_ (fs:append-text NOTES (atom_concat $n "\\n")))
            ($_ (io:sleep 1500)))
       $n)))
!(msort (collapse (hyperpose ((work) (work) (work)))))
!(collapse (get-atoms &jobs))""", r"\(1 2 3\)\n\(\)", ["1", "2", "3"]),
    # Each try has more time than those before it, so that one is long enough.
    "a second is not enough, and others change it all the time": ("""!(import! &self (library fs))
!(import! &self (library io))
!(add-atom &s (tok 0))
(= (step)
   (let $found (transaction (let* (($all (collapse (match &s (tok $x) $x)))
                                   ($_ (fs:append-text NOTES "once\\n"))
                                   ($_ (io:sleep 1500)))
                              (found (length $all))))
     (progn (fs:append-text CHANGED "x") $found)))
(= (other $n $until)
   (if (fs:exists CHANGED) ended
       (if (> (current-time) $until) never
           (progn (add-atom &s (tok $n)) (io:sleep 5) (other (+ $n 1) $until)))))
!(collapse (hyperpose ((step) (other 1 (+ (current-time) 30)))))""",
        r"\(\(found \d+\) ended\)", ["once"]),
    # What one has begun nobody else knows before it is committed, so nobody disturbs another.
    "each has many requests of its own": ("""!(import! &self (library io))
(= (begins-and-cancels $left)
   (if (== $left 0) done
       (let* (((io:pending $id) (io:submit (timer:after 600000))) ($_ (io:status $id)) ($_ (io:cancel $id)))
         (begins-and-cancels (- $left 1)))))
!(collapse (hyperpose ((transaction (begins-and-cancels 1000)) (transaction (begins-and-cancels 1000))
                       (transaction (begins-and-cancels 1000)) (transaction (begins-and-cancels 1000)))))""",
        r"\(done done done done\)", []),
}

# A space is read through its index once it has a number of atoms.
MORE = "".join(f"\n(more {n})\n!(add-atom &s (more {n}))" for n in range(20))


def start(binary, workers, text, folder):
    """Run TEXT, whose files are in FOLDER, and read what it noted."""
    program = Path(folder) / "program.metta"
    for file in ("read", "changed", "notes", "begun", "opened"):
        text = text.replace(file.upper(), f'"{folder}/{file}"')
    program.write_text(text)
    profile = ["--profile", "extended"] if "(new-space queue)" in text else []
    # They wait more than they compute: only one that begins again without end needs so much of a processor.
    done = subprocess.run([binary, "--lang", "petta", *profile, "--num-threads", str(workers), str(program)],
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=120,
                          preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (30, 30)))
    notes = Path(folder) / "notes"
    return done, notes.read_text().splitlines() if notes.exists() else []


def run(binary, workers, more, name):
    with tempfile.TemporaryDirectory(prefix="cetta-steps-", dir=os.environ.get("TMPDIR")) as folder:
        whole = PROGRAMS.get(name) or AT_ONCE.get(name)
        if whole:
            text, right, wanted = whole
            done, notes = start(binary, workers, text, folder)
            if done.returncode == 0 and re.search(right, done.stdout, re.M) and sorted(notes) == wanted:
                return None
            return f"FAIL: {name} on {workers} workers, status {done.returncode}, noted {notes}\n{done.stdout}"
        setup, body, change, touches, right = STEPS[name]
        setup += MORE if more else ""
        body = body.replace("WAIT", '(fs:append-text READ "x") (until CHANGED 4000)')
        done, notes = start(binary, workers, FRAME.format(setup=setup, body=body, change=change), folder)
    if right.startswith("OutsideEffect") and done.returncode == 2 and re.search(right, done.stdout) and len(notes) < 2:
        return None
    found = re.search(r"\(found seen (.*?)\)(?= \(changed|\)$)", done.stdout, re.M)
    changed = re.search(r"\(changed seen ([\d.e-]+)\)", done.stdout)
    if done.returncode == 0 and found and changed and found[1] == right and len(notes) < 2 and \
            float(changed[1]) < (5 if touches else 0.5):
        return None
    return f"FAIL: {name} on {workers} workers{' in a larger space' if more else ''}, status {done.returncode}, wanted {right}" \
           f"{'' if touches else ' and no wait'}{'' if len(notes) < 2 else ', asked more than once'}\n{done.stdout}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    # SWI-Prolog tells a relation which answer is wanted: another one is another question.
    told = b"libswipl" in options.binary.read_bytes()
    cases = [(workers, more, name) for name in STEPS if not (told and name == "another answer is chosen")
             for workers in (2, 4) for more in (False, True)]
    cases += [(workers, False, name) for name in PROGRAMS for workers in (2, 4)]
    cases += [(4, False, name) for name in AT_ONCE]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = [text for text in pool.map(lambda case: run(binary, *case), cases) if text]
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(cases)} runs"
    print(f"PASS: transactions rest on what they have used and act once, in {len(cases)} runs")


if __name__ == "__main__":
    main()
