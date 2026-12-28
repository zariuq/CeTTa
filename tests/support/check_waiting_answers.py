#!/usr/bin/env python3
"""What the answers of a transform rest on while they wait.

A question of a transform can write and have several answers.  The first fires, and what
the question did is done with it; the others wait until they are asked for, and each fires
if what it has read still is as it was, apart from what its own firing has changed, in this
question or in a later one.  What another alternative of the question has changed counts,
as what anybody else has.  That is so on one thread, where a question writes to the spaces
themselves, and beside other branches, where what it does is one step that writes to copies
until its first answer fires.  So every program here answers the same in both ways."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import resource
import shlex
import subprocess
import tempfile

FRAME = """!(import! &self (library lib_transform))
!(import! &self (library fs))
!(import! &self (library io))
!(bind! &s (new-space))
!(bind! &log (new-space))
!(add-atom &s (item 1))
(= (three) (superpose (1 2 3)))
(= (put $space $atom) (let $_ (add-atom $space $atom) (three)))
(= (does $_) True)
(= (until $sign $left)
   (if (== $left 0) never
       (if (fs:exists $sign) seen (progn (io:sleep 5) (until $sign (- $left 1))))))
{definitions}
(= (work) (let $_ {first} {around}))
"""
ANSWERS = "(collapse (let $answer {transform} (println! (answer $answer))))"
ALONE = "!(let $_ (work) done)\n"
BESIDE = "(= (other) {other})\n!(let $_ (collapse (hyperpose ((work) {others}))) done)\n"
LEFT = "".join(f"!(let $_ (collapse (let $a (get-atoms &{name}) (println! (left {name} $a)))) done)\n" for name in ("s", "log"))
EACH = "(got 1) (got 2) (got 3)"
ROWS = "\n".join(f"!(add-atom &s (r {n}))" for n in (1, 2, 3))
ALIKE = "\n".join("!(add-atom &s (r 1))" for _ in range(3))


def asks(body):
    """One question, whose answers are those of BODY."""
    return f"(= (q) {body})", "(transform &s (let $y (q)) (got $y))"


def with_each(found):
    return " ".join(f"(got ({found} {n}))" for n in (1, 2, 3))


def joined(pattern):
    """Write who 9 before asking for the grants of those present."""
    rows = "\n".join(f"!(add-atom &log ({row}))" for row in ("who 7", "who 8", "grant 7"))
    return rows + "\n" + asks(
        f"(let $_ (add-atom &log (who 9)) (let $n (collapse (match &log {pattern} $x)) (let $y (three) ($n $y))))")[0]


# The second leg asks for grants 7, 8 and 9, including the two missing grants.
# An independent last leg also reads every grant, including one for nobody here.
JOIN = joined("(, (who $x) (grant $x))")
ALL_GRANTS = joined("(, (who $x) (grant $x) (grant $any))")
FIRST = "(got ((7) 1))"
# What is defined, the transform, and its answers.
CASES = {
    # The question changes nothing: nothing is to be committed.
    "rows, and it changed nothing": (*asks(
        "(let $n (collapse (match &s (item $x) $x)) (let $y (three) ($n $y)))"), with_each("(1)")),
    "rows, it changed nothing, and who asks adds one": (
        asks("(let $n (collapse (match &s (item $x) $x)) (let $y (three) ($n $y)))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (add-atom &s (item 2)) $x))", "(got ((1) 1))"),
    # What the transform itself has read, before the question wrote there or after.
    "a row": ("", "(transform &s (, (item $x) (let $y (put &s (mark)))) (got $y))", EACH),
    "a row of a space written before": ("", "(transform &s (, (let $y (put &s (mark))) (item $x)) (got $y))", EACH),
    "a row of another space": ("!(add-atom &log (r 5))",
                               "(transform &s (, (let $y (put &log (mark))) (read &log (r $x))) (got $y))", EACH),
    "a row that is taken": ("", "(transform &s (, (let $y (put &s (mark))) (take (item $x))) got)", "got"),
    "a row that is taken, one for each": (
        "!(add-atom &s (item 1))\n!(add-atom &s (item 1))",
        "(transform &s (, (let $y (put &s (mark))) (take (item $x))) got)", "got got got"),
    "a row the question wrote is taken": (
        "", "(transform &s (, (let $y (put &s (extra))) (take (extra))) got)", "got"),
    "that there is none": ("", "(transform &s (, (absent (gone)) (let $y (put &s (mark)))) (got $y))", EACH),
    "that there is none, asked after": (
        "", "(transform &s (, (let $y (put &s (mark))) (absent (gone))) (got $y))", EACH),
    "that there is none, and then it wrote one": (
        "", "(transform &s (, (absent (gone)) (let $y (put &s (gone)))) (got $y))", EACH),
    "all of a kind, and then it wrote one more": (
        "", "(transform &s (, (collect (item $i) $all) (let $y (put &s (item 2)))) (got ($all $y)))",
        with_each("((item 1))")),
    "all of a kind": ("", "(transform &s (, (collect (item $i) $all) (let $y (put &s (mark)))) (got ($all $y)))",
                      with_each("((item 1))")),
    "all of a kind, asked after": (
        "", "(transform &s (, (let $y (put &s (item 2))) (collect (item $i) $all)) (got ($all $y)))",
        with_each("((item 1) (item 2))")),
    "the only one": ("", "(transform &s (, (let $y (put &s (mark))) (unique (item $i))) (got $y))", EACH),
    "the only one, and then it wrote another": (
        "", "(transform &s (, (unique (item $i)) (let $y (put &s (item 2)))) (got $y))", EACH),
    "every row": ("", "(transform &s (, (let $y (put &s (mark))) (all (item $x))) (got $y))", EACH),
    "rows, made into a space": ("", "(transform &s (let $y (put &s (mark))) (got $y) &log)", "1 1 1"),
    # What the question has read.
    "a match of what it wrote": (*asks(
        "(let $_ (add-atom &log (a)) (let $n (collapse (match &log (a) here)) (let $y (three) ($n $y))))"),
        with_each("(here)")),
    "a match, and then it wrote something else": (*asks(
        "(let $n (collapse (match &log (a) here)) (let $_ (add-atom &log (b)) (let $y (three) ($n $y))))"),
        with_each("()")),
    "a match, and then it wrote that": (*asks(
        "(let $n (collapse (match &log (a) here)) (let $_ (add-atom &log (a)) (let $y (three) ($n $y))))"),
        with_each("()")),
    "a match, and then it removed that": (
        "!(add-atom &log (a))\n" + asks("(let $n (collapse (match &log (a) here)) (let $_ (remove-atom &log (a))"
                                        " (let $y (three) ($n $y))))")[0],
        asks("")[1], with_each("(here)")),
    "facts of the program": (*asks(
        "(let $_ (add-atom &self (fact)) (let $n (collapse (match &self (fact) here)) (let $y (three) ($n $y))))"),
        with_each("(here)")),
    "a whole space it wrote to": (*asks(
        "(let $_ (add-atom &log (a)) (let $n (collapse (get-atoms &log)) (let $y (three) ($n $y))))"),
        with_each("((a))")),
    "a whole space, and then it wrote there": (*asks(
        "(let $n (collapse (get-atoms &log)) (let $_ (add-atom &log (a)) (let $y (three) ($n $y))))"),
        with_each("()")),
    "its answers are rows": (
        ROWS + "\n(= (rows) (let $_ (add-atom &s (used)) (match &s (r $x) $x)))",
        "(transform &s (let $x (rows)) (got $x))", EACH),
    "a space it made": (*asks(
        "(let $w (new-space) (let $_ (add-atom $w (a)) (let $n (collapse (match $w (a) here))"
        " (let $_ (add-atom &log (b)) (let $y (three) ($n $y))))))"), with_each("(here)")),
    "a name that nothing had": (*asks(
        "(let $n (collapse (match &fresh (a) here)) (let $_ (add-atom &fresh (a)) (let $y (three) ($n $y))))"),
        with_each("()")),
    "in a transaction of its own": (*asks(
        "(let $n (transaction (let $_ (add-atom &log (a)) (collapse (match &log (a) here)))) (let $y (three) ($n $y)))"),
        with_each("(here)")),
    "before and in a transaction of its own": (*asks(
        "(let $n (collapse (match &log (a) here)) (let $_ (transaction (add-atom &log (a))) (let $y (three) ($n $y))))"),
        with_each("()")),
    "in a transaction of its own that fails": (*asks(
        "(let $n (collapse (transaction (let $_ (add-atom &log (a)) (match &log (b) here))))"
        " (let $_ (add-atom &log (c)) (let $y (three) ($n $y))))"), with_each("()")),
    "a transform of its own, whose answers wait": (
        "(= (q) (put &log (mark)))",
        "(transform &s (let $x (transform &s (let $y (q)) (inner $y))) (got $x))",
        "(got (inner 1)) (got (inner 2)) (got (inner 3))"),
    # Rows that are chosen one by one.
    "rows, of which each firing takes its own": (
        ROWS, "(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z)) (take (r $x))) (got $x))",
        EACH),
    "rows that are alike, of which each firing takes one": (
        ALIKE, "(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z)) (take (r $x))) (got $x))",
        "(got 1) (got 1) (got 1)"),
    "rows that are alike, read before the first is written": (
        ALIKE, "(transform &s (, (let $x (match &s (r $z) $z)) (let $_ (add-atom &log (used))) (take (r $x))) (got $x))",
        "(got 1) (got 1) (got 1)"),
    "rows that are alike, thinned out by a question and by who asks": (
        ALIKE + "\n!(add-atom &s (r 1))\n!(add-atom &s (spare))"
        "\n(= (thins $n) (if (== $n 0) done"
        " (let $_ (collapse (once (transform &s (take (r 1)) gone))) (thins (- $n 1)))))",
        "(let $x (transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z))"
        " (let True (does (collapse (transform &s (, (take (spare)) (take (r 1))) gone))))) (got $x))"
        " (let $_ (thins 2) $x))", "(got 1) (got 1)"),
    "after a question that wrote and had no answer": (
        "!(add-atom &s (item 2))\n(= (tries $x) (let $_ (add-atom &s (tried $x)) (if (== $x 1) (empty) (three))))",
        "(transform &s (, (item $x) (let $y (tries $x))) (got $y))", EACH),
    "rows that are alike, all but one of them gone": (
        ALIKE + "\n(= (thin) (let $_ (remove-atom &s (r 1)) True))",
        "(transform &s (, (item 1) (let $x (match &s (r $z) $z)) (let True (thin))) (got $x))", "(got 1)"),
    "rows it wrote, of which another question removes one": (
        "(= (each) (let $x (superpose (1 2 3)) (let $_ (add-atom &s (r $x)) $x)))",
        "(transform &s (, (let $x (each)) (r $x)"
        " (let True (if (== $x 3) (does (remove-atom &s (r 2))) True))) (got $x))", "(got 1) (got 3)"),
    # What fires, and who asks, changes what the others have read, or something else.
    "what a firing makes": (*(asks("(let $n (collapse (match &log (got $_) here)) (put &s (mark)))")[0],
                              "(transform &s (let $y (q)) (got $y) &log)"), "1"),
    "what a firing makes is something else": (*(asks("(let $n (collapse (match &log (a) here)) (put &s (mark)))")[0],
                                                "(transform &s (let $y (q)) (got $y) &log)"), "1 1 1"),
    "what a firing takes": ("(= (q) (let $n (collapse (match &s (item $_) here)) (put &log (mark))))",
                            "(transform &s (, (let $y (q)) (take (item 1))) got)", "got"),
    "who asks changes it": (
        asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (seen $z) $z)) (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (add-atom &log (seen $x)) $x))", "(got (() 1))"),
    "who asks changes something else": (
        asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (a) here)) (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (add-atom &log (seen $x)) $x))", with_each("(here)")),
    "who asks removes something else": (
        "!(add-atom &log (b))\n" + asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (a) here))"
                                        " (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (remove-atom &log (b)) $x))", with_each("(here)")),
    "who asks removes something else, and it wrote after it read": (
        "!(add-atom &log (b))\n" + asks("(let $n (collapse (match &log (a) here)) (let $_ (add-atom &log (c))"
                                        " (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (remove-atom &log (b)) $x))", with_each("()")),
    "what a firing makes where the question wrote": (
        asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (got $_) here)) (three)))")[0],
        "(transform &s (let $y (q)) (got $y) &log)", "1"),
    "what a firing makes, and then who asks writes": (
        asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (got $_) here)) (three)))")[0],
        "(let $x (transform &s (let $y (q)) (got $y) &log) (let $_ (add-atom &log (other)) $x))", "1"),
    "who asks gives the name to another space": (
        "!(bind! &w (new-space))\n" + asks("(let $_ (add-atom &w (a)) (let $n (collapse (match &w (a) here))"
                                          " (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (collapse (bind! &w (new-space))) $x))", with_each("(here)")),
    # The first alternative asks for what the second one puts there.
    **{f"a name to which the next question gives a space{also}": (
        "(= (q) (let $n (collapse (match &fresh (a) here)) (1 $n)))\n(= (q) (let $_ (add-atom &fresh (a)) (2 ())))\n"
        "(= (next (1 $n)) (add-atom &fresh (b)))\n(= (next (2 $n)) done)",
        f"(let $x (transform &s (, (let $y (q)) (let $_ (next $y))) (got $y)) {then})", wanted)
       for also, then, wanted in (
           ("", "$x", "(got (2 ()))"),
           (", and who asks adds something else", "(let $_ (add-atom &fresh (c)) $x)", "(got (2 ()))"),
           (", and who asks takes that away", "(let $_ (remove-atom &fresh (a)) $x)", "(got (2 ()))"),
           (", and who asks adds that", "(let $_ (add-atom &fresh (a)) $x)", "(got (2 ()))"),
           (", and who asks puts it there again",
            "(let $_ (remove-atom &fresh (a)) (let $_ (add-atom &fresh (a)) $x))", "(got (2 ()))"))},
    "who asks gives a name that nothing had to another space": (
        asks("(let $n (collapse (match &fresh (a) here)) (let $_ (add-atom &fresh (b)) (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (collapse (bind! &fresh (new-space))) $x))", "(got (() 1))"),
    "who asks gives a name that nothing had to another space, and puts it there": (
        asks("(let $n (collapse (match &fresh (a) here)) (let $_ (add-atom &fresh (b)) (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (collapse (bind! &fresh (new-space)))"
        " (let $_ (add-atom &fresh (a)) $x)))", "(got (() 1))"),
    "who asks gives the name to another space, and it had put there what it asked for": (
        asks("(let $n (collapse (match &fresh (a) here)) (let $_ (add-atom &fresh (a)) (let $y (three) ($n $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (collapse (bind! &fresh (new-space))) $x))", "(got (() 1))"),
    "what a firing makes is something else, and the question wrote that": (
        asks("(let $n (collapse (match &log (a) here)) (let $_ (add-atom &log (a)) (three)))")[0],
        "(transform &s (let $y (q)) (got $y) &log)", "1 1 1"),
    "who asks adds a row that may be it": (
        "\n".join(f"!(add-atom &log (x {n}))" for n in range(6)) + "\n" +
        asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (seen 1) here)) (let $y (three) ($n $y))))")[0] +
        "\n(= (pads $n) (if (== $n 0) done (let $_ (add-atom &log (z $n)) (pads (- $n 1)))))",
        "(let $x (transform &s (, (let $y (q)) (let True (does (remove-atom &log (x $_))))) (got $y))"
        " (let $_ (add-atom &log (seen $any)) (let $p (pads 9) $x)))", "(got (() 1))"),
    "who asks adds what there was none of, among so many others": (
        "(= (fills $w $n) (if (== $n 0) done (let $_ (add-atom $w (row $n)) (fills $w (- $n 1)))))"
        "\n(= (others $w $n) (if (== $n 0) (add-atom $w (gone)) (let $_ (add-atom $w (z $n)) (others $w (- $n 1)))))"
        "\n(= (after $n) (let $w (new-space) (let $a (transaction (fills $w 30)) (let $b (add-atom $w (item 1))"
        " (length (collapse (let $x (transform $w (, (let $y (put $w (mark))) (absent (gone))) (got $y))"
        " (let $_ (others $w $n) $x))))))))",
        "(let $n (superpose (" + " ".join(map(str, range(40))) + ")) (after $n))", " ".join(["1"] * 40)),
    **{f"a join, and who asks {what}": (
        JOIN, f"(let $x (transform &s (let $y (q)) (got $y)) (let $_ ({act}) $x))", wanted) for what, act, wanted in (
            ("adds a grant that nobody has asked for", "add-atom &log (grant 99)", with_each("(7)")),
            ("adds one for whom it had found", "add-atom &log (grant 8)", FIRST),
            ("adds one for whom it had written", "add-atom &log (grant 9)", FIRST),
            ("adds one for anybody", "add-atom &log (grant $any)", FIRST),
            ("removes what it had found", "remove-atom &log (grant 7)", FIRST),
            ("adds somebody", "add-atom &log (who 5)", FIRST),
            ("removes what it had written", "remove-atom &log (who 9)", FIRST))},
    "a join that also asks for all grants, and who asks adds a grant": (
        ALL_GRANTS, "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (add-atom &log (grant 99)) $x))", FIRST),
    "who asks wants one": (*(asks("(put &log (a))")[0], "(once (transform &s (let $y (q)) got))"), "got"),
    "who asks wants one in a transaction": (
        *(asks("(put &log (a))")[0], "(transaction (transform &s (let $y (q)) got))"), "got"),
    # What a later question of the same firing has changed: that was not so when the first was asked.
    "another question wrote that": (
        "(= (q $x) (collapse (match &log (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (add-atom &log (a))))) (got $n))", "(got ())"),
    "another question wrote something else": (
        "(= (q $x) (collapse (match &log (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (add-atom &log (b))))) (got $n))", "(got ())"),
    "another question wrote something else in a transaction": (
        "(= (q $x) (collapse (match &log (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (transaction (add-atom &log (b)))))) (got $n))",
        "(got ())"),
    "another question wrote that in a transaction": (
        "(= (q $x) (collapse (match &log (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (transaction (add-atom &log (a)))))) (got $n))", "(got ())"),
    "another question wrote to the whole space read": (
        "(= (q $x) (collapse (get-atoms &log)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (add-atom &log (a))))) (got $n))", "(got ())"),
    "another question removed the row": (
        ROWS, "(transform &s (, (let $x (match &s (r $z) $z)) (let True (does (remove-atom &s (r $x))))) (got $x))", EACH),
    "another question removed another row": (
        ROWS + "\n!(add-atom &s (other))",
        "(transform &s (, (item 1) (let $x (once (match &s (r $z) $z))) (let True (does (remove-atom &s (other)))))"
        " (got $x))", "(got 1)"),
    "another question gave the name": (
        "(= (q $x) (collapse (match &fresh (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (add-atom &fresh (a))))) (got $n))", "(got ())"),
    "another question gave the name for something else": (
        "(= (q $x) (collapse (match &fresh (a) here)))",
        "(transform &s (, (item $x) (let $n (q $x)) (let True (does (add-atom &fresh (b))))) (got $n))", "(got ())"),
}
# Who asks changes something after each answer, and all the answers rest on what one question
# has read: for each of them only that is judged which has changed since the one before.
FILLS = """
(= (fills $space $n) (if (== $n 0) done (let $_ (add-atom $space (z $n)) (fills $space (- $n 1)))))
(= (one-less $row) (let $_ (collapse (once (transform &s (take $row) gone))) done))
(= (rows $n) (if (== $n 0) done (let $_ (add-atom &s (r $n)) (rows (- $n 1)))))"""
MANY = "(fills &log 30)"


def then(transform, *acts):
    """TRANSFORM, and what who asks does after each of its answers."""
    return f"(let $x {transform} " + "".join(f"(let $_ {act} " for act in acts) + "$x" + ")" * (len(acts) + 1)


def saw(pattern, found, *acts, more=""):
    """What is asked for once is (PATTERN FOUND)'s, and there are (grant 7) and MORE of it."""
    return (more + "!(add-atom &log (grant 7))" + FILLS + "\n" + asks(
        f"(let $_ (add-atom &log (a)) (let $n (collapse (match &log {pattern} {found})) (let $y (three) ($n $y))))")[0],
        then(asks("")[1], *acts))


TWICE = "(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z)) (let $y (three))) (got ($x $y)))"
ONE_LEFT = "(got (1 1)) (got (1 2)) (got (1 3))"
SEVEN, STANDS = ("(grant 7)", "here"), with_each("(here)")
CASES |= {
    # Rows that are alike are one as good as another: an answer needs one of them.
    "one of the rows alike goes": (ALIKE + FILLS, then(TWICE, "(one-less (r 1))"), ONE_LEFT),
    "many others come, and one of the rows alike goes": (
        ALIKE + FILLS, then(TWICE, "(fills &s 30)", "(one-less (r 1))"), ONE_LEFT),
    "one of the rows alike goes, and many others come": (
        ALIKE + FILLS, then(TWICE, "(one-less (r 1))", "(fills &s 30)"), ONE_LEFT),
    "two of the rows alike go, and then one of others": (
        ALIKE + "".join(f"\n!(add-atom &s (z {n}))" for n in (1, 2, 3)) + FILLS
        + "\n(= (goes) (if (> (length (collapse (match &s (r 1) here))) 1) (one-less (r 1)) (one-less (z $any))))",
        then(TWICE, "(goes)"), " ".join([ONE_LEFT] * 3)),
    "a row for any among others, and another comes": (
        "!(add-atom &s (r 1))\n!(add-atom &s (r $any))\n!(add-atom &s (r 2))" + FILLS,
        then("(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z))) (got $x))",
             "(add-atom &s (r 3))"), "(got $V0) (got 1) (got 2)"),
    "many come": (*saw(*SEVEN, MANY), STANDS),
    "it goes, and many come": (*saw(*SEVEN, "(remove-atom &log (grant 7))", MANY), "(got ((here) 1))"),
    "many come, and it goes": (*saw(*SEVEN, MANY, "(remove-atom &log (grant 7))"), "(got ((here) 1))"),
    "it goes and comes back, and many come": (
        *saw(*SEVEN, "(remove-atom &log (grant 7))", "(add-atom &log (grant 7))", MANY), "(got ((here) 1))"),
    "it comes once more, and many come": (*saw(*SEVEN, "(add-atom &log (grant 7))", MANY), "(got ((here) 1))"),
    "one for anybody comes, and many come": (*saw(*SEVEN, "(add-atom &log (grant $any))", MANY), "(got ((here) 1))"),
    "one of 7.0 comes, and many come": (*saw(*SEVEN, "(add-atom &log (grant 7.0))", MANY), STANDS),
    "another goes, and many come": (
        *saw(*SEVEN, "(remove-atom &log (grant 8))", MANY, more="!(add-atom &log (grant 8))\n"), STANDS),
    "all of them, and many come": (*saw("(grant $g)", "$g", MANY), with_each("(7)")),
    "all of them, one comes, and many come": (
        *saw("(grant $g)", "$g", "(add-atom &log (grant 5))", MANY), "(got ((7) 1))"),
    "what the question before has brought, before more, goes": (
        FILLS + "\n(= (brings) (let $_ (length (collapse (match &log (a) here)))"
        " (let $_ (add-atom &log (grant 7)) (fills &log 5))))\n"
        + asks("(let $n (collapse (match &log (grant 7) here)) (let $y (three) ($n $y)))")[0],
        then("(transform &s (, (let $_ (brings)) (let $y (q))) (got $y))", "(remove-atom &log (grant 7))"),
        "(got ((here) 1))"),
    "eighty rows, two of each, of which each firing takes its own": (
        FILLS + "\n!(rows 40)\n!(rows 40)",
        "(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z)) (take (r $x))) (got $x))",
        " ".join(f"(got {n})" for n in range(1, 41) for _ in range(2))),
}
PAD_LOG = "".join(f"!(add-atom &log (pad {n}))\n" for n in range(60))


def join_cases(label, space, rows, query, found, controls, *, pad="", write="&aside", inline=False):
    """Observed join cases: write to WRITE, query SPACE, then apply each control mutation."""
    setup = ("!(bind! &aside (new-space))\n" if write == "&aside" else "") + pad + \
        "".join(f"!(add-atom {space} ({row}))\n" for row in rows)
    body = f"(let $_ (add-atom {write} (m)) (let $n {query} (let $z (three) ($n $z))))"
    if inline:
        definitions, transform = setup.rstrip("\n"), f"(transform &s (let $y {body}) (got $y))"
    else:
        defn, transform = asks(body)
        definitions = setup + defn
    return {
        f"a join {label}, and who asks {what}": (
            definitions, then(transform, f"({act})"),
            with_each(found) if stands else f"(got ({found} 1))")
        for what, act, stands in controls
    }


# Written-order dependencies of observed joins across spaces, shapes, and aggregations,
# writing to a separate space so read checking covers every read on the queried space.
CASES |= {
    **join_cases("in &self, reached", "&self", ("who 7", "who 5", "grant 7"),
                 "(collapse (match &self (, (who $x) (grant $x)) $x))", "(7)", (
                     ("adds an unreached grant", "add-atom &self (grant 99)", True),
                     ("adds a reached grant", "add-atom &self (grant 5)", False),
                     ("removes a who", "remove-atom &self (who 5)", False))),
    # More bound lookups than the watch's normal threshold for grouping
    # questions by head. The read checker still sees individual grants.
    **join_cases("with many reached names", "&log",
                 ("grant 7", *(f"who {i}" for i in range(80))),
                 "(collapse (match &log (, (who $x) (grant $x)) $x))", "(7)", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 71)", False))),
    **join_cases("in &self, empty second leg", "&self", ("who 7", "who 5"),
                 "(collapse (match &self (, (who $x) (grant $x)) $x))", "()", (
                     ("adds an unreached grant", "add-atom &self (grant 99)", True),
                     ("adds a who", "add-atom &self (who 6)", False))),
    **join_cases("in &self, unreached second leg", "&self", ("grant 7",),
                 "(collapse (match &self (, (who $x) (grant $x)) $x))", "()", (
                     ("adds an unreached grant", "add-atom &self (grant 99)", True),
                     ("adds a who", "add-atom &self (who 7)", False))),
    **join_cases("in padded &log, length", "&log", ("who 7", "who 5", "grant 7"),
                 "(length (collapse (match &log (, (who $x) (grant $x)) $x)))", "1", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False)), pad=PAD_LOG),
    **join_cases("in padded &log, size-atom", "&log", ("who 7", "who 5", "grant 7"),
                 "(size-atom (collapse (match &log (, (who $x) (grant $x)) $x)))", "1", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a who", "add-atom &log (who 6)", False)), pad=PAD_LOG),
    **join_cases("with nested comma", "&log", ("who 7", "who 5", "grant 7"),
                 "(collapse (match &log (, (, (who $x) (grant $x))) $x))", "(7)", (
                     ("adds noise", "add-atom &log (noise 1)", True),
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False))),
    **join_cases("with dynamic nested comma", "&log", ("who 7", "who 5", "grant 7"),
                 "(let $p (quote (, (, (who $x) (grant $x)))) (collapse (match &log $p $x)))", "(7)", (
                     ("adds noise", "add-atom &log (noise 1)", True),
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False))),
    **join_cases("with empty comma", "&log", (),
                 "(collapse (match &log (,) hit))", "(hit)", (
                     ("adds noise", "add-atom &log (noise 1)", True),)),
    **join_cases("in &log, empty check", "&log", ("who 5", "grant 7"),
                 "(== (collapse (match &log (, (who $x) (grant $x)) ok)) ())", "true", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds noise", "add-atom &log (noise 1)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False))),
    **join_cases("in &log, nonzero size-atom", "&log", ("who 5", "grant 7"),
                 "(!= (size-atom (collapse (match &log (, (who $x) (grant $x)) 1))) 0)", "false", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False))),
    **join_cases("in union, empty check", "&log", ("grant 7",),
                 "(== (collapse (match &log (| (, (who $x) (grant $x)) (other $x)) ok)) ())", "true", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a matching other", "add-atom &log (other 1)", False),
                     ("adds a who", "add-atom &log (who 7)", False))),
    **join_cases("with 3-leg unreached third leg, length", "&log", ("a 1", "c 2"),
                 "(length (collapse (match &log (, (a $x) (b $x $y) (c $y)) $y)))", "0", (
                     ("adds an unreached c", "add-atom &log (c 99)", True),
                     ("adds a reached b", "add-atom &log (b 1 2)", False))),
    **join_cases("with 3-leg unreached third leg, size-atom", "&log", ("a 1", "c 2"),
                 "(size-atom (collapse (match &log (, (a $x) (b $x $y) (c $y)) $y)))", "0", (
                     ("adds an unreached c", "add-atom &log (c 99)", True),
                     ("adds a reached b", "add-atom &log (b 1 2)", False))),
    **join_cases("with 3-leg reached, length", "&log", ("a 1", "a 2", "b 1 10", "c 10"),
                 "(length (collapse (match &log (, (a $x) (b $x $y) (c $y)) $y)))", "1", (
                     ("adds an unreached c", "add-atom &log (c 99)", True),
                     ("adds a reached b", "add-atom &log (b 2 10)", False))),
    **join_cases("in &self, foldall unreached second leg", "&self", ("grant 7",),
                 "(foldall + (match &self (, (who $x) (grant $x)) $x) 0)", "0", (
                     ("adds an unreached grant", "add-atom &self (grant 99)", True),
                     ("adds a who", "add-atom &self (who 7)", False))),
    **join_cases("in &log, foldall reached", "&log", ("who 7", "who 5", "grant 7"),
                 "(foldall + (match &log (, (who $x) (grant $x)) $x) 0)", "7", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a reached grant", "add-atom &log (grant 5)", False))),
    **join_cases("in padded &log, foldall count", "&log", ("who 7", "who 5", "grant 7"),
                 "(foldall + (match &log (, (who $x) (grant $x)) 1) 0)", "1", (
                     ("adds an unreached grant", "add-atom &log (grant 99)", True),
                     ("adds a who", "add-atom &log (who 6)", False)), pad=PAD_LOG),
    **join_cases("in &self, inline reached", "&self", ("who 7", "who 5", "grant 7"),
                 "(collapse (match &self (, (who $u) (grant $u)) $u))", "(7)", (
                     ("adds an unreached grant", "add-atom &self (grant 99)", True),
                     ("removes a who", "remove-atom &self (who 5)", False)), inline=True),
}
# Its cost: so many answers, more than which an engine cannot judge in time that looks for each
# of them at all that has changed since the question.
LONG = {
    "each has asked for a pattern of its own, and written": (1400, """(= (asks $x) (let $_ (counts $x) (let $_ (add-atom &log (b $x)) $x)))
(= (counts $x) (length (collapse (match &log (a $x) here))))
(= (q) (let $x (match &s (r $x) $x) (asks $x)))""", "(transform &s (let $x (q)) (got $x) &log)"),
    "each has asked for a pattern of its own": (1400, """(= (counts $x) (length (collapse (match &log (a $x) here))))
(= (q) (let $x (match &s (r $x) $x) (let $_ (counts $x) $x)))""", "(transform &s (let $x (q)) (got $x) &log)"),
    "each takes a row of its own": (
        20000, "", "(transform &s (, (let $_ (add-atom &log (used))) (let $x (match &s (r $z) $z)) (take (r $x))) (got $x) &log)"),
}
SECONDS = 15
STATE = "(bind! &st (new-state 0))"
# The same, where the branch itself has made a state first: a state belongs to its thread.
STATES = {
    "a state it set": (*asks("(let $_ (change-state! &st 5) (let $v (get-state &st) (let $y (three) ($v $y))))"),
                       with_each("5")),
    "a state, and then it set it": (*asks(
        "(let $v (get-state &st) (let $_ (change-state! &st (+ $v 1)) (let $y (three) ($v $y))))"), with_each("0")),
    "a state, and it wrote to a space": (*asks(
        "(let $v (get-state &st) (let $_ (add-atom &log (a)) (let $y (three) ($v $y))))"), with_each("0")),
    "a state, and it changed nothing": (*asks("(let $v (get-state &st) (let $y (three) ($v $y)))"), with_each("0")),
    "a state, it changed nothing, and who asks sets it": (
        asks("(let $v (get-state &st) (let $y (three) ($v $y)))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (change-state! &st 5) $x))", "(got (0 1))"),
    "a state, it changed nothing, and who asks sets another": (
        asks("(let $v (get-state &st) (let $y (three) ($v $y)))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (change-state! &other 5) $x))", with_each("0")),
    "a state that who asks sets": (
        asks("(let $_ (add-atom &log (a)) (let $v (get-state &st) (let $y (three) ($v $y))))")[0],
        "(let $x (transform &s (let $y (q)) (got $y)) (let $_ (change-state! &st 5) $x))", "(got (0 1))"),
    "a state that another question set": (
        "(= (q $x) (get-state &st))",
        "(transform &s (, (item $x) (let $v (q $x)) (let True (does (change-state! &st 5)))) (got $v))", "(got 0)"),
    "a state that the last visit sets": (
        "", "(transform &s (, (let $x (three)) (let $v (if (== $x 2) (get-state &st) none))"
        " (let True (if (== $x 3) (does (change-state! &st 5)) True))) (got $x))", "(got 1) (got 3)"),
    "a state it set and that another question set again": (
        "(= (q $x) (let $_ (change-state! &st 4) (get-state &st)))",
        "(transform &s (, (item $x) (let $v (q $x)) (let True (does (change-state! &st 5)))) (got $v))", "(got 4)"),
}
# While the others wait, another branch acts: what they rest on is changed, or something else is.
WAITS = ('(let $x {transform} (let $_ (if (fs:exists READ) seen (progn (fs:append-text READ "x")'
         ' (until CHANGED 4000))) $x))')
ACTS = '(let* (($sign (until READ 4000)) ($_ {change}) ($_ (fs:append-text CHANGED "x"))) $sign)'
WROTE = asks("(let $_ (add-atom &log (a)) (let $n (collapse (match &log (a) here)) (let $y (three) ($n $y))))")
SAW = ("!(add-atom &log (b))\n" + asks(
    "(let $_ (add-atom &log (a)) (let $n (collapse (match &log (b) here)) (let $y (three) ($n $y))))")[0], WROTE[1])
# It asks for all grants, and then it adds one, or takes the one that there is.
GRANTS, TOOK = [("!(add-atom &log (grant 7))\n" + asks(
    f"(let $n (collapse (match &log (grant $x) $x)) (let $_ ({act}) (let $y (three) ($n $y))))")[0], asks("")[1])
    for act in ("add-atom &log (grant 5)", "remove-atom &log (grant 7)")]
AGAIN = """(= (q)
   (let* (($all (collapse (match &log (a) here)))
          ($_ (if (== $all ()) (fs:append-text NOTES "x") none))
          ($_ (add-atom &log (mark)))
          ($own (collapse (match &log (mark) here)))
          ($_ (fs:append-text READ "x"))
          ($sign (until CHANGED 4000)))
     (three)))"""
OTHERS = {
    "a join, and another branch adds a grant for whom it had written": (JOIN, asks("")[1], FIRST, "(add-atom &log (grant 9))"),
    "a join, and another branch adds a grant that nobody has asked for": (
        JOIN, asks("")[1], with_each("(7)"), "(add-atom &log (grant 99))"),
    "a join that also asks for all grants, and another branch adds a grant": (
        ALL_GRANTS, asks("")[1], FIRST, "(add-atom &log (grant 99))"),
    "another branch changes that": (*SAW, "(got ((here) 1))", "(add-atom &log (b))"),
    "another branch removes that": (*SAW, "(got ((here) 1))", "(remove-atom &log (b))"),
    # Once the step is done, what it has written is there for others like everything else.
    "another branch adds to what it wrote itself": (*WROTE, "(got ((here) 1))", "(add-atom &log (a))"),
    "another branch removes what it wrote itself": (*WROTE, "(got ((here) 1))", "(remove-atom &log (a))"),
    "another branch adds something else": (*WROTE, with_each("(here)"), "(add-atom &log (b))"),
    "another branch removes a grant beside its own": (*GRANTS, "(got ((7) 1))", "(remove-atom &log (grant 7))"),
    "another branch adds a grant beside its own": (*GRANTS, "(got ((7) 1))", "(add-atom &log (grant 6))"),
    "another branch removes the grant that it added": (*GRANTS, "(got ((7) 1))", "(remove-atom &log (grant 5))"),
    "another branch adds a grant, and it has taken one": (*TOOK, "(got ((7) 1))", "(add-atom &log (grant 6))"),
    "another branch removes something else": (
        "!(add-atom &log (b))\n" + WROTE[0], WROTE[1], with_each("(here)"), "(remove-atom &log (b))"),
    "another branch takes the row": (
        "", "(transform &s (, (let $y (put &s (mark))) (item $x)) (got $y))", "(got 1)", "(remove-atom &s (item 1))"),
    "another branch adds one that was not there": (
        "", "(transform &s (, (let $y (put &s (mark))) (absent (gone))) (got $y))", "(got 1)", "(add-atom &s (gone))"),
    "another branch takes one of the rows": (
        ROWS, "(transform &s (, (let $_ (add-atom &s (used))) (let $x (match &s (r $z) $z))) (got $x))",
        "(got 1) (got 3)", "(remove-atom &s (r 2))"),
    # The question is asked again, and does not do outside what it has done there: the step breaks.
    "the step breaks": (AGAIN, "(catch (collapse (transform &s (, (item $x) (let $y (q))) (got $y))))",
                        "broken", "(add-atom &log (a))"),
}
# Three others write into the space all the while, and nothing that anybody asks for: that
# changes nothing of what the answers rest on.  The question is asked again and again, and
# what counts is how often fewer than its three answers fired.  An engine that is built to
# check its guards stays for a moment where it judges a read.
BUSY = """(= (looks $x $i)
   (if (== $i 0) none (let $_ (collapse (match &log (a $x $i) here)) (looks $x (- $i 1)))))
(= (q) (let $x (three) (let* (($_ (looks $x 40)) ($_ {write})) $x)))
(= (clears $space $atom) (collapse (match $space $atom (remove-atom $space $atom))))
(= (short $rounds $so-far)
   (if (== $rounds 0)
       (let $_ (add-atom &done (done)) $so-far)
       (let* (($fired (length (collapse (transform &s (let $x (q)) (got $x) &log))))
              ($_ (clears &log (got $x))) ($_ (clears &log (b $x))) ($_ (clears &aside (b $x))))
         (short (- $rounds 1) (if (== $fired 3) $so-far (+ $so-far 1))))))
(= (writes $n)
   (if (== $n 0)
       (if (== (collapse (match &done (done) done)) ()) (writes 300) written)
       (let* (($_ (add-atom &log (noise $n))) ($_ (remove-atom &log (noise $n)))) (writes (- $n 1)))))
!(bind! &aside (new-space))
!(bind! &done (new-space))"""
MEANWHILE = {
    "others write all the while, and so does it": (
        BUSY.replace("{write}", "(add-atom &log (b $x))"), "(short 60 0)", "0", "(writes 300)"),
    "others write all the while, and it writes elsewhere": (
        BUSY.replace("{write}", "(add-atom &aside (b $x))"), "(short 60 0)", "0", "(writes 300)"),
}


def atoms(text):
    """The atoms that TEXT lists, sorted."""
    listed, depth = [""], 0
    for sign in text:
        depth += (sign == "(") - (sign == ")")
        if sign == " " and not depth:
            listed.append("")
        else:
            listed[-1] += sign
    return sorted(filter(None, listed))


def run(options, workers, forced, inside, name):
    """NAME on WORKERS threads, on none by itself; INSIDE a transaction: what it left, and what was wrong."""
    other, others, first = "nothing", "(other)", "nothing"
    if name in MEANWHILE:
        definitions, transform, wanted, other = MEANWHILE[name]
        others = " ".join([others] * 3)
    elif name in OTHERS:
        definitions, transform, wanted, change = OTHERS[name]
        transform = transform if definitions == AGAIN else WAITS.format(transform=transform)
        other = ACTS.format(change=change)
    else:
        definitions, transform, wanted = CASES.get(name) or STATES[name]
        first = STATE if name in STATES else first
    around = ANSWERS.format(transform=transform)
    text = FRAME.format(definitions=definitions, first=first,
                        around=f"(transaction {around})" if inside else around) + \
        (BESIDE.format(other=other, others=others) if workers else ALONE) + LEFT
    environment = {k: v for k, v in os.environ.items() if k != "CETTA_TRANSACTION_STEPS"}
    if forced:
        environment["CETTA_TRANSACTION_STEPS"] = "1"
    if name.startswith("a join"):
        environment["CETTA_CHECK_READS"] = "1"
    if name in MEANWHILE:
        environment["CETTA_GUARD_STRETCH"] = "20"
    with tempfile.TemporaryDirectory(prefix="cetta-waiting-", dir=os.environ.get("TMPDIR")) as folder:
        for file in ("read", "changed", "notes"):
            text = text.replace(file.upper(), f'"{folder}/{file}"')
        program = Path(folder) / "program.metta"
        program.write_text(text)
        try:
            done = subprocess.run(
                [*shlex.split(options.under), options.binary, "--lang", "petta", "--profile", "extended",
                 "--num-threads", str(workers or 1), str(program)], env=environment, stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=options.timeout)
            status, said = done.returncode, done.stdout
        except subprocess.TimeoutExpired as late:
            status, said = "timeout", (late.stdout or b"").decode()
    said = re.sub(r"\(Error .*OutsideEffectRemains .*(?=\)$)", "broken", said, flags=re.M)
    found = sorted(re.findall(r"^\(answer (.*)\)$", said, re.M))
    left = sorted(re.findall(r"^\(left (.*)\)$", said, re.M))
    where = f"in a branch on {workers} threads" if workers else "as a step" if forced else "by itself"
    where += " in a transaction" if inside else ""
    missing = re.search(r"^unreported reading: .*", said, re.M)
    if missing:
        extra = "" if status == 0 and found == atoms(wanted) else \
            f" (wanted {wanted or 'nothing'}, found {' '.join(found) or 'nothing'})"
        return name, None, f"FAIL: {name}, {where}: {missing[0]}{extra}"
    if status == 0 and found == atoms(wanted):
        return name, left, None
    return name, None, f"FAIL: {name}, {where}: status {status}, wanted {wanted or 'nothing'}," \
        f" found {' '.join(found) or 'nothing'}" + ("" if status == 0 else "\n" + said[-1500:])


def count(options, forced, inside, name):
    """The answers of NAME, counted within so many seconds of the processor's time."""
    wanted, definitions, transform = LONG[name]
    work = f"(length (collapse {transform}))"
    text = "\n".join(FRAME.splitlines()[:5]) + f"{FILLS}\n{definitions}\n!(let $_ (rows {wanted}) done)\n" \
        f"!(println! (answers {f'(transaction {work})' if inside else work}))\n"
    environment = {k: v for k, v in os.environ.items() if k != "CETTA_TRANSACTION_STEPS"}
    if forced:
        environment["CETTA_TRANSACTION_STEPS"] = "1"
    with tempfile.TemporaryDirectory(prefix="cetta-waiting-", dir=os.environ.get("TMPDIR")) as folder:
        program = Path(folder) / "program.metta"
        program.write_text(text)
        done = subprocess.run(
            [options.binary, "--lang", "petta", "--profile", "extended", "--num-threads", "1", str(program)],
            env=environment, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS)))
    if f"(answers {wanted})" in done.stdout.splitlines():
        return None
    where = ("as a step" if forced else "by itself") + (" in a transaction" if inside else "")
    return f"FAIL: {wanted} answers, {name}, {where}: status {done.returncode}, within {SECONDS} seconds" \
        f" {done.stdout[-300:].strip() or 'nothing'}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--threads", default="1,2,4,8")
    parser.add_argument("--only", default="", help="cases whose name holds this")
    parser.add_argument("--under", default="", help="a command that runs the engine, such as a checker of its memory")
    parser.add_argument("--timeout", type=int, default=60)
    options = parser.parse_args()
    options.binary = str(options.binary.resolve())
    threads = [int(n) for n in options.threads.split(",") if n]
    cases = [(workers, forced, inside, name) for name in (*CASES, *STATES) if options.only in name
             for workers, forced in [(0, False), (0, True), *((n, False) for n in threads)]
             for inside in (False, True) if not inside or workers < 4]
    cases += [(workers, False, False, name) for name in OTHERS if options.only in name for workers in threads if workers > 1]
    cases += [(workers, False, False, name) for name in MEANWHILE if options.only in name for workers in threads if workers > 2]
    long = [(forced, inside, name) for name in LONG if options.only in name and not options.under
            for forced in (False, True) for inside in (False, True)]
    with ThreadPoolExecutor(options.jobs) as pool:
        done = list(pool.map(lambda case: run(options, *case), cases))
        failures = [text for _, _, text in done if text]
        failures += filter(None, pool.map(lambda case: count(options, *case), long))
    for name in (*CASES, *STATES, *OTHERS, *MEANWHILE):
        left = {tuple(atoms) for of, atoms, text in done if of == name and not text}
        if len(left) > 1:
            failures.append(f"FAIL: {name}: the spaces hold {' or '.join(map(str, left))} in the end")
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 4))]) + f"\n{len(failures)} of {len(cases) + len(long)} runs"
    print(f"PASS: answers that wait stand as long as what they rest on does, in {len(cases) + len(long)} runs")


if __name__ == "__main__":
    main()
