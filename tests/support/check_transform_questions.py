#!/usr/bin/env python3
"""What the answers of a transform's questions rest on.

Between a question of a transform and the firing other code can run: a later question of
the same visit, or what follows the firing of an answer before.  A firing is one step, as if
its premises were asked one after another at the moment when it fires, whether they are
questions or patterns, and it takes what it takes when it fires.  So what it has
changed itself, by this question or by a later one, has happened in its own order and is no
condition, and what another firing or anybody else has changed there is one.  Where that is
so, a question that only looked is asked again, and its answer fires if the question still
gives it.  A space that the question evaluates in belongs to the program.  A question that
did something, or asked for a change that there was nothing to make, is not asked twice: it
has happened, and a change of the program leaves its answers alone.  One that is asked again
and would now do something does nothing: it has not the same answers.

Every program answers the same by itself, as a step of a transaction, and in a branch."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile
from typing import NamedTuple


class RemovalAnswers(NamedTuple):
    """HE tests identity. Extended also removes a unique alpha variant."""
    he: str
    extended: str


LIBRARIES = """!(import! &self (library io))
!(import! &self (library tensor))
!(import! &self (library work))
"""
FRAME = """!(import! &self (library lib_transform))
{libraries}!(bind! &s (new-space))
!(bind! &log (new-space))
!(bind! &code (new-space))
{pile}{setup}
(= (work) {work})
"""
# A state in PeTTa belongs to the thread that makes it, and HE reads its name with the program.
CLOCKS = {"petta": ("", "(let $_ (bind! &clock (new-state 5)) (let $_ (bind! &other (new-state 0)) {work}))"),
          "he": ("!(bind! &clock (new-state 5))\n!(bind! &other (new-state 0))\n", "{work}")}
# By itself on one worker and on several, as one step of a transaction and in one that is no step,
# and beside another branch.
# HE also by its reference evaluation, and without the libraries, by its open equation machine.
WAYS = {
    "by itself": ("!(answers (work))\n", 1, None),
    "with several workers": ("!(answers (work))\n", 4, None),
    "as a step": ("!(answers (transaction (work)))\n", 1, "CETTA_TRANSACTION_STEPS=1"),
    "in a transaction": ("!(answers (transaction (work)))\n", 1, None),
    "by the reference evaluation": ("!(answers (work))\n", 1, "CETTA_HE_CANONICAL_EXECUTION=0"),
    "without the libraries": ("!(answers (work))\n", 1, None),
    "in a branch": ("!(answers (collapse (hyperpose ((work)))))\n", 1, None),
    "beside others": ("(= (other $n) (if (== $n 0) () (other (- $n 1))))\n"
                      "!(answers (collapse (hyperpose ((work) (other 300) (other 300)))))\n", 4, None),
    "in the default profile": ("!(answers (work))\n", 1, None),
    "in the default profile, with several workers": ("!(answers (work))\n", 4, None),
}

# What follows an answer changes the program: QUESTION, what each firing does, the answers.
ALLOWED = """(= (allowed $x) (if (== (barred $x) yes) False (listed $x)))
(= (listed 7) True)
(= (listed 8) True)
(= (listed 9) True)
(= (count) 0)
(= (by-name $f $x) ($f $x))
!(add-atom &code (test 7 (listed 7)))
!(add-atom &code (test 8 (listed 8)))
(= (tested $x) (match &code (test $x $code) (eval $code)))
(= (follow $x) (let $_ CHANGE $x))
"""
CHAIN = "\n".join(f"(= (step{i} $x) (step{i + 1} $x))" for i in range(60)) + "\n(= (step60 $x) (listed $x))\n"
UNRELATED = "(add-atom &self (= (seen $x) yes))"
WITHDRAWN = "(remove-atom &self (= (listed 9) True))"
FOLLOWED = [
    ("(allowed $x)", UNRELATED, "7 8 9"),
    ("(allowed $x)", "(let $n (count) (let $m (+ $n 1) (let $_ (remove-atom &self (= (count) $n)) "
                     "(add-atom &self (= (count) $m)))))", "7 8 9"),
    ("(allowed $x)", WITHDRAWN, "7 8"),
    ("(allowed $x)", "(add-atom &self (= (barred 8) yes))", "7"),
    ("(allowed $x)", "(add-atom &self (: listed (-> Number Bool)))", "7 8 9"),
    ("(step0 $x)", UNRELATED, "7 8 9"),
    ("(step0 $x)", WITHDRAWN, "7 8"),
    # Only the run says which function these call.
    ("(by-name listed $x)", UNRELATED, "7 8 9"),
    ("(by-name listed $x)", WITHDRAWN, "7 8"),
    ("(tested $x)", UNRELATED, "7 8"),
    ("(tested $x)", "(remove-atom &self (= (listed 8) True))", "7"),
]

# What each question of a visit defines or withdraws.
OWNERS = """(= (known 0) 0)
(= (square $x) (let $old (collapse (match &self (= (known $x) $v) $v)) (if (== $old ()) (let $v (* $x $x)
   (let $_ (add-atom &self (= (known $x) $v)) $v)) (car-atom $old))))
(= (told none) yes)
(= (tell) (let $p (superpose (a b c)) (let $old (collapse (told $p))
   (let $_ (add-atom &self (= (told $p) yes)) $p))))
(= (sure $x) True)
(= (note $x) (let $_ (add-atom &self (= (seen $x) yes)) True))
(= (undo $x) (let $_ (add-atom &self (= (sure 9) False)) True))
(= (unsure $x) (let $_ (add-atom &self (= (sure $x) False)) True))
(= (pick) 1)
(= (pick) 2)
(= (drop-two $x) (let $_ (remove-atom &self (= (pick) 2)) True))
(= (sure-or-not $x) (if (== $x 4) (unsure 3) (sure $x)))
(= (limit) 3)
(= (limited) (limit))
(= (lift) (let $_ (remove-atom &self (= (limit) 3)) (let $_ (add-atom &self (= (limit) 4)) True)))
(= (number) 1)
(= (next) (let $n (number) (let $_ (remove-atom &self (= (number) $n)) (let $m (+ $n 1)
   (let $_ (add-atom &self (= (number) $m)) $n)))))
!(add-atom &s (row 3))
!(add-atom &s (row 4))
"""
OWNED = {
    # A function that remembers its results, and a counter, kept as equations.
    "each remembers what it finds": ("(, (row $x) (let $v (square $x))) ($x $v)", "(3 9) (4 16)"),
    "two remember in one visit": ("(, (row 3) (let $v (square 3)) (let $w (square 5))) ($v $w)", "(9 25)"),
    "the second finds what the first remembered": (
        "(, (row 3) (let $v (square 3)) (let $w (square 3))) ($v $w)", "(9 9)"),
    "all rows remember": ("(, (row 3) (all (, (row $x) (let $v (square $x))))) ($x $v)", "(3 9) (4 16)"),
    "each answer leaves an equation": ("(let $x (tell)) $x", "a b c"),
    "a number for each": ("(, (row $x) (let $i (next))) ($x $i)", "(3 1) (4 2)"),
    "two numbers for one": ("(, (row 3) (let $i (next)) (let $j (next))) ($i $j)", "(1 2)"),
    # A later question changes what an earlier one has used: that was so when it was asked.
    "a later one notes something": ("(, (row $x) (let True (sure $x)) (let True (note $x))) $x", "3 4"),
    "a later one decides another case": ("(, (row $x) (let True (sure $x)) (let True (undo $x))) $x", "3 4"),
    "a later one decides this case": ("(, (row $x) (let True (sure $x)) (let True (unsure $x))) $x", "3 4"),
    "a later one decides the case of all": (
        "(, (row 3) (all (, (row $x) (let True (sure $x)) (let True (undo $x))))) $x", "3 4"),
    "a later one decides the case of one of all": (
        "(, (row 3) (all (, (row $x) (let True (sure $x)) (let True (if (== $x 4) (unsure 3) True))))) $x", "3 4"),
    "all ask one question, which decides another case": (
        "(, (row 3) (all (, (row $x) (let True (sure-or-not $x))))) $x", "3 4"),
    # Each answer is a firing of its own: the first withdraws the second.
    "a later one withdraws an answer": ("(, (let $x (pick)) (let True (drop-two $x))) $x", "1"),
    "a later one lifts the limit": ("(, (row 3) (let $n (limited)) (let $_ (lift))) $n", "3"),
    "the third lifts the limit of the first": (
        "(, (row 3) (let $n (limited)) (let $m (+ $n 1)) (let $_ (lift))) $n", "3"),
    "one lifts the limit and then uses it": ("(, (row 3) (let $_ (lift)) (let $n (limited))) $n", "4"),
    "it lifts the limit that it has used": (
        "(, (row 3) (let $n (let $m (limit) (let $_ (lift) $m)))) $n", "3"),
    "once, and the next row lifts": (
        "(, (row 3) (once (, (row $x) (let $n (limited))))) $n", "3"),
}

# What a question has read, and what it or a later one of the visit changes there.
STORES = """(= (counted) (let $n (match &log (count $n) $n) (let $_ (remove-atom &log (count $n)) (let $m (+ $n 1)
   (let $_ (add-atom &log (count $m)) $n)))))
!(add-atom &log (count 1))
(= (remembered $x) (let $old (collapse (match &log (memo $x $v) $v)) (if (== $old ()) (let $v (* $x $x)
   (let $_ (add-atom &log (memo $x $v)) $v)) (car-atom $old))))
(= (entries) (let $all (collapse (get-atoms &log)) (size-atom $all)))
(= (enter) (let $n (entries) (let $_ (add-atom &log (entry $n)) $n)))
(= (tick) (let $t (get-state &clock) (let $_ (change-state! &clock (+ $t 1)) $t)))
(= (ticked) (let $t (get-state &clock) (let $_ (change-state! &clock (+ $t 1)) (get-state &clock))))
(= (counted-again) (let $_ (counted) (match &log (count $n) $n)))
(= (gone $x) (let $_ (remove-atom &log $x) True))
(= (granted $x) (collapse (match &log (grant $x) yes)))
(= (logged $x) (let $g (granted $x) (let $_ (add-atom &log (asked $x)) $g)))
(= (logs $x) (let $_ (add-atom &log (asked $x)) (granted $x)))
(= (surveyed $x) (let $n (entries) (let $g (granted $x) (let $_ (add-atom &log (asked $x)) $g))))
(= (fill $n) (if (== $n 0) done (let $_ (add-atom &log (fact $n)) (fill (- $n 1)))))
(= (learn $n) (let $seen (collapse (match &log (known $v) $v)) (let $_ (fill $n) (size-atom $seen))))
(= (both) (collapse (hyperpose ((granted 7) (granted 8)))))
(= (free-before $x) (let $free (collapse (match &log (grant $y) $y)) (let $_ (remove-atom &log (grant $x)) (size-atom $free))))
(= (drawn) (let $free (collapse (match &log (grant $y) $y)) (let $x (car-atom $free) (let $_ (remove-atom &log (grant $x)) $x))))
!(add-atom &log (grant 7))
!(add-atom &log (grant 8))
!(add-atom &s (row 3))
!(add-atom &s (row 4))
"""
READ = {
    "a counter among the atoms, twice": ("(, (row 3) (let $i (counted)) (let $j (counted))) ($i $j)", "(1 2)"),
    "a counter that is read back, twice": (
        "(, (row 3) (let $i (counted-again)) (let $j (counted-again))) ($i $j)", "(2 3)"),
    "a state that ticks, twice": ("(, (row 3) (let $i (tick)) (let $j (tick))) ($i $j)", "(5 6)"),
    "a state that is read back, twice": ("(, (row 3) (let $i (ticked)) (let $j (ticked))) ($i $j)", "(6 7)"),
    "a state that is set and read, twice": (
        "(, (row 3) (let $i (let $_ (change-state! &clock 1) (get-state &clock)))"
        " (let $j (let $_ (change-state! &clock 2) (get-state &clock)))) ($i $j)", "(1 2)"),
    "two remember among the atoms": (
        "(, (row 3) (let $v (remembered 3)) (let $w (remembered 4)) (let $u (remembered 3))) ($v $w $u)", "(9 16 9)"),
    "the whole space is read, and an entry made, twice": (
        "(, (row 3) (let $i (enter)) (let $j (enter))) ($i $j)", "(3 4)"),
    "a look, and then an act that it can see": (
        "(, (row 3) (let $n (entries)) (let $_ (add-atom &log (entry 1)))) $n", "3"),
    "a look at a state, and then a tick": ("(, (row 3) (let $t (get-state &clock)) (let $_ (tick))) $t", "5"),
    "a look at a state, and then another state changes": (
        "(, (row 3) (let $t (get-state &clock)) (let $_ (change-state! &other 1))) $t", "5"),
    "a look at a grant, which goes": ("(, (row 3) (let $g (granted 7)) (let True (gone (grant 7)))) $g", "(yes)"),
    "a look at a grant, and another goes": ("(, (row 3) (let $g (granted 7)) (let True (gone (grant 8)))) $g", "(yes)"),
    # It keeps a log where the grants are.
    "a grant, then an entry in the log, and it goes": (
        "(, (row 3) (let $g (logged 7)) (let True (gone (grant 7)))) $g", "(yes)"),
    "a grant, then an entry in the log, and another goes": (
        "(, (row 3) (let $g (logged 7)) (let True (gone (grant 8)))) $g", "(yes)"),
    "an entry in the log, then a grant, and it goes": (
        "(, (row 3) (let $g (logs 7)) (let True (gone (grant 7)))) $g", "(yes)"),
    "an entry in the log, then a grant, and the entry goes": (
        "(, (row 3) (let $g (logs 7)) (let True (gone (asked 7)))) $g", "(yes)"),
    "all are counted, a grant, an entry in the log, and the grant goes": (
        "(, (row 3) (let $g (surveyed 7)) (let True (gone (grant 7)))) $g", "(yes)"),
    "all are counted, a grant, an entry in the log, and another goes": (
        "(, (row 3) (let $g (surveyed 7)) (let True (gone (grant 8)))) $g", "(yes)"),
    # What was free before a question took one stands, although the next takes another.
    "how many are free, and it takes one, twice": (
        "(, (row 3) (let $i (free-before 8)) (let $j (free-before 7))) ($i $j)", "(2 1)"),
    "it draws one of all that are free, twice": ("(, (row 3) (let $i (drawn)) (let $j (drawn))) ($i $j)", "(7 8)"),
    "it draws one, and a look at what is left": (
        "(, (row 3) (let $i (drawn)) (let $g (granted 8))) ($i $g)", "(7 (yes))"),
    "it draws one, a look at what is left, and another draw": (
        "(, (row 3) (let $i (drawn)) (let $g (granted 8)) (let $j (drawn))) ($i $g $j)", "(7 (yes) 8)"),
    "many entries, twice": ("(, (row 3) (let $i (learn 300)) (let $j (learn 300))) ($i $j)", "(0 0)"),
}
# A question can give the variables of its code a value, too.  What the rule has elsewhere is a part of
# its answers, and what only the question has is not.  Two spaces laid together are others each time.
ITS_NAMES = """(= (its) 1)
(= (another) (let $_ (remove-atom &self (= (its) 1)) (let $_ (add-atom &self (= (its) 2)) True)))
!(add-atom &code (gives $n (let $n (its) ok)))
"""
LAYS, ASKS_IT = "(let $u (space-union &log &s) (collapse (match $u (grant $x) $x)))", "(collapse (match $u (row $y) $y))"
NAMES = {
    "a name that the rule has takes another value": ("(, (row 3) (let ok (let $who (its) ok)) (let True (another))) $who", "1"),
    "a name that a later question has takes another value": (
        "(, (row 3) (let ok (let $who (its) ok)) (let $n (+ $who 0)) (let True (another))) $n", "1"),
    "a name that has come with its code takes another value": (
        "(, (row 3) (read &code (gives $who $code)) (let ok (eval $code)) (let True (another))) $who", "1"),
    "a name of its own takes another value": ("(, (row 3) (let $k (let $who (its) ok)) (let True (another))) $k", "ok"),
    "two spaces have a name of its own": (f"(, (row 3) (let $k {LAYS}) (let $_ (add-atom &log (other)))) $k", "(7 8)"),
    "a later question asks the two spaces": (f"(, (row 3) (let $k {LAYS}) (let $n {ASKS_IT})) ($k $n)", "((7 8) (3 4))"),
    "a later question asks the two spaces, and one changes": (
        f"(, (row 3) (let $k {LAYS}) (let $n {ASKS_IT}) (let $_ (add-atom &log (other)))) ($k $n)", "((7 8) (3 4))"),
}
# The first who writes to such a space makes it.
LATER = """(= (missing $x) (let $all (collapse (get-atoms &later)) (let $g (collapse (match &later (grant $x) yes))
   (let $_ (add-atom &later (asked $x)) (size-atom $g)))))
"""
MADE = {
    "all of a space to come, a grant there, an entry, and the grant comes": (
        "(, (row 3) (let $n (missing 7)) (let $_ (add-atom &later (grant 7)))) $n", "0"),
    "all of a space to come, a grant there, an entry, and another comes": (
        "(, (row 3) (let $n (missing 7)) (let $_ (add-atom &later (grant 8)))) $n", "0"),
}
# A question that evaluates in another space, and what a later one changes there.
RULES = """!(add-atom &code (= (limit) 3))
!(add-atom &code (= (other) 1))
!(add-atom &code (: thing Kind))
(= (limit-there) (evalc (limit) &code))
(= (teach $n) (let $_ (remove-atom &code (= (limit) 3)) (let $_ (add-atom &code (= (limit) $n)) True)))
!(add-atom &s (row 3))
"""
# The question, what is changed, what it finds, and whether another firing's change leaves that.
ELSEWHERE = {
    "its rule there changes": ("(evalc (limit) &code)", "(teach 4)", "3", False),
    "a function's rule there changes": ("(limit-there)", "(teach 4)", "3", False),
    "its rule there changes and answers the same": ("(evalc (limit) &code)", "(teach (+ 1 2))", "3", True),
    "another rule there changes": ("(evalc (limit) &code)", "+&code (= (other) 2)", "3", True),
    "a fact comes there": ("(evalc (limit) &code)", "+&code (seen it)", "3", True),
    "it changes the rule there itself": (
        "(let $m (evalc (limit) &code) (let $taught (teach 4) $m))", "+&s (other)", "3", True),
    **{f"its rule there, and there and here as one, and {change} comes there": (
        "(let $m (evalc (limit) &code) (let $all (collapse (match (space-union &code &s) (row $x) $x)) ($m $all)))",
        f"+&code {change}", "3 3", stands) for change, stands in (("(row 4)", False), ("(other)", True))},
    "a type there comes to another": ("(get-type-space &code thing)", "+&code (: other Kind)", "Kind", True),
    "its type there goes": ("(get-type-space &code thing)", "-&code (: thing Kind)", "Kind", False),
}
# HE's metta names a type besides the space. PeTTa has evalc alone.
TYPED_ELSEWHERE = {
    "it is typed there, and its rule changes": ("(metta (limit) %Undefined% &code)", "(teach 4)", "3", False),
}
TRANSACTIONS = {
    "a transaction counts, twice": (
        "(, (row 3) (let $i (transaction (counted))) (let $j (transaction (counted)))) ($i $j)", "(1 2)"),
    "a transaction makes an entry after a look": (
        "(, (row 3) (let $g (granted 7)) (let $_ (transaction (add-atom &log (asked 7))))) $g", "(yes)"),
    "a transaction withdraws the grant after a look": (
        "(, (row 3) (let $g (granted 7)) (let True (transaction (gone (grant 7))))) $g", "(yes)"),
}
BRANCHES = {
    "its branches look, and a grant goes": (
        "(, (row 3) (let $g (both)) (let True (gone (grant 8)))) $g", "((yes) (yes))"),
    "its branches look, and an entry is made": (
        "(, (row 3) (let $g (both)) (let $_ (add-atom &log (asked 7)))) $g", "((yes) (yes))"),
}

# What a question asks for with the values that it has found.  The question, what it finds, an atom
# that it adds at the end, what then goes or comes so that its answer falls, and what leaves it:
# with that atom, which looks like what it has read, or answers a pattern and not what it asked
# for by it, and without, unless marked by a star.  An atom goes from &log or comes there, or in
# the space that is named.
JOINED = """(= (then $g $atom) (let $_ (add-atom &log $atom) $g))
(= (of-role $x) (collapse (match &log (grant (role $x)) yes)))
(= (within $x) (match &log (, (who $x) (grant $x)) $x))
(= (pairs) (match &log (who $x) (match &log (grant $x) $x)))
(= (all-of $l) (collapse (let $y (superpose $l) (match &log (grant $y) $y))))
(= (listed-ones) (let $l (collapse (match &log (who $x) $x)) (let $y (superpose $l) (match &log (grant $y) $y))))
(= (itself $x) $x)
(= (each-one) (collapse (match &log (, (who $x) (grant $x)) (itself $x))))
(= (how-many $x) (let $l (collapse (match &log (grant $x) yes)) (size-atom $l)))
(= (add-isa $c $x) (if (== (collapse (match &set (isa $c $x) t)) ())
   (let $_ (add-atom &set (isa $c $x)) (fire-isa $c $x)) (empty)))
(= (fire-isa $c $x) (match &log (sub $c $d) (add-isa $d $x)))
(= (improve $k $n) (let $cur (collapse (match &far (dist $k $y) $y)) (if (== $cur ())
   (let $_ (add-atom &far (dist $k $n)) $k)
   (let ($z) $cur (if (< $n $z) (let* (($_ (remove-atom &far (dist $k $z))) ($_ (add-atom &far (dist $k $n)))) $k)
      (empty))))))
(= (relax $u) (match &far (dist $u $d) (match &log (link $u $v) (improve $v (+ $d 1)))))
!(bind! &a (new-space))
!(bind! &b (new-space))
!(bind! &out (new-space))
!(bind! &far (new-space))
!(bind! &set (new-space set))
""" + "".join(f"!(add-atom {space} {atom})\n" for space, atoms in {
    "&log": ("(who 7)", "(who 5)", "(grant (role 7))", "(grant (role 8))", "(link 7 6)", "(link 6 5)",
             "(link 5 (more 4))", "(may 7 read)", "(may 8 read)", "(isa a x)", "(sub a b)", "(sub b c)", "(sub c d)", "(sub d e)",
             "(sub e f)", "(sub z y)"),
    "&a": ("(who 7)", "(who 5)"), "&b": ("(grant 7)", "(grant 6)"), "&far": ("(dist 7 0)", "(dist 5 9)"),
    "&self": ("(worker 7)", "(worker 5)", "(badge 7)", "(badge 6)"),
}.items() for atom in atoms)
JOIN = "(match &log (, (who $x) (grant $x)) $x)"
PAIR = ("-(grant 7)", "-(who 7)", "+(grant 5)", "+(who 98)"), ("+(grant 98)", "-(grant 8)")
LINKS = ("-(link 6 5)", "-(link 7 6)", "+(link 7 5)"), ("+(link 98 7)", "-(link 5 (more 4))")
MANY = " ".join(map(str, range(1, 21)))
BOTH = {
    "a grant": ("(granted 7)", "yes", "(grant (asked 7))", ("-(grant 7)",), ("-(grant 8)", "+(grant (a b))")),
    "a grant within": ("(of-role 7)", "yes", "(grant (asked 7))", ("-(grant (role 7))",), ("-(grant (role 8))",)),
    "a grant, its entry holds a variable": ("(granted 7)", "yes", "(asked $any)", ("-(grant 7)",), ("-(grant 8)",)),
    "a grant, its entry is a rule": ("(granted 7)", "yes", "(rule (p $x) (q $x))", ("-(grant 7)",), ("-(grant 8)",)),
    # Its own answers what it has asked for, and what others then do there counts none the less.
    "a grant, its entry is one for any": ("(granted 7)", "yes", "(grant $any)", ("-(grant 7)", "+(grant 7)"), ("+(grant 8)",)),
    "a join": (f"(collapse {JOIN})", "7", "(grant 99)", *PAIR),
    "a join in the head of another": (f"(let $l (collapse {JOIN}) (size-atom $l))", "1", "(grant 99)", *PAIR),
    "a match within a match": ("(collapse (match &log (who $x) (match &log (grant $x) $x)))", "7", "(grant 99)", *PAIR),
    "a match within a function": ("(collapse (pairs))", "7", "(grant 99)", *PAIR),
    "a join, a function of each": ("(collapse (match &log (, (who $x) (grant $x)) (itself $x)))", "7", "(grant 99)", *PAIR),
    "a join, a function of each, by a function": ("(each-one)", "7", "(grant 99)", *PAIR),
    "a join within a function": ("(collapse (within $x))", "7", "(grant 99)", *PAIR),
    "a join within a function, given": ("(collapse (within 7))", "7", "(grant 99)", ("-(grant 7)", "-(who 7)"),
                                        ("+(grant 5)", "+(who 98)")),
    "a join that adds elsewhere": (
        "(let $l (collapse (match &log (, (who $x) (grant $x)) (add-atom &out (got $x)))) (collapse (match &out (got $x) $x)))",
        "7", "(grant 99)", *PAIR),
    "a list, and a match for each": ("(collapse (listed-ones))", "7", "(grant 99)", *PAIR),
    "a list given": ("(all-of (7 8))", "7 8", "(grant 99)", ("-(grant 7)", "-(grant 8)"), ("+(grant 5)", "-(who 7)")),
    "two spaces": ("(collapse (match &a (who $x) (match &b (grant $x) $x)))", "7", "(got 99)",
                   ("-&a (who 7)", "-&b (grant 7)", "+&b (grant 5)"), ("+&b (grant 98)", "-(who 7)")),
    "two spaces, the other first": (
        "(collapse (match &b (grant $x) (match &a (who $x) $x)))", "7", "(got 99)",
        ("-&a (who 7)", "-&b (grant 7)", "+&a (who 6)"), ("+&a (who 98)", "-(who 7)")),
    "two spaces, and it wrote to one before": (
        "(let $_ (add-atom &log (who 8)) (collapse (match &log (who $x) (match &b (grant $x) $x))))", "7", "(got 99)",
        ("-&b (grant 7)", "+&b (grant 8)", "+&b (grant 5)"), ("+&b (grant 98)", "-(grant 7)")),
    "a join of facts of the program": (
        "(collapse (match &self (, (worker $x) (badge $x)) $x))", "7", "(got 99)",
        ("-&self (badge 7)", "-&self (worker 7)", "+&self (badge 5)"), ("+&self (badge 98)", "-(who 7)")),
    "links": ("(collapse (match &log (link 7 $y) (match &log (link $y $z) $z)))", "5", "(link 99 9)", *LINKS),
    "links, joined": ("(collapse (match &log (, (link 7 $y) (link $y $z)) $z))", "5", "(link 99 9)", *LINKS),
    "links, its entry is the first of others": (
        "(collapse (match &log (, (link 7 $y) (link $y $z)) $z))", "5", "(link 7 9)",
        ("-(link 6 5)",), ("-(link 5 (more 4))", "+(link 98 7)")),
    "three links": ("(collapse (match &log (, (link 7 $x) (link $x $y) (link $y $z)) $z))", "more 4", "(link 99 9)",
                    ("-(link 6 5)", "-(link 7 6)", "-(link 5 (more 4))"), ("+(link 98 7)", "-(who 7)")),
    # Of the rights of 7, that it has given one itself is no news, and another is.
    "rights, and it gives one": ("(collapse (match &log (, (who $x) (may $x $r)) ($x $r)))", "7 read", "(may 7 write)",
                                 ("+(may 5 read)", "-(who 5)", "-(may 7 read)", "+(may 7 go)"), ("-(may 8 read)", "+(may 98 read)")),
    "what is not there": ("(collapse (case (match &log (grant 9) yes) ((Empty no) ($y $y))))", "no", "(grant 99)",
                          ("+(grant 9)",), ("+(grant 98)", "-(grant 7)")),
    "there is none": ("(if (== (collapse (match &log (grant 9) yes)) ()) none some)", "none", "(grant 99)",
                      ("+(grant 9)",), ("+(grant 98)", "-(grant 7)")),
    "a case of a join": (f"(collapse (case {JOIN} (($y $y) (Empty no))))", "7", "(grant 99)", *PAIR),
    "a transform": ("(collapse (transform &log (, (who $x) (grant $x)) $x))", "7", "(grant 99)", *PAIR),
    "a transform of two spaces": ("(collapse (transform &a (, (who $x) (read &b (grant $x))) $x))", "7", "(got 99)",
                                  ("-&a (who 7)", "-&b (grant 7)", "+&b (grant 5)"), ("+&b (grant 98)", "-(who 7)")),
    "a transform, none together": (
        "(collapse (transform &log (, (who 7) (absent (, (who $x) (grant (more $x))))) yes))", "yes", "(grant (more 99))",
        ("+(grant (more 5))", "-(who 5)"), ("+(grant (more 98))",)),
    "a transform, all together": (
        "(collapse (transform &log (collect (, (who $x) (grant $x)) $all) $all))", ", who 7 grant 7", "(grant 99)", *PAIR),
    # Its own entry leads it to more, or it takes what has led it.
    "its own leads on": ("(let $_ (add-atom &log (who 8)) (collapse (within $x)))", "7 8", "(grant 99)",
                         ("-(grant 7)", "-(grant 8)", "+(grant 5)"), ("+(grant 98)",)),
    "its own has led on, and goes": (
        "(let $_ (add-atom &log (who 8)) (let $l (collapse (within $x)) (let $_ (remove-atom &log (who 8)) $l)))", "7 8",
        "(grant 99)", ("-(grant 7)", "-(grant 8)"), ("+(grant 98)",)),
    "it takes what has led it": (
        "(let $l (collapse (within $x)) (let $_ (remove-atom &log (who 7)) $l))", "7", "(got 99)",
        ("-(grant 7)", "+(grant 5)"), ("+(grant 98)", "-(who 5)")),
    "it takes both": (
        "(let $l (collapse (within $x)) (let $_ (remove-atom &log (who 7)) (let $_ (remove-atom &log (grant 7)) $l)))",
        "7", "(got 99)", ("+(grant 5)",), ("+(grant 7)", "+(who 98)", "+(grant 98)")),
}
PETTA = {
    "a join, counted": (f"(length (collapse {JOIN}))", "1", "(grant 99)", *PAIR),
    "a join, folded": ("(foldall + (match &log (, (who $x) (grant $x)) 1) 0)", "1", "(grant 99)", *PAIR),
    "a join of facts of the program, folded": (
        "(foldall + (match &self (, (worker $x) (badge $x)) $x) 0)", "7", "(got 99)",
        ("-&self (badge 7)", "-&self (worker 7)", "+&self (badge 5)"), ("+&self (badge 98)", "-(who 7)")),
    "a join, once": (f"(once {JOIN})", "7", "(grant 99)", ("-(grant 7)", "-(who 7)"), ("+(grant 98)", "-(grant 8)")),
    "a join, filtered": ("(collapse (match &log (, (who $x) (grant $x)) (if (> $x 6) $x (empty))))", "7", "(grant 99)", *PAIR),
    "a match, filtered": ("(collapse (match &log (who $x) (if (> $x 6) $x (empty))))", "7", "(got 99)",
                          ("-(who 7)", "+(who 98)"), ("-(grant 7)", "+(link 1 2)")),
    "a long list": (f"(collapse (let $y (superpose ({MANY})) (match &log (grant $y) $y)))", "7 8", "(grant 99)",
                    ("-(grant 7)", "-(grant 8)", "+(grant 5)"), ("+(grant 98)", "-(who 7)")),
    "how many for each": ("(collapse (match &log (who $x) (let $n (length (collapse (match &log (grant $x) yes)))"
                          " (let $_ (add-atom &out (n $x $n)) (n $x $n)))))", "n 7 1 n 5 0", "(grant 99)",
                          ("-(grant 7)", "+(grant 5)", "-(who 5)"), ("+(grant 98)", "-(grant 8)")),
    "how many for each, by a function": ("(collapse (match &log (who $x) (how-many $x)))", "1 0", "(grant 99)",
                                         ("-(grant 7)", "+(grant 5)", "-(who 5)"), ("+(grant 98)", "-(grant 8)")),
    "a test for each": ("(collapse (match &log (who $x) (case (match &log (lost $x) yes)"
                        " ((Empty (let $_ (add-atom &out (free $x)) $x)) ($y (empty))))))", "7 5", "(lost 99)",
                        ("+(lost 7)", "-(who 5)"), ("+(lost 98)", "-(grant 7)")),
    "a saturation": ("(let $l (collapse (match &log (isa $c $x) (add-isa $c $x))) (collapse (match &set (isa $c $x) $c)))",
                     "a b c d e f", "(sub 99 98)", ("-(sub b c)", "+(sub f z)", "+(isa z x)"), ("-(sub z y)", "+(sub 98 97)")),
    "is it there": ("(case (once (match &log (grant 9) yes)) ((Empty no) ($_ seen)))", "no", "(grant 99)",
                    ("+(grant 9)", "+(grant $any)"), ("+(grant 98)", "-(grant 7)")),
    "a relaxation": ("(let $l (collapse (let $u (superpose (7)) (relax $u))) (collapse (match &far (dist $k $v) ($k $v))))",
                     "7 0 5 9 6 1", "(got 99)", ("-(link 7 6)",), ("+(grant 98)",)),
    "a pattern put together": ("(collapse (let $p (cons who $t) (match &log $p $t)))", "7 5", "(got 99)",
                               ("-(who 7)", "+(who 98 99)"), ("-(link 7 6)", "+(grant 98)")),
    "a transform, once": ("(once (transform &log (, (who $x) (grant $x)) $x))", "7", "(grant 99)",
                          ("-(grant 7)", "-(who 7)"), ("+(grant 98)", "-(grant 8)")),
    "a transaction": ("(transaction (collapse (within $x)))", "7", "(grant 99)", *PAIR),
    **{f"a transaction that adds, {name}": (f"(transaction (let $_ (add-atom &log (who 8)) {read}))", finds, "(grant 99)",
                                            ("-(grant 7)", "-(grant 8)", "+(grant 5)"), ("+(grant 98)",))
       for name, read, finds in (("a function", "(collapse (within $x))", "7 8"), ("a join", f"(collapse {JOIN})", "7 8"),
                                 ("folded", "(foldall + (match &log (, (who $x) (grant $x)) 1) 0)", "2"),
                                 ("each", "(collapse (match &log (, (who $x) (grant $x)) (id $x)))", "7 8"))},
}
# A question looks for a grant and has three answers, and every firing brings many rows, this one first.
# HE finds 7 and 7.0 equal.
CROWDS = {f"asked for a grant of {one}, and many rows come with each answer, first {row}": (one, row, wanted)
          for one, row, wanted in (
              ("7", "(z 0)", "1 2 3"), ("7", "(grant 8)", "1 2 3"), ("7", "(grant (7))", "1 2 3"),
              ("7", "(grant 7)", "1"), ("7", "(grant $any)", "1"),
              ("7", "(grant 7.0)", {"petta": "1 2 3", "he": "1"}), ("7.0", "(grant 7)", {"petta": "1 2 3", "he": "1"}),
              ("True", "(grant True)", "1"), ("True", "(grant $holds)", "1"), ("(== 1 1)", "(grant True)", "1"),
              ("(== 1 1)", "(grant $holds)", "1"), ("(== 1 2)", "(grant $holds)", "1 2 3"), ("True", '(grant "True")', "1 2 3"))}
CROWD = "(let $_ (collapse (transform &s (, (row 3) (let $holds (== 1 1)) (let $g (granted ONE)) (let $y (superpose (1 2 3))))" \
    f" (, (got $y) ROW {' '.join(f'(z {n})' for n in range(1, 31))}) &log)) (collapse (match &log (got $y) $y)))"
# What a table has kept of its rows says no more than which spaces it has read.
TABLED = f"""!(import! &self (library lib_tabling))
(= (counted-from $z) (+ $z (length (collapse {JOIN}))))
!(tabled (counted-from $z))
(= (of-its-own $z) (let $n (new-space) (let $_ (add-atom $n (has $z)) (collapse (match $n (has $x) $x)))))
!(tabled (of-its-own $z))
(= (and-does $answer) (let $_ (add-atom &s (did)) $answer))
"""
COUNTS = "(collapse (transform &s (, (row 3) (let $n (counted-from 0)) (let $y (superpose (1 2)))) (after $y)))"
KEPT = {
    f"joined: a count kept in a table, {when}, and {change}": (
        f"{before}{COUNTS}{')' * bool(before)}", change, wanted)
    for when, before in (("asked for here", ""), ("asked for before", "(let $_ (counted-from 0) "))
    for change, wanted in (("-(grant 7)", "1"), ("-(who 7)", "1"), ("+(grant 5)", "1"), ("+&b (grant 5)", "1 2"), ("+(other)", "1 2"))
}
# In the default profile the answers of a table stand as long as the program does, and in the others
# until something is written.  What the space of a call's own was, nobody asks any more.
COUNTS_AND_DOES = COUNTS.replace("(counted-from 0)", "(and-does (counted-from 0))")
KEPT.update({
    f"kept: {name}, and {change}": (work, change, wanted) for name, work, change, wanted in (
        ("a count", f"(let $_ (counted-from 0) {COUNTS})", "+(other)", "1 2"),
        # Another answer comes to it, and it still has this one.
        ("a count", f"(let $_ (counted-from 0) {COUNTS})", "+&self (= (counted-from $z) 9)", "1 2"),
        ("a count, a row comes", f"(let $_ (counted-from 0) (let $_ (add-atom &log (another)) {COUNTS}))", "+(other)", "1 2"),
        ("a count, another comes to it", f"(let $_ (counted-from 0) (let $_ (add-atom &log (grant 5)) " + COUNTS.replace(
            "(counted-from 0)", "(if (> (counted-from 0) 0) some none)") + "))", "+(other)", "1 2"),
        ("a count, and it does something", f"(let $_ (counted-from 0) {COUNTS_AND_DOES})", "-(grant 7)", "1"),
        ("a count, a row comes, and it does something",
         f"(let $_ (counted-from 0) (let $_ (add-atom &log (another)) {COUNTS_AND_DOES}))", "+&b (grant 5)", "1 2"),
        *(("a count that another question has asked for, and it does something",
           f"(let $_ (collapse (transform &s (, (read (row 3)) (let $n (counted-from 0))) $n)) {COUNTS_AND_DOES})", change, wanted)
          for change, wanted in (("-(grant 7)", "1"), ("+&b (grant 5)", "1 2"))),
        ("a count that it asks for itself", COUNTS, "+(other)", "1 2"),
        ("a count that it asks for itself", COUNTS, "-(grant 7)", "1"),
        ("a count that it asks for twice when it has done something", COUNTS.replace(
            "(counted-from 0)", "(let $_ (add-atom &s (did)) (let $_ (counted-from 0) (counted-from 0)))"), "+(other)", "1"),
        ("a space of its own", f"(let $_ (of-its-own 1) {COUNTS.replace('counted-from 0', 'of-its-own 1')})", "+(other)", "1 2"))
})
# Each answer has a row of its own, and one of two alike goes after each firing.
ALIKE = {
    f"rows that are {what}, one by one": (
        "!(bind! &rows (new-space))\n" + "".join(f"!(let $p {row} (add-atom &rows $p))\n" for row in (one, one, other)) +
        f"(= (one-less $y) (let $p {one} (let $_ (collapse (once (transform &rows (take $p) gone))) $y)))\n",
        f"{one} {one} {other}")
    for what, one, other in (("plain", "(r 1)", "(r 2)"), ("cells", "(cons r 1)", "(cons r 2)"))
}
HE = {
    "a join, unified": ("(collapse (unify &log (, (who $x) (grant $x)) $x no))", "7", "(grant 99)", *PAIR),
    "a join of named spaces": ("(collapse (match (, (&log (who $x)) (&b (grant $x))) $x))", "7", "(got 99)",
                               ("-(who 7)", "-&b (grant 7)", "+&b (grant 5)"), ("+&b (grant 98)", "-(grant 7)")),
    "a choice of patterns": ("(collapse (match &log (| (who $x) (may $x read)) $x))", "7 5 7 8", "(got 99)",
                             ("-(who 7)", "-(may 8 read)"), ("+(grant 98)",)),
    "a grant of 7, which is asked for as 7.0": ("(granted 7.0)", "yes", "(asked 7)", ("-(grant 7)", "+(grant 7.0)"),
                                                ("-(grant 8)",)),
}

# What a question reads and changes itself, and what is done there then.  Where a later question of the
# firing does that, it is as much its own.  Where it follows the firing of the first of two answers, the
# second rests on it.  Its own changes are exempt, each by itself.  What others take there is not, whoever
# had brought it.  The question, what it finds, what leaves its answers, and what ends them.
GRANTS, WHOLE = "(collapse (match &log (grant $x) $x))", "(entries)"
# By way of a space that is made for the question alone, the sources are read whole.
AS_ONE, IN_COMMON, AS_IT_WAS = ("(collapse (match (| &log &s) (grant $x) $x))", "(collapse (match (, &log &log) (grant $x) $x))",
                                "(with-space-snapshot $z &log (collapse (match $z (grant $x) $x)))")
HOLDS = STORES + "!(add-atom &log (who 7))\n!(add-atom &log (who 5))\n" + "!(space-push &pile a)\n" * 2


def then_does(read, *acts):
    """What READ finds, after which the question does ACTS."""
    return f"(let $g {read} " + "".join(f"(let $did{n} {act} " for n, act in enumerate(acts)) + "$g" + ")" * (len(acts) + 1)


def does_first(act, read):
    return f"(let $before {act} {read})"


ADDS, TAKES, OTHERS_DO = "(add-atom &log (grant 9))", "(remove-atom &log (grant 8))", ("-(grant 7)", "+(grant 5)")
ITSELF = {
    "it adds one": (then_does(GRANTS, ADDS), "7 8", ("+(other)", "-(who 7)", "+($any 5 6)"),
                    (*OTHERS_DO, "+(grant 9)", "-(grant 9)", "-(grant 9) +(grant 9)", "+($any 5)")),
    "it adds one and asks": (does_first(ADDS, GRANTS), "7 8 9", ("+(other)",), (*OTHERS_DO, "+(grant 9)")),
    "it takes one": (then_does(GRANTS, TAKES), "7 8", ("+(other)",), (*OTHERS_DO, "+(grant 8)")),
    "it takes one and asks": (does_first(TAKES, GRANTS), "7", ("+(other)",), (*OTHERS_DO, "+(grant 8)")),
    "it takes one and asks again": (then_does(GRANTS, TAKES, GRANTS), "7 8", ("+(other)",), (*OTHERS_DO, "+(grant 8)")),
    "it takes one, asks again, and for one alone": (
        then_does(GRANTS, TAKES, GRANTS, "(granted 5)"), "7 8", ("+(other)",), ("-(grant 7)", "+(grant 8)", "+(grant 5)")),
    # What a join asks for with the values that it has found can have been asked for before, or be asked for again.
    "it takes one that it has joined, and joins again": (
        then_does(f"(collapse {JOIN})", "(remove-atom &log (grant 7))", f"(collapse {JOIN})"), "7", ("+(grant 98)",),
        ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it takes one that it has asked for alone, and joins it": (
        then_does("(granted 7)", "(remove-atom &log (grant 7))", f"(collapse {JOIN})"), "yes", ("+(grant 98)",),
        ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it takes one that it has joined, and asks for it alone": (
        then_does(f"(collapse {JOIN})", "(remove-atom &log (grant 7))", "(granted 7)"), "7", ("+(grant 98)",),
        ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it takes one that it has joined, and joins it with others": (
        then_does(f"(collapse {JOIN})", "(remove-atom &log (grant 7))", "(collapse (match &log (, (who $y) (grant $y) (grant $z)) $z))"),
        "7", ("+(grant 98)",), ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it adds one that leads its join on, and joins again": (
        then_does(f"(collapse {JOIN})", "(add-atom &log (who 8))", f"(collapse {JOIN})"), "7", ("+(grant 98)",),
        ("-(who 8)", "-(grant 8)", "+(grant 8)", "-(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it takes one that it has not asked for, joins it, and asks for it alone": (
        does_first("(remove-atom &log (grant 7))", then_does(f"(collapse {JOIN})", "(granted 7)")), "", ("+(grant 98)",),
        ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it counts all, takes one, and counts again": (then_does(WHOLE, TAKES, WHOLE), "5", ("+&s (other)",), ("+(other)", "-(who 7)")),
    "it adds one and takes it again": (
        then_does(GRANTS, ADDS, "(remove-atom &log (grant 9))"), "7 8", ("+(other)",), (*OTHERS_DO, "+(grant 9)")),
    "it asks for one that is not there, and adds that": (
        then_does("(granted 9)", ADDS), "", ("+(other)", *OTHERS_DO), ("+(grant 9)", "-(grant 9)", "+(grant $any)")),
    "it adds one for a row it has joined": (
        then_does(f"(collapse {JOIN})", "(add-atom &log (grant 5))"), "7",
        ("+(other)", "+(grant 98)", "-(grant 8)"), ("+(grant 5)", "-(grant 5)", "-(grant 7)", "-(who 5)", "+(who 8)")),
    "it takes one that it has joined": (
        then_does(f"(collapse {JOIN})", "(remove-atom &log (grant 7))"), "7", ("+(grant 98)",),
        ("+(grant 7)", "+(grant 5)", "-(who 5)", "+(who 98)")),
    "it counts all and adds one": (
        then_does(WHOLE, "(add-atom &log (entry))"), "5", ("+&s (other)",), ("+(other)", "-(who 7)", "+(entry)", "-(entry)")),
    "it counts all and takes one": (then_does(WHOLE, TAKES), "5", ("+&s (other)",), ("+(other)", "-(who 7)")),
    "it takes one and counts all": (does_first(TAKES, WHOLE), "4", (), ("+(other)", "-(who 7)")),
    "it adds facts to the program": (
        then_does("(collapse (match &self (worker $x) $x))", "(add-atom &self (worker 9))"), "7 6",
        ("+&self (other)",), ("-&self (worker 7)", "+&self (worker 5)", "-&self (worker 9)")),
    "a transform that it asks adds one": (
        then_does(GRANTS, "(collapse (transform &s (, (row 4) (let $added (add-atom &log (grant 9)))) done))"), "7 8",
        ("+(other)",), (*OTHERS_DO, "-(grant 9)")),
    "a transform that it asks makes one": (
        then_does(GRANTS, "(collapse (transform &s (row 4) (grant 9) &log))"), "7 8", ("+(other)",),
        (*OTHERS_DO, "-(grant 9)")),
    "a transform that it asks takes one": (
        then_does(GRANTS, "(collapse (transform &log (take (grant 8)) done))"), "7 8", ("+(other)",), OTHERS_DO),
    # It has gone on because no other grant was left.
    "a transform that it asks takes all, and it asks for one": (
        does_first("(collapse (transform &log (take (grant $x)) done))", "(collapse (match &log (grant 7) yes))"), "",
        ("+(other)",), ("+(grant 8)", "+(grant 7)")),
    "a transform that it asks takes the one for any, and it asks for all": (
        does_first("(collapse (transform &self (take (free 3)) done))", "(collapse (match &self (free $u) $u))"), "",
        ("+&self (other)",), ("+&self (free 4)",)),
    "it sets a state": (then_does("(get-state &clock)", "(change-state! &clock 6)"), "5", ("(change-state! &clock 9)",), ()),
    "it sets another state": (
        then_does("(get-state &clock)", "(change-state! &other 6)"), "5", ("(change-state! &other 9)",), ("(change-state! &clock 9)",)),
}
# One row alone, named by each kind of value.
VALUES = ("a", "7", "-7", "4294967303", "123456789012345678901234567890", "2.5", '"a"', '"a longer text, with spaces"', "True", "(a 7)")
for value, other in zip(VALUES, VALUES[1:] + VALUES[:1]):
    ITSELF[f"it asks for {value} alone, and puts it there"] = (
        f"(let $there (collapse (match &log (held {value}) yes)) (let $did (add-atom &log (held {value})) (size-atom $there)))", "0",
        (f"+(held {other})",), (f"+(held {value})", f"-(held {value})"))
# By way of a space that ends before the question does.
FILES = {"grants.metta": "(grant 11)\n", "items.metta": "(item 1)\n",
         "asks.metta": "!(let $at (collapse (match &self (worker $w) $w)) (add-atom &self (asked $at)))\n"}
NEEDS = {"&items": "!(import! &self items)\n!(bind! &items (mod-space! items))\n", "rhometta": "!(import! &self rhometta)\n"}
ITEMS, ALONE = "(collapse (match &self (item $x) $x))", "(collapse (match (module-space-no-deps &items) (item $x) $x))"


def carried(code):
    """What a process has received that was sent CODE to evaluate."""
    sent = f"(rho:send (rho:quote rho:nil) (rhometta:eval {code}))"
    return f"(collapse (let (rho:val $v) (rhometta:run (rho:par {sent} (rho:recv (rho:quote rho:nil) $p (rho:drop $p)))) $v))"


ITSELF.update({
    "it loads a file": (
        does_first("(collapse (import! &self grants))", "(collapse (match &self (grant $x) $x))"), "11",
        ("+&self (other)",), ("+&self (grant 5)",)),
    "it asks a snapshot": (AS_IT_WAS, "7 8", ("+(other)", "-(who 7)"), OTHERS_DO),
    "it asks a snapshot that it writes to": (
        f"(with-space-snapshot $z &log {does_first('(add-atom $z (grant 9))', '(collapse (match $z (grant $x) $x))')})", "7 8 9",
        ("+&s (other)",), ("+(other)", *OTHERS_DO)),
    "it asks two spaces as one": (AS_ONE, "7 8", ("+(other)", "+&s (other)"), (*OTHERS_DO, "+&s (grant 5)")),
    "it asks two spaces as one, and then for all of one": (
        then_does(AS_ONE, "(collapse (get-atoms &log))"), "7 8", ("+&s (other)", "+(other)"), (*OTHERS_DO, "+&s (grant 5)")),
    "it asks for what two spaces have": (IN_COMMON, "7 8", ("+(other)", "-(who 7)"), OTHERS_DO),
    **{f"{asks}, {does}": (then_does(read, act), "7 8", stands, falls)
       for asks, read in (("it asks a snapshot", AS_IT_WAS), ("it asks two spaces as one", AS_ONE),
                          ("it asks for what two spaces have", IN_COMMON))
       for does, act, stands, falls in (("and adds one", ADDS, ("+&self (other)",), ("+(other)", "+(grant 9)", "-(grant 9)", *OTHERS_DO)),
                                        ("and takes one", TAKES, ("+&self (other)",), ("+(other)", *OTHERS_DO)))},
    "it makes two spaces, and asks the later": (
        "(let* (($one (new-space)) ($two (new-space)) ($did (add-atom $one (grant 1))) ($too (add-atom $two (grant 2)))) "
        "(collapse (match $two (grant $x) $x)))", "2", ("+(other)", "-(grant 7)"), ()),
})
ITSELF_IN = {
    "petta": {
        "it loads a file that asks": (
            does_first("(collapse (import! &self asks))", "(collapse (match &self (asked $x) $x))"), "7 6",
            ("+&self (other)",), ("-&self (worker 7)", "+&self (worker 5)")),
        "it adds another of one": (then_does(GRANTS, "(add-atom &log (grant 7))"), "7 8", ("+(other)",), OTHERS_DO),
        "a name that nothing had, and it puts one there": (
            then_does("(length (collapse (match &later (grant $x) $x)))", "(add-atom &later (grant 1))"), "0",
            ("+&later (other)",), ("+&later (grant 2)", "+&later (grant 1)")),
        "a name that nothing had, it counts all, and puts one there": (
            then_does("(length (collapse (get-atoms &later)))", "(add-atom &later (grant 1))"), "0",
            ("+(other)",), ("+&later (other)",)),
        "a transaction of its own adds one": (
            then_does(GRANTS, "(transaction (add-atom &log (grant 9)))"), "7 8", ("+(other)",),
            (*OTHERS_DO, "-(grant 9)")),
        "a transaction of its own takes one": (
            then_does(GRANTS, "(transaction (remove-atom &log (grant 8)))"), "7 8", ("+(other)",), OTHERS_DO),
        "a transaction of its own sets a state": (
            then_does("(get-state &clock)", "(transaction (change-state! &clock 6))"), "5", ("(change-state! &clock 9)",), ()),
    },
    # Of equal copies its own go first.
    "he": {
        "it asks by unify": ("(collapse (unify &self (worker $x) $x none))", "7 6",
                             ("+&self (other)", "+&self (= (other) 1)", "+(worker 5)"), ("-&self (worker 7)", "+&self (worker 5)")),
        "it asks in what it sends": (carried("(match &log (grant $x) $x)"), "7 8", ("+(other)",), OTHERS_DO),
        "it writes in what it sends": (
            carried(does_first("(add-atom &log (grant 9))", "(match &log (grant $x) $x)")), "7 8 9",
            ("+(other)",), (*OTHERS_DO, "+(grant 9)")),
        "it adds one to a space that is imported": (
            then_does(ITEMS, "(add-atom &items (item 2))"), "1", ("+&items (other)",),
            ("-&items (item 1)", "-&items (item 2)", "+&items (item 5)")),
        "it takes one from a space that is imported": (
            then_does(ITEMS, "(remove-atom &items (item 1))"), "1", ("+&items (other)",), ("+&items (item 5)",)),
        # A module's space without what it imports is asked as a whole.
        "it adds one to a space that it asks alone": (
            then_does(ALONE, "(add-atom &items (item 2))"), "1", ("+(other)",),
            ("-&items (item 2)", "-&items (item 1)", "+&items (item 5)", "+&items (other)")),
        "it adds another of one": (
            then_does(GRANTS, "(add-atom &log (grant 7))"), "7 8", ("+(other)",),
            ("-(grant 7)", "+(grant 7)", "-(grant 8)")),
        "it adds another of one and takes one": (
            then_does(GRANTS, "(add-atom &log (grant 7))", "(remove-atom &log (grant 7))"), "7 8", ("+(other)",), OTHERS_DO),
        "it adds another of one and takes both": (
            then_does(GRANTS, "(add-atom &log (grant 7))", *["(remove-atom &log (grant 7))"] * 2), "7 8", ("+(other)",),
            ("+(grant 7)", "-(grant 8)")),
    },
}
ITS_ROWS = "!(add-atom &self (worker 7))\n!(add-atom &self (worker 6))\n!(add-atom &self (free $any))\n"
# In a space of another KIND, where a question may rest on all of the space.
KINDS_OF_SPACE = ("set", "hash", "stack", "queue", "priority")
THERE = "(collapse (match &kind (grant $x) $x))"
IN_A_KIND = {
    "it adds one": (then_does(THERE, "(add-atom &kind (grant 9))"), "7 8", ("+&s (other)",),
                    ("-&kind (grant 7)", "-&kind (grant 9)", "+&kind (grant 5)")),
    "it adds one and asks": (does_first("(add-atom &kind (grant 9))", THERE), "7 8 9", ("+&s (other)",),
                             ("-&kind (grant 9)", "-&kind (grant 7)", "+&kind (grant 5)")),
    "it takes one": (then_does(THERE, "(remove-atom &kind (grant 8))"), "7 8", ("+&s (other)",),
                     ("-&kind (grant 7)", "+&kind (grant 5)")),
    "it counts all and adds one": (
        then_does("(let $all (collapse (get-atoms &kind)) (size-atom $all))", "(add-atom &kind (grant 9))"), "2",
        ("+&s (other)",), ("-&kind (grant 7)", "-&kind (grant 9)", "+&kind (grant 5)")),
}
# A question with two answers changes something with the second, or with the first, of what it has
# read before: a later question does so after the first, and what that has changed is another
# firing's for the second.  HE has all the answers of a question before the next question; PeTTa
# asks for the second when all is done that follows the first.
TURNS = """(= (turns) (let $g READS (let $y (superpose (1 2)) (let $did (if (== $y WITH) CHANGES none) $y))))
"""
BETWEEN = {
    f"{what}, {when}": (TURNS.replace("READS", reads).replace("CHANGES", changes).replace("WITH", which), others, wanted)
    for what, reads, changes, others in (
        ("a grant that it takes", GRANTS, TAKES, "-(grant 7)"),
        ("a grant that it takes in all", WHOLE, TAKES, "+(other)"),
        ("a grant that it takes and has joined", f"(collapse {JOIN})", "(remove-atom &log (grant 7))", "-(grant 7) +(grant 7)"),
        ("a state that it sets", "(get-state &clock)", "(change-state! &clock 6)", "(change-state! &clock 9)"))
    # The value that it has set itself is no condition.
    for when, which, wanted in (("others first", "2", {"petta": "1", "he": "2" if "state" in what else ""}),
                                ("others after it", "1", "1"))
}
# Questions that write and do not look, twice: neither rests on what the other changes.
WRITES = ["(add-atom &log (grant 9))", "(remove-atom &log (grant 8))", "(remove-atom &log (never))", "(space-push &pile b)",
          "(space-pop &pile)", "(change-state! &clock 6)", "(add-atom &kinds (grant 9))"]

# While others write other things to the space that a question reads, it is asked at some moment, and fires.
BUSY = """!(bind! &out (new-space))
(= (saw) (let $seen QUESTION (let $_ (add-atom &out (noted)) $seen)))
(= (ask $n) (if (== $n 0) () (let $_ (collapse (transform &s (, (row 3) (let $seen (saw))) (saw $seen) &out)) (ask (- $n 1)))))
(= (noise $n) (if (== $n 0) () (let $_ (add-atom &log (noise $n)) (noise (- $n 1)))))
!(let $_ (collapse (hyperpose ((ask 60) (noise 1500) (ask 60) (noise 1500)))) ())
(= (saw-all) (let $all (collapse (match &out (saw $seen) $seen)) (size-atom $all)))
"""
READERS = ["(== (collapse (match &log (grant 7) yes)) ())", "(case (match &log (grant 7) yes) ((Empty no) ($y $y)))",
           "(collapse (match &log (grant $x) (match &log (grant $x) $x)))", "(collapse (match &log (, (grant $x) (grant $y)) $x))"]

# What follows the first firing lifts the limit.  Whether the question did something before it looked:
LOOKS = [
    "(+ 1 2)", "(get-state &clock)", "(match &log (old) yes)", "(collapse (get-atoms &log))", "(get-type tagged)",
    "(map-atom (1 2) $x (double $x))", "(foldl-atom (1 2 3) 0 $a $b (+ $a $b))", "(filter-atom (1 2 3) $x (> $x 1))",
    "(collapse (superpose (1 2)))", "(let $f double ($f 3))", "(repr (a b))", "(car-atom (a b))", "(eval (double 2))",
    "(case 3 ((3 three) ($_ other)))", "(collapse (transform &log (old) seen))",
    "(collapse (hyperpose ((double 1) (double 2))))", "(space-peek &pile)",
    "(collapse (match &code (kept $w) (work-record $w)))",
    "(collapse (match (| &log &s) (old) yes))", "(collapse (match (, &log &log) (old) yes))", "(space-union &log &pile)",
    "(space-intersection &log &log)", "(with-space-snapshot $z &log (collapse (match $z (old) yes)))",
]
ACTS = [
    "(add-atom &log (new))", "(remove-atom &log (old))", "(remove-atom &log (never))", "(new-space)", "(change-state! &clock 6)",
    "(println! said)", "(io:sleep 1)", "(add-atom &self (= (other) 1))", "(add-atom &self (fact))",
    "(collapse (transform &log (take (old)) taken))",
    "(collapse (hyperpose ((add-atom &log (one)) (add-atom &log (two)))))", "(tensor:builder i64 (2))",
    "(space-push &pile b)", "(space-pop &pile)", "(space-truncate &pile 0)", "(work-new (superpose (1 2 3)))",
    "(collapse (match &code (kept $w) (work-take $w 1)))", "(collapse (match &code (kept $w) (work-count $w)))",
    "(let $u (space-union &log &s) (add-atom $u (new)))", "(with-space-snapshot $z &log (add-atom $z (new)))",
    "(collapse (match &code (kept $w) (work:view $w)))", "(runtime-stats!)",
]
LISTED_MATCH = "(collapse (let $p (superpose (1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18)) (match &log ($p) $p)))"
ONLY = {"petta": (["((|-> ($x) (* $x 2)) 3)", "(maplist (double-of) (1 2))", "(twice double 2)", LISTED_MATCH,
                   "(transaction (double 2))", "(transaction (collapse (match &log (old) yes)))"],
                  ["(random-int 1 9)", "(current-time)", "(collapse (bind! &made (new-space)))",
                   "(transaction (add-atom &log (new)))"]),
        "he": ([], ["(bind! &made (new-space))", "(new-state 5)"])}
# A question that has looked would do this when it is asked again, and does not.
WOULD = {
    "both": [
        "(add-atom-nodup &log (new))", "(collapse (match &log (old) (add-atom &log (new))))", "(let $g add-atom ($g &log (new)))",
        "(collapse (superpose ((add-atom &log (one)) (add-atom &log (two)))))", "(add-atom &code (= (added) 1))",
        "(collapse (transform &log (, (read (old)) (let $_ (add-atom &log (new)))) seen))", "(collapse (transform &log (old) (new) &code))",
        "(case (add-atom &log (new)) (($_ done)))", "(let $_ (add-atom &log (new)) (double 2))", "(io:cancel 1)", "(io:forward 1 &log)",
        "(__cetta_lib_io_retract 1)", "(io:submit (timer:after 0))", "(map-atom (1 2) $x (add-atom &log (n $x)))", "(collapse (await (transform &log (take (nobody)) x)))",
        "(collapse (whenever (transform &log (read (old)) (add-atom &log (w)))))", "(collapse (transform (waiting &log) (take $rule) gone))",
        "(import! &self dict)", "(trace! said 5)", '(__cetta_lib_system_write stdout "said")'],
    "petta": [
        "(change-state! named 6)", "(change-state! fresh 6)", "(add-atom &fresh (x))", "(bind! &code (new-space))",
        "(progn (catch (transaction (progn (add-atom &log (new)) (/ 1 0)))) (add-atom &log (newer)))",
        "(progn (catch (add-atom &log (new))) (double 2))", "(once (hyperpose ((add-atom &log (one)) (add-atom &log (two)))))",
        "(foldall + (progn (add-atom &log (new)) 1) 0)", "(maplist (|-> ($x) (add-atom &log (n $x))) (1 2))",
        "(foldl-atom (1 2) 0 $a $b (progn (add-atom &log (n $b)) (+ $a $b)))", "(let $c (quote (add-atom &log (new))) (eval $c))",
        "(forall (superpose (1 2)) (|-> ($x) (add-atom &log (n $x))))", "(with_mutex m (add-atom &log (new)))", "(test 1 2)"],
    "he": ["(chain (add-atom &log (new)) $x $x)", "(function (chain (eval (add-atom &log (new))) $x (return $x)))",
           "(collapse-bind (add-atom &log (new)))", "(evalc (add-atom &log (new)) &self)",
           "(metta (add-atom &log (new)) %Undefined% &self)", "(add-reduct &log (+ 1 2))"],
}
AGAIN = """!(import! &self waiting)
!(let $_ (io:submit (timer:after 3600000)) ())
!(let $_ (collapse (whenever (transform &log (read (somebody)) (add-atom &log (w))))) ())
(= (asked) (limit))
(= (turned) (let $_ (remove-atom &self (= (asked) (limit))) (let $_ (add-atom &self (= (asked) (let $_ WOULD (limit)))) True)))
(= (goes-on) (case (io:status 1) (((timer:status $how $ms) $how) ($other $other))))
(= (rows-of $space) (collapse (match $space $x (quote $x))))
(= (named) NAMED)
(= (is-now) (let* (($a (rows-of &log)) ($b (rows-of &pile)) ($c (rows-of &code)) ($d (rows-of (waiting &log))) ($e (get-state &clock))
   ($f (goes-on)) ($g (named)) ($h (collapse (match &self (= (other) $x) $x))) ($i (collapse (match &self (fact) there))))
  (now $a $b $c $d $e $f $g $h $i)))
(= (turns-it $y) (let $_ (if (== $y 1) (turned) ()) $y))
(= (tried) (let* (($before (is-now)) ($fired (collapse (transform &s (, (row 3) (let $n (asked)) (let $y (superpose (1 2)))) (turns-it $y)))) ($after (is-now)))
   (case (== $before $after) ((True (as-it-was $fired)) ($_ (changed $fired $before $after))))))
"""
NAMED = {"petta": "(let* (($a (get-state named)) ($b (case (catch (get-state fresh)) (((Error $x $y) none) ($z $z)))) ($c (rows-of &fresh))) ($a $b $c))",
         "he": "none"}
KINDS = """(: tagged Kind)
(= (double $x) (* 2 $x))
(= (double-of) double)
(= (twice $f $x) ($f ($f $x)))
(= (limit) 3)
(= (lift) (let $_ (remove-atom &self (= (limit) 3)) (add-atom &self (= (limit) 4))))
!(add-atom &log (old))
!(add-atom &s (row 3))
!(space-push &pile a)
!(let $w (work-new (superpose (1 2 3))) (add-atom &code (kept $w)))
"""

# Calls that a question puts together from what it finds in a space, and types.  What it has
# found is a value, and eval runs it.
FOUND = """!(add-atom &code (body (secret)))
!(add-atom &code (name whispered))
(= (secret) (superpose (a b)))
(= (whispered $x) (superpose (a b)))
(= (name-of) (match &code (name $f) $f))
(= (hushed $x) (let $_ (if (== $x FIRST) (let $_ (remove-atom &self (= (secret) (superpose (a b))))
   (remove-atom &self (= (whispered $y) (superpose (a b))))) ()) $x))
"""
COMPUTED = {
    "petta": [("(, (read &code (body $b)) (let $x (map-atom (1) $_ (eval $b)))) (hushed $x)", "(a)"),
              ("(let $x (maplist (name-of) (1))) (hushed $x)", "(a)"),
              ("(let $x ((name-of) 1)) (hushed $x)", "a")],
    "he": [("(, (read &code (body $b)) (let $x (map-atom (1) $_ $b))) (hushed $x)", "(a)"),
           ("(let $x ((name-of) 1)) (hushed $x)", "a")],
}
# HE runs the functions that a type is said by, on a copy of the space.
SAID_EQUATION = "(= (said $x) (Tagged $x))"
SAID_KIND = "(= (said Kind) (Tagged Kind))"
SAID_BY = f"""(: Tagged (-> Type Type))
(: Kind Type)
(: Done Type)
(: item Kind)
(: said (-> Type Type))
{SAID_EQUATION}
(type-level-function said)
(: by-equation (-> $t (said $t)))
(: found (-> Type Type))
(= (found $x) (unify &self (tag $g) ($g $x) $x))
(tag Tagged)
(type-level-function found)
(: by-row (-> $t (found $t)))
(: takes (-> (Tagged Kind) Done))
!(add-atom &s (row 3))
"""
SAID = {
    f"a type said by {what}, {'asked for after a change' if acts else 'asked for'}, and then {change}": (
        f"(get-type (takes ({call} item)))", acts, change, wanted)
    for acts in (False, True)
    for what, call, change, wanted in (
        *(("an equation", "by-equation", change, "Done") for change in ("+(other)", "+&self (other)", "+&self (= (other) 1)")),
        *(("a row", "by-row", change, "Done") for change in ("+(other)", *(("+&self (other)", "+&self (= (other) 1)") if not acts else ()))),
        ("a row", "by-row", "-&self (tag Tagged)", ""),
        ("an equation", "by-equation", "-&self " + SAID_EQUATION, "Done" if acts else ""),
        ("a ground equation", "by-equation", "-&self " + SAID_KIND, "Done" if acts else ""))
}
TYPES = """(: item Kind)
(: item Sort)
(= (without $t) (let $_ (if (== $t Kind) (remove-atom &self (: item Sort)) ()) $t))
"""


# What these ask for is read at once, and all that each pattern alone could meet counts.  So an answer
# of one that did something can fall although nothing that it has found has changed.
ACT_THEMSELVES = ("a join that adds elsewhere", "it takes what has led it", "it takes both", "a saturation",
                  "a transaction that adds, folded")
AT_ONCE = ACT_THEMSELVES + (
    "a match within a function", "a join, a function of each", "a join, a function of each, by a function",
    "a list, and a match for each", "rights, and it gives one", "a transform", "a transform of two spaces",
    "a transform, none together", "a transform, all together",
    "a pattern put together", "a join in the head of another", "a join, unified")


# What a pattern finds, and the changes of others that leave that and that spoil it.  None of its
# own firing's does, but for the atom that it is to take.
PATTERNS = {
    "nobody there": ("(absent (grant 9))", "", ["+&s (grant 10)", "-&s (grant 7)", "+&s (grant 9) -&s (grant 9)"],
                     ["+&s (grant 9)"]),
    "nobody barred": ("(absent (, (grant $x) (barred $x)))", "", ["+&s (barred 9)", "-&s (grant 7)"], ["+&s (barred 7)"]),
    "all of them": ("(collect (grant $x) $g)", "((grant 7) (grant 8))", ["+&s (barred 7)", "+&s (row 4)"],
                    ["+&s (grant 9)", "-&s (grant 7)", "+&s (grant 7)", "-&s (grant 7) +&s (grant 9)"]),
    "all that have a name": ("(collect (, (grant $x) (name $x $n)) $g)", "(, (grant 7) (name 7 ann))",
                             ["+&s (name 9 cy)", "+&s (grant 9)"], ["+&s (name 8 ben)", "-&s (grant 7)", "-&s (name 7 ann)"]),
    "the only one": ("(unique (lamp $g))", "on", ["+&s (grant 9)", "-&s (grant 7)"], ["+&s (lamp off)", "-&s (lamp on)"]),
    "nobody where nothing was yet": ("(absent &late (grant $x))", "", ["+&late (other)", "+&s (grant 9)"], ["+&late (grant 9)"]),
    "all of a space where nothing was yet": ("(collect (read &late (grant $x)) $g)", "()",
                                             ["+&late (other)", "+&late (grant 9) -&late (grant 9)"], ["+&late (grant 9)"]),
    "one that is there": ("(read (lamp $g))", "on", ["+&s (lamp off)", "+&s (lamp on)", "-&s (grant 7)"],
                          ["-&s (lamp on)", "-&s (lamp on) +&s (lamp off)"]),
}
# Of two that are alike either will do.  HE takes one of them away, and PeTTa both.
TWINS = {"petta": ("1", "found a"), "he": ("1 2", "found a found a")}
TAKES = {
    "one to take, another comes": ("(take (lamp $g))", "+&s (lamp off)", "found on"),
    "one to take, one like it comes": ("(take (lamp $g))", "+&s (lamp on)", "found on"),
    "one to take, it goes": ("(take (lamp $g))", "-&s (lamp on)", ""),
}
PATTERN_ROWS = "!(bind! &late (new-space))\n" + "\n".join(f"!(add-atom &s ({row}))" for row in
                         ("row 3", "grant 7", "grant 8", "name 7 ann", "lamp on", "twin a", "twin a")) + "\n"


def fire(sources):
    return f"(collapse (transform &s {sources}))"


def altered(text):
    """"-(p)" or "+&s (p)": (p) goes from &log, or comes to &s; "-(p) +(q)": one after another.
    Another TEXT says itself what is done."""
    if text[:1] not in ("+", "-"):
        return f"(let $_ {text} True)"
    done = "True"
    for one in reversed(re.split(r" (?=[+-][(&])", text)):
        space, _, atom = one[1:].partition(" ") if one[1] == "&" else ("&log", "", one[1:])
        done = f"(let $_ ({'add' if one[0] == '+' else 'remove'}-atom {space} {atom}) {done})"
    return done


def followed(question, change):
    """QUESTION and another that has two answers; what follows the firing of the first does CHANGE."""
    return f"(= (after $y) (let True {altered(change)} $y))\n", \
        fire(f"(, (row 3) (let $g {question}) (let $y (superpose (1 2)))) (after $y)")


def of_its_own(question, change):
    """A later question of the same firing does CHANGE."""
    return fire(f"(, (row 3) (let $g {question}) (let True {altered(change)})) (found $g)")


def both(name, holds, within, question, finds, change, stands):
    """The two cases of CHANGE, which leaves the answer of QUESTION, or not."""
    after, work = followed(question, change)
    yield f"{name}, one fires, and then {change}", holds + after, within.format(work=work), "1 2" if stands else "1"
    yield f"{name}, and then {change}", holds, within.format(work=of_its_own(question, change)), ["found", *finds.split()]


def cases(lang, kinds=KINDS_OF_SPACE):
    """The name of each case, what it defines, what it asks, and its answers."""
    states, within = CLOCKS[lang]
    for question, change, wanted in FOLLOWED:
        yield f"{question}, and then {change}", CHAIN + ALLOWED.replace("CHANGE", change), \
            fire(f"(let True {question}) (follow $x)"), wanted
    for name, (sources, wanted) in OWNED.items():
        yield name, OWNERS, fire(sources), wanted
    for name, (sources, wanted) in {**READ, **BRANCHES, **({**MADE, **TRANSACTIONS} if lang == "petta" else {})}.items():
        yield name, states + STORES + (LATER if name in MADE else ""), within.format(work=fire(sources)), wanted
    for name, (sources, wanted) in (NAMES if lang == "petta" else {}).items():
        yield name, states + STORES + ITS_NAMES, within.format(work=fire(sources)), wanted
    for name, (work, change, wanted) in (KEPT if lang == "petta" else {}).items():
        yield name, states + STORES + JOINED + TABLED + followed("", change)[0], within.format(work=work), wanted
    for name, (one, row, wanted) in CROWDS.items():
        yield name, states + STORES, within.format(work=CROWD.replace("ONE", one).replace("ROW", row)), \
            wanted if isinstance(wanted, str) else wanted[lang]
    for name, (rows, wanted) in (ALIKE if lang == "petta" else {}).items():
        yield name, rows, fire("(let $y (match &rows $p $p)) (one-less $y)"), wanted
    for name, (question, change, finds, stands) in {**ELSEWHERE, **(TYPED_ELSEWHERE if lang == "he" else {})}.items():
        yield from both(name, RULES, "{work}", question, finds, change, stands)
    for name, (question, finds, own, falls, stands) in {**BOTH, **(PETTA if lang == "petta" else HE)}.items():
        its, holds = f"(then {question} {own})", states + STORES + JOINED
        for change in falls + stands:
            # One that has done something is not asked again, and one that has not still finds this.
            if change in falls or name not in AT_ONCE:
                yield from both(f"joined: {name}: {its}", holds, within, its, finds, change.strip("*"), change not in falls)
            if change in stands and change[0] != "*" and name not in ACT_THEMSELVES:
                yield from both(f"joined: {name}: {question}", holds, within, question, finds, change, True)
    for name, (question, finds, stands, falls) in {**ITSELF, **ITSELF_IN[lang]}.items():
        holds = states + HOLDS + ITS_ROWS + "".join(text for word, text in NEEDS.items() if word in question)
        for change in (*stands, *falls):
            yield from both(f"itself: {name}", holds, within, question, finds, change, change in stands)
    for kind in kinds:
        for name, (question, finds, stands, falls) in IN_A_KIND.items():
            holds = states + STORES + "".join(
                f"!({row})\n" for row in (f"bind! &kind (new-space {kind})", *(f"add-atom &kind (grant {n})" for n in (7, 8))))
            for change in (*stands, *falls):
                yield from both(f"itself: in a {kind}, {name}", holds, within, question, finds, change, change in stands)
    for name, (turns, others, wanted) in BETWEEN.items():
        yield f"itself: {name}", states + HOLDS + turns, \
            within.format(work=fire(f"(, (row 3) (let $y (turns)) (let True (if (== $y 1) {altered(others)} True))) $y")), \
            wanted if isinstance(wanted, str) else wanted[lang]
    for name, (pattern, finds, stands, falls) in PATTERNS.items():
        for change in (*stands, *falls):
            after, asks = followed("", change)
            yield f"pattern: {name}, one fires, and then {change}", PATTERN_ROWS + after, \
                asks.replace("(let $g )", pattern), "1 2" if change in stands else "1"
            yield f"pattern: {name}, and then {change}", PATTERN_ROWS, \
                fire(f"(, (row 3) {pattern} (let True {altered(change)})) (found {'$g' if '$g' in pattern else ''})"), \
                ["found", *re.sub("[()]", " ", finds).split()]
    after, asks = followed("", "-&s (twin a)")
    yield "pattern: one of two alike, one fires, and then one goes", PATTERN_ROWS + after, \
        asks.replace("(let $g )", "(read (twin $g))"), TWINS[lang][0]
    yield "pattern: one of two alike, and then one goes", PATTERN_ROWS, \
        fire(f"(, (row 3) (read (twin $g)) (let True {altered('-&s (twin a)')})) (found $g)"), TWINS[lang][1]
    for name, (pattern, change, wanted) in TAKES.items():
        yield f"pattern: {name}", PATTERN_ROWS, \
            fire(f"(, (row 3) {pattern} (let True {altered(change)})) (found $g)"), wanted
    yield "pattern: a question sees what is to be taken", PATTERN_ROWS, \
        fire("(, (row 3) (take (lamp $h)) (let $g (collapse (match &s (lamp $l) $l)))) (found $g)"), "found on"
    # What a pattern asks after a question it asks of what that has left.
    yield "pattern: nobody there any more", PATTERN_ROWS, \
        fire(f"(, (row 3) (let True {altered('+&s (grant 9)')}) (absent (grant 9))) yes"), ""
    yield "pattern: nobody there again", PATTERN_ROWS, \
        fire(f"(, (row 3) (absent (grant 9)) (let True {altered('+&s (grant 9)')}) (let True {altered('-&s (grant 9)')}) (absent (grant 9))) yes"), "yes"
    # Whoever comes first enters himself, and the other finds him there.
    yield "pattern: one of two enters", PATTERN_ROWS, \
        fire("(, (let $who (superpose (ann ben))) (absent (leader $x)) (let $_ (add-atom &s (leader $who)))) $who"), "ann"
    for write in WRITES:
        yield f"itself: twice {write}", states + HOLDS + "!(bind! &kinds (new-space set))\n", \
            within.format(work=fire(f"(, (row 3) (let $_ {write}) (let $_ {write})) yes")), "yes"
    for question in READERS:
        yield f"others write, and {question}", states + STORES + BUSY.replace("QUESTION", question), "(saw-all)", "120"
    looks, acts = ONLY[lang]
    for operation, did in [(o, False) for o in LOOKS + looks] + [(o, True) for o in ACTS + acts]:
        yield f"{'it did' if did else 'it saw'} {operation}", \
            states + KINDS + f"(= (asked) (let $_ {operation} (limit)))\n" + followed("", "(lift)")[0], \
            within.format(work=followed("(asked)", "(lift)")[1]), "1 2" if did else "1"
    for operation in LOOKS + looks:
        yield f"asked again, it saw {operation}", \
            states + KINDS + f"(= (asked) (let $_ {operation} (limit)))\n" + followed("", "+&self (= (else) 1)")[0], \
            within.format(work=followed("(asked)", "(lift)")[1]), "1 2"
    for operation in ACTS + acts + WOULD["both"] + WOULD[lang]:
        yield f"asked again, it would {operation}", \
            states + KINDS + AGAIN.replace("NAMED", NAMED[lang]).replace("WOULD", operation), \
            within.format(work="(let $_ (change-state! named 5) (tried))" if lang == "petta" else "(tried)"), "as-it-was 1"
    for sources, wanted in COMPUTED[lang]:
        setup = FOUND.replace("FIRST", wanted)
        if lang == "he" and sources.startswith("(let $x ((name-of)"):
            answers = RemovalAnswers("a b", wanted)
            yield f"found: distinct variables in {sources}", setup, fire(sources), answers
            # A local variable of hushed is fresh even when the stored
            # equation spells its parameter the same way.
            fresh = setup.replace("(whispered $x)", "(whispered $y)")
            yield f"found: private variable in {sources}", fresh, fire(sources), answers
            # Remove the actual equation to exercise the stale answer.
            setup = setup.replace("(whispered $x)", "(whispered 1)").replace("(whispered $y)", "(whispered 1)")
            wanted = RemovalAnswers(wanted, wanted)
        yield f"found: {sources}", setup, fire(sources), wanted
    for name, (question, acts, change, wanted) in (SAID if lang == "he" else {}).items():
        if acts:
            question = f"(let $did (add-atom &log (asked)) {question})"
        setup = SAID_BY.replace(SAID_EQUATION, SAID_KIND) if change.endswith(SAID_KIND) else SAID_BY
        after, work = followed(question, change)
        answers = "1 2" if wanted else "1"
        if change.endswith((SAID_EQUATION, SAID_KIND)):
            # The variable in after is local. Only the ground equation is
            # identical to the request in both profiles.
            answers = RemovalAnswers("1 2" if change.endswith(SAID_EQUATION) else answers, answers)
        yield name, setup + after, work, answers
    yield "a type goes", TYPES, fire("(let $t (get-type item)) (without $t)"), "Kind"


def goes(lang, way, name, wanted):
    """Whether the case NAME goes this WAY."""
    joined, itself, kept = (name.startswith(one) for one in ("joined:", ("itself:", "pattern:"), "kept:"))
    if "default profile" in way:
        # There a table's answers stand as long as the program does.
        return isinstance(wanted, RemovalAnswers) or (kept and "= (counted-from" in name)
    if way in ("by the reference evaluation", "without the libraries"):
        return lang == "he" and (joined or itself)
    # What a file does as it is loaded cannot be a part of a transaction yet.
    if lang == "petta" and "a file that asks" in name and way in ("in a transaction", "as a step"):
        return False
    if way == "in a transaction":
        return lang == "petta" and itself
    # HE has no transactions of the program's own, and PeTTa's branches beside others no kept work.
    if way == "as a step" if lang == "he" else way == "beside others" and re.search("[(]work[-:]", name):
        return False
    if joined or itself:
        return way in ("by itself", "as a step", "beside others")
    return way in ("with several workers", "beside others") or not name.startswith("others write")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", default="", help="cases whose name holds this")
    parser.add_argument("--pathmap", action="store_true", help="Include the PathMap backend")
    options = parser.parse_args()
    binary = str(options.binary.resolve())
    kinds = KINDS_OF_SPACE + ("pathmap",) * options.pathmap
    folder = tempfile.TemporaryDirectory()
    for name, text in FILES.items():
        Path(folder.name, name).write_text(text)

    def run(case):
        lang, way, (name, setup, work, wanted) = case
        asks, workers, setting = WAYS[way]
        default_profile = "default profile" in way
        if isinstance(wanted, RemovalAnswers):
            wanted = wanted.he if default_profile else wanted.extended
        profile = [] if default_profile else ["--profile", "extended"]
        case_setup = setup.replace("!(bind! &set (new-space set))\n", "") if default_profile else setup
        pile = "" if default_profile else "!(bind! &pile (new-space stack))\n"
        environment = {k: v for k, v in os.environ.items() if k != "CETTA_TRANSACTION_STEPS"}
        if setting:
            environment.update([setting.split("=")])
        done = subprocess.run([binary, "--lang", lang, *profile, "--num-threads", str(workers),
                               "-e", FRAME.format(setup=case_setup, work=work, pile=pile,
                                                  libraries="" if way == "without the libraries" else LIBRARIES) + asks],
                              env=environment, cwd=folder.name, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=60)
        said = [line.strip("[]") for line in done.stdout.splitlines()]
        found = [re.sub(r"^\(answers \(*(.*?)\)*\)$", r"\1", line) for line in said if line.startswith("(answers")]
        flat = re.sub(r"[()]", "", found[0]).split() if found else None
        # A list: in whatever order.
        right = flat is not None and sorted(flat) == sorted(wanted) if isinstance(wanted, list) else \
            flat == re.sub(r"[()]", "", wanted).split()
        # (said: what a question must not have done that is asked again)
        if done.returncode == 0 and right and not (name.startswith("asked again") and "said" in said):
            return None
        return f"FAIL: {lang}, {way}: {name}: wanted {wanted or 'nothing'}, found {found} ({done.returncode})" + \
            ("" if found else "\n" + done.stdout[-600:])

    jobs = [(lang, way, case) for lang in ("petta", "he") for case in cases(lang, kinds) if options.only in case[0]
            for way in WAYS if goes(lang, way, case[0], case[3])]
    with ThreadPoolExecutor(options.jobs) as pool:
        failures = list(filter(None, pool.map(run, jobs)))
    assert not failures, "\n".join(failures[:int(os.environ.get("SHOW", 6))]) + f"\n{len(failures)} of {len(jobs)} runs"
    print(f"PASS: an answer stands while its question would be answered the same, or has happened, in {len(jobs)} runs")


if __name__ == "__main__":
    main()
