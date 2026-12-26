#!/usr/bin/env python3
"""A value is never evaluated again: where one stands in a text that runs, it
stands there as a constant, whatever it spells.

Usage: check_petta_values_are_constants.py CETTA_BINARY [--every] [--all]
                        [--only WORD] [--place PLACE] [--route ROUTE]

A value can spell a call: (cons f (1)) is the list (f 1), and a stored atom
(f 1) that a match reads is data.  Every form below gets such a value for $v,
once with the name of a function at its head (or inside it) and once with a
name that nothing defines.  The two answers must be the same but for that
name, and what they added to the space with them.  A call that is written
beside the value is evaluated in both.

A value comes in two ways, made by cons and read from the space: a list that
cons made has cells, which some paths do not take at all, and an atom that
was stored has none.

A form stands in a function's body, in a directive, inside a transaction, in
a case arm, in the body of a map and of a fold, in a branch of a hyperpose, in
a lambda, inside catch and in a collection that is only counted, and with the
call of a function that answers the value in place of $v.  Each form is asked
in each of these places with some of the values, or with every value (--every),
on the routes of check_petta_evaluation_routes.py.

What runs a value as a text by its meaning, eval and reduce, is not asked.
"""
import argparse
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_petta_evaluation_routes import LIMIT, ROUTES  # noqa: E402

# The functions the values name, and those the forms call.
PRELUDE = """
(= (one $n) (got $n))
(= (several $n) (superpose (a (b b))))
(= (none $n) (empty))
(= (longer $n) (a b c))
(= (none-at-all) (a b))
(= (plain $x) (kept $x))
(= (same $x) $x)
(= (both $x $y) (pair $x $y))
(= (joined $x $y) (append $x $y))
(= (apart ($x $y)) (two $x $y))
(= (apart $x) (whole $x))
(= (rest (cons $x $y)) $y)
(= (apply $f $x) ($f $x))
(= (turn $n $x) (if (== $n 0) $x (turn (- $n 1) $x)))
(= (define $f) (add-atom &self (= ($f $x $y) (pair $x $y))))
(= (taken $n) (match &self (stored $n $x) $x))
(= (part-of (part $x)) (match &self (item $m) $x))
(= (beside $x) (match &self (item $m) (pair $x $m)))
(= (each-of $l) (let $x (superpose $l) $x))
(= (keep-each $l) (let $x (superpose $l) (add-atom &self (took $x))))
(= (tick $x $a) (+ $a 1))
(= (here) &self)
; What was added since the last question, which is taken out again.
(= (added) (let $l (msort (collapse (match &self (took $t) $t)))
             (let $gone (collapse (match &self (took $t) (remove-atom &self (took $t)))) $l)))
(item 1)
(item 2)
"""

# A value: the text that makes it, and the name in it that is a function.
VALUES = [
    ("(cons one (1))", "one"),
    ("(cons several (1))", "several"),
    ("(cons none (1))", "none"),
    ("(cons longer (1))", "longer"),
    ("(cons none-at-all ())", "none-at-all"),
    ("(cons + (1 1))", "+"),
    ("(cons append ((1) (2)))", "append"),
    ("(cons if (True 1 2))", "if"),
    ("(cons superpose ((1 2)))", "superpose"),
    ("(cons k (cons (cons one (1)) ()))", "one"),
    ("(cons k (cons (cons + (1 1)) (2)))", "+"),
]

# The same as stored atoms, and what only a stored atom can be: a call with
# an effect, a form with a variable of its own.
STORED = [
    ("(one 1)", "one"),
    ("(several 1)", "several"),
    ("(none 1)", "none"),
    ("(longer 1)", "longer"),
    ("(none-at-all)", "none-at-all"),
    ("(+ 1 1)", "+"),
    ("(append (1) (2))", "append"),
    ("(if True 1 2)", "if"),
    ("(superpose (1 2))", "superpose"),
    ("(k (one 1))", "one"),
    ("(k (+ 1 1) 2)", "+"),
    ("(add-atom &self (took 1))", "add-atom"),
    ("(let $own 1 $own)", "let"),
    ("(match &self (item $own) $own)", "match"),
]

# What is done with the value $v.  (plain $v), (one 7) and the like are calls.
FORMS = """
$v
(plain $v)
(same $v)
(both $v (one 7))
(foo $v (one 7))
(foo ($v 1) (one 7))
(joined $v (3))
(append (one 7) $v)
(apart $v)
(rest $v)
(apply plain $v)
(apply same $v)
(turn 3 $v)
(let $w $v (both $w (one 7)))
(let ($a $b) $v (both $b $a))
(let ($a $b) ($v 1) (both $a (one $b)))
(let* (($w $v) ($x (one 7))) (both $w $x))
(let $w (one 7) (both $v $w))
(chain (one 7) $w (both $v $w))
(if (== 1 1) $v no)
(if (== 1 1) (both $v (one 7)) no)
(if (== $v $v) (both $v (one 7)) no)
(case 1 ((1 $v) ($w no)))
(case 1 ((1 (both $v (one 7))) ($w no)))
(case 2 ((1 no) ($w (both $v (one $w)))))
(case $v ((($a $b $c) (three $a $b $c)) ($w (whole $w))))
(case ($v 1) ((($v 1) (both $v (one 7))) ($w no)))
(progn (one 7) $v)
(progn (one 7) (both $v (one 7)))
(prog1 $v (one 7))
(once (both $v (one 7)))
(collapse (both $v (one 7)))
(collapse (superpose ($v (one 7))))
(superpose ((both $v (one 7))))
(map-atom (1 2) $m (both $v (one $m)))
(map-atom ($v 2) $m (both $m (one 7)))
(map-atom $v $m (both $m (one 7)))
(map-atom ($v 2) plain)
(filter-atom ($v 2) $m (== (same $m) $m))
(filter-atom (1 2) $m (== (both $v (one $m)) (both $v (one 2))))
(foldl-atom (1 2) () $a $m (cons (both $v (one $m)) $a))
(foldl-atom ($v 2) () $a $m (cons (both $m (one 7)) $a))
(foldl-atom ($v 2) () both)
(foldall both (both $v (one 7)) 0)
(forall (both $v (one 7)) same)
(maplist plain ($v 2))
(foldl both ($v 2) 0)
((|-> ($q) (both $v (one $q))) 1)
((|-> ($q) (both $q (one 7))) $v)
((|-> ($q) (case $q ((1 (both $v (one $q)))))) 1)
(let $f (both $v) ($f (one 7)))
(let $f (|-> ($q) (both $v (one $q))) (map-atom (1 2) $f))
(match &self (item $m) (both $v (one $m)))
(match &self (, (item $m) (item $m)) (both $v (one $m)))
(match &self (item $m) (let $w (one $m) (both $v $w)))
(transaction (both $v (one 7)))
(transaction (case 1 ((1 (both $v (one 7))))))
(with_mutex m (both $v (one 7)))
(collapse (hyperpose ((both $v (one 7)) (both $v (one 7)))))
(collapse (hyperpose ((case 1 ((1 (both $v (one 7))))))))
(catch (both $v (one 7)))
(quote $v)
(index-atom ($v 1) 0)
(car-atom ($v 1))
(cdr-atom (1 $v))
(cdr-atom $v)
(last (1 $v))
(reverse (1 $v))
(cons $v (3))
(cons-atom 3 $v)
(union-atom ($v) ($v))
(unique-atom ($v $v))
(intersection-atom ($v 1) ($v))
(subtraction-atom ($v 1) (1))
(exclude-item 1 ($v 1))
(is-member $v (1 $v))
(second-from-pair (1 $v))
(size-atom $v)
(length ($v 1))
(let $w $v (size-atom $w))
(let $w (cdr-atom $v) (size-atom $w))
(let $w (cdr-atom (1 $v)) (both $w (length $w)))
(let $w (cons 3 $v) (length $w))
(let $w (append $v $v) (size-atom $w))
(let $w (map-atom $v $m (both $m 1)) (length $w))
(let $w (collapse (same $v)) (length $w))
(let $w (collapse (superpose $v)) (length $w))
(let $w (turn 3 $v) (size-atom $w))
(if (== (collapse (same $v)) ()) none some)
(let $s (new-state $v) (both (get-state $s) (one 7)))
(let* (($s (new-space)) ($_ (add-atom $s (u $v)))) (match $s (u $m) (both $m (one 7))))
(let* (($s (new-space)) ($_ (add-atom $s (u $v)))) (match $s (u $v) (both $v (one 7))))
(let $_ (define new-NUMBER) (new-NUMBER $v (one 7)))
(let $_ (define new-NUMBER) (case 1 ((1 (new-NUMBER $v (one 7))))))
(let $_ (define new-NUMBER) (map-atom (1 2) $m (new-NUMBER $v (one $m))))
(let $p (cons both (cons $v (cons 7 ($o)))) (let $_ (callPredicate (Predicate $p)) $o))
(let $_ (translatePredicate (both $v (one 7) $o)) $o)
(union (superpose ((both $v (one 7)))) (superpose ($v)))
(unique (superpose ($v $v (one 7))))
(union $v (one 7))
(switch 1 ((1 (both $v (one 7))) ($w no)))
(switch $v (((k $a) (both $a (one 7))) ($w (both $w (one 7)))))
(if-equal 1 1 (both $v (one 7)) no)
(superpose $v)
(superpose ($v (one 7)))
(unique $v)
(alpha-unique (superpose ($v $v)))
(intersection (superpose ($v 1)) (superpose ($v 2)))
(subtraction (superpose ($v 1)) (superpose (1)))
(foldall tick $v 0)
(foldall both (superpose ($v 1)) 0)
(forall $v same)
(append (cons $v ()) (one 7))
(append $v $rest)
(cons $v $v)
(cons (one 7) (cons $v ()))
(decons $v)
(decons-atom $v)
(let (cons $h $t) $v (both $t $h))
(msort (cons $v (1)))
(sort-atom ($v 1))
(foldl-atom (1 2) 0 $a $m (if (== $m $v) 1 $a))
(foldl-atom (1 2) 0 $a $m (if (== $m 1) $v $a))
(foldl-atom (1 2) (0 0) ($a $b) $m (if (== $m 1) ($a $b) ($v $m)))
(foldl-atom $v 0 $a $m (tick $m $a))
(id $v)
(call $v)
(repr $v)
(== $v (1 2))
(== (one 7) $v)
(== ($v 1) ($v 1))
(is-var $v)
(is-expr $v)
(if $v yes no)
(if (is-member $v (1 $v)) $v no)
(match &self (item $m) $v)
(match &self (item $m) (let $w $v (both $w $m)))
(match &self (item $m) (let* (($w $v) ($u 1)) (both $w $u)))
(match &self (item $m) (if (== $m 1) $v no))
(match &self (item $m) (if (== $m $v) yes no))
(match &self (item $m) (if $v yes $m))
(match &self (item $m) (case $m ((1 $v))))
(match &self (item $m) (case $v ((($a 1) $a) ($o no))))
(match &self (item $m) (match &self (item $n) $v))
(match &self (item $m) (match &self (took $v) $m))
(match &self (item $m) (add-atom &self (took $v)))
(match &self (item $m) (progn (add-atom &self (took $m)) $v))
(match (here) (item $m) (both $v $m))
(match $v (item $m) $m)
(let $w (superpose $v) (both $w 1))
(let $w (superpose ($v 2)) $w)
(let $w (superpose (1 2)) $v)
(let $w (superpose ($v 2)) (add-atom &self (took $w)))
(let $w (superpose (1 2)) (match &self (item $w) $v))
(let $w (superpose ($v 1)) (match &self (item $w) $w))
(part-of (part $v))
(beside $v)
(each-of $v)
(each-of ($v 2))
(keep-each $v)
(keep-each ($v 2))
(once (match &self (item $m) $v))
(size-atom (collapse (match &self (item $m) $v)))
(size-atom (collapse (part-of (part $v))))
(foldall tick (match &self (item $m) $v) 0)
(foldall tick (match &self (item $m) (add-atom &self (took $v))) 0)
(let $l (collapse (match &self (item $m) $v)) (each-of $l))
(let $l (collapse (match &self (item $m) $m)) (collapse (let $x (superpose $l) $v)))
(add-atom &self (took $v))
(let $_ (add-atom &self (took $v)) (match &self (took $w) (both $w 1)))
(let $_ (add-atom &self (took $v)) (remove-atom &self (took $v)))
""".strip().splitlines()

# What only the extended profile offers.
EXTENDED = """
(with-space-snapshot $s &self (both $v (one 7)))
(with-space-snapshot $s &self (match $s (item $m) (both $v (one $m))))
(collect (both $v (one 7)))
(select 1 (both $v (one 7)))
(match &self (| (item $m) (item $m)) (both $v (one $m)))
(unify (1 $v) (1 $w) (both $w (one 7)) no)
(eval-in-space &self (both $v (one 7)))
(eq:same $v $v)
""".strip().splitlines()

# Where the form stands.  A form's own transaction or hyperpose stays inside.
PLACES = {
    "function": None,
    "directive": "(let $v VALUE FORM)",
    "transaction": "(transaction (let $v VALUE FORM))",
    "arm": "(let $v VALUE (case (one 1) (((got $z) FORM) ($z no))))",
    "map": "(let $v VALUE (map-atom (8) $z FORM))",
    "fold": "(let $v VALUE (foldl-atom (8) 0 $y $z FORM))",
    "branch": "(let $v VALUE (collapse (hyperpose (FORM))))",
    "lambda": "((|-> ($v) FORM) VALUE)",
    "nested": "(transaction (let $v VALUE (case 1 ((1 FORM)))))",
    "catch": "(let $v VALUE (catch FORM))",
    "counted": "(let $v VALUE (size-atom (collapse FORM)))",
    "handed": None,
}
UNDEFINED = "nothing-defines-this"

# How many questions one program asks, and how many values a form gets in each
# place: another one in each, so that it meets all of them.
TOGETHER = 4000
SOME = 2


def spelled_with(text, name, used):
    """TEXT with USED for the first NAME that stands in it as a word"""
    return re.sub(r"(?<=[( ])" + re.escape(name) + r"(?=[ )])", used, text, count=1)


def facts():
    """the stored values, each under its number, with its name and without"""
    return "".join(f"(stored {2 * index + used} {spelled_with(text, name, [name, UNDEFINED][used])})\n"
                   for index, (text, name) in enumerate(STORED) for used in (0, 1))


def values():
    """(value as it is shown, name, text that makes it with the name, text that makes it without)"""
    for text, name in VALUES:
        yield text, name, text, spelled_with(text, name, UNDEFINED)
    for index, (text, name) in enumerate(STORED):
        yield "stored " + text, name, f"(taken {2 * index})", f"(taken {2 * index + 1})"


def questions(forms, only, where, every):
    """(form, place, value, name, definitions, question) for each"""
    number = 0
    known = list(values())
    for turn, form in enumerate(forms):
        if only and only not in form:
            continue
        for shift, (place, text) in enumerate(PLACES.items()):
            if where and place != where:
                continue
            some = known if every else [known[(turn + shift + step * len(known) // SOME) % len(known)] for step in range(SOME)]
            for value, name, *both in some:
                for written in both:
                    number += 1
                    body = form.replace("NUMBER", str(number))
                    if place == "function":
                        yield form, place, value, name, f"(= (ask-{number} $v) {body})", f"(ask-{number} {written})"
                    elif place == "handed":
                        yield form, place, value, name, f"(= (made-{number}) {written})", body.replace("$v", f"(made-{number})")
                    else:
                        yield form, place, value, name, None, text.replace("FORM", body).replace("VALUE", written)


def run(cetta, profile, program, route):
    settings = {k: v for k, v in os.environ.items() if not k.startswith("CETTA_")}
    settings.update(ROUTES[route])
    path = os.path.join(os.environ.get("TMPDIR", "/tmp"), f"petta-values-{os.getpid()}.metta")
    with open(path, "w") as out:
        out.write(program)
    try:
        done = subprocess.run([cetta, "--lang", "petta", *profile, path], capture_output=True, text=True,
                              timeout=LIMIT, env=settings)
    finally:
        os.unlink(path)
    return done.returncode, done.stdout.splitlines(), done.stderr.strip()


def renamed(line, name):
    """the answer with the undefined name read as NAME, its variables numbered as they come"""
    names = {}
    line = re.sub(r"\bmade-\d+", "made", line.replace(UNDEFINED, name))
    return re.sub(r"\$[^\s()\"]+", lambda m: names.setdefault(m.group(0), f"$v{len(names)}"), line)


def check(cetta, profile, forms, routes, options):
    everything = list(questions(forms, options.only, options.place, options.every))
    wrong = 0
    label = " ".join(profile[1:]) or "plain"
    for route, start in ((r, s) for r in routes for s in range(0, len(everything), TOGETHER)):
        asked = everything[start:start + TOGETHER]
        program = PRELUDE + facts() + "".join(f"{d}\n" for _, _, _, _, d, _ in asked if d) + "".join(
            f"!(let $answers (collapse (catch {q})) ($answers (added)))\n" for *_, q in asked)
        code, lines, errors = run(cetta, profile, program, route)
        if code or len(lines) != len(asked):
            print(f"FAIL {label}, {route}: exit {code}, {len(lines)} answers for {len(asked)} questions: {errors[:300]}")
            wrong += 1
            continue
        for index in range(0, len(asked), 2):
            form, place, value, name, _, question = asked[index]
            spelled, plain = renamed(lines[index], name), renamed(lines[index + 1], name)
            if spelled != plain:
                wrong += 1
                if wrong <= 12 or options.all:
                    print(f"FAIL {label}, {route}, {place}: $v = {value}\n  {form}\n  answers   {spelled}\n  should be {plain}")
    print(f"{'PASS' if not wrong else 'FAIL'} {label}: {len(everything) // 2} questions on {len(routes)} routes, {wrong} wrong")
    return wrong


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cetta")
    parser.add_argument("--all", action="store_true", help="print every wrong answer")
    parser.add_argument("--place", default="", help="only this place")
    parser.add_argument("--every", action="store_true", help="every form in every place with every value")
    parser.add_argument("--only", default="", help="only forms that contain this text")
    parser.add_argument("--route", default="", help="only this route")
    options = parser.parse_args()
    routes = [options.route] if options.route else list(ROUTES)
    wrong = check(options.cetta, [], FORMS, routes, options)
    wrong += check(options.cetta, ["--profile", "extended"], EXTENDED, routes, options)
    sys.exit(1 if wrong else 0)


if __name__ == "__main__":
    main()
