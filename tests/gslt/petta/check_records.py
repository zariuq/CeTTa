#!/usr/bin/env python3
"""Functions over terms on the processor, with PeTTa itself as the judge.

    check_records.py CETTA [COUNT [SEED]]

lib/gslt_registers.metta makes a kernel of the equations of a function, by the definitions
langdef/basis/Registers.module, Division.module and Records.module. Each random program here
is one to three functions that call each other. A function has one to four equations over
lists with two or three constructors, with patterns inside of patterns, and some that hold
together with another one; it takes lists apart, counts with what is in them and puts new
ones together. The arguments are lists of numbers,
names, truth values, numbers with a point, numbers of more than 62 bits, texts, other
expressions and unknowns. Every call has to come to the same, all its answers or its error,
whether PeTTa runs the program or (registers:native f n) has put it on the processor.
"""
import os
import random
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
FIXED = [
    ("len", 2, "(= (len Nil $n) $n) (= (len (Cons $x $t) $n) (len $t (+ $n 1)))", ["Nil 0", "(Cons a (Cons 2 Nil)) 5", "foo 1", "(Cons a b) 1", "(Cons a) 1", "(Cons $q Nil) 0"]),
    ("sum", 1, "(= (sum Nil) 0) (= (sum (Cons $x $t)) (+ $x (sum $t)))", ["(Cons 1 (Cons 2 Nil))", "(Cons 1.5 (Cons 2 Nil))", "(Cons a Nil)", "(Cons 4611686018427387904 (Cons 4611686018427387904 Nil))"]),
    ("weight", 1, "(= (weight (Leaf $n)) $n) (= (weight (Node $l $r)) (+ (weight $l) (weight $r)))", ["(Node (Leaf 1) (Node (Leaf 2) (Leaf 3)))", "(Node (Leaf 1) Tip)", "(Node (Leaf) (Leaf 5))", "(Node (Leaf 1 2) (Leaf 5))"]),
    ("last", 1, "(= (last (Cons $x Nil)) $x) (= (last (Cons $x (Cons $y $t))) (last (Cons $y $t)))", ["(Cons 1 (Cons (a b) Nil))", "(Cons 1.5 Nil)", "Nil"]),
    # a word of PeTTa, which answers beside these equations
    ("append", 2, "(= (append Nil $m) $m) (= (append (Cons $x $l) $m) (Cons $x (append $l $m)))", ["(Cons 1 Nil) (Cons 2 Nil)", "Nil Nil"]),
    ("joined", 2, "(= (joined Nil $m) $m) (= (joined (Cons $x $l) $m) (Cons $x (joined $l $m)))", ["(Cons 1 Nil) (Cons 2 Nil)", "(Cons (a 1) (Cons b Nil)) c", "(Cons 1 2) Nil"]),
    # two equations that hold together: both answer, so nothing changes hands
    ("both", 1, "(= (both Nil) 1) (= (both $x) 2)", ["Nil", "foo"]),
    # a name that stands twice in a pattern, and one with nothing behind it
    ("same", 2, "(= (same (Cons $x $t) $x) $t) (= (same Nil $y) no)", ["(Cons 1 Nil) 1", "(Cons 1 Nil) 2", "Nil 4"]),
    ("pairs", 1, "(= (pairs ((a $x) $y)) $x) (= (pairs ()) none) (= (pairs (1 2 3)) three)", ["((a 5) 6)", "()", "(1 2 3)", "((b 5) 6)", "(1 2 4)"]),
    ("truth", 2, "(= (truth True $n) $n) (= (truth False $n) (- 0 $n))", ["True 4", "False 4", "(> 2 1) 9"]),
    # the greatest number that a term's word has room for, and the next one
    ("up", 2, "(= (up Nil $n) (Got $n)) (= (up (Cons $x $t) $n) (up $t $x))", ["(Cons 4611686018427387903 Nil) 0", "(Cons 4611686018427387904 Nil) 0", "(Cons -4611686018427387904 Nil) 0"]),
    ("upto", 2, "(= (upto $n $l) (if (== $n 0) $l (upto (- $n 1) (Cons $n $l))))", ["5 Nil", "3 (Cons (a b) foo)", "0 1.5", "3000 Nil"]),
    ("range", 1, "(= (range $n) (if (== $n 0) Nil (Cons $n (range (- $n 1)))))", ["4", "0", "2000"]),
    ("rev", 2, "(= (rev Nil $a) $a) (= (rev (Cons $x $l) $a) (rev $l (Cons $x $a)))", ["(Cons 1 (Cons (a b) (Cons 1.5 Nil))) Nil", "(Cons 1 foo) Nil", "Nil (a (b c))"]),
    ("more", 1, "(= (more Nil) Nil) (= (more (Cons $x $l)) (Cons (+ $x 1) (more $l)))", ["(Cons 1 (Cons 4611686018427387903 Nil))", "(Cons 4611686018427387902 Nil)", "(Cons -4611686018427387906 Nil)", "(Cons a Nil)"]),
    # one that is there twice in what is made, five times over: 2^5 leaves, six expressions
    ("tree", 1, "(= (tree $n) (if (== $n 0) Leaf (let $t (tree (- $n 1)) (Node $t $n $t))))", ["0", "2", "5"]),
    ("pair", 2, "(= (pair $x $y) (if (== $x $y) (Same (Both $x) True) (let $z (Pair $x (+ $y 1)) (Other $z $z))))", ["1 1", "1 2", "a a"]),
    ("tuple", 1, "(= (tuple (Cons $x $l)) (1 $x $l)) (= (tuple Nil) ())", ["(Cons 5 Nil)", "Nil"]),
    # several functions: a value that comes back, a jump from one to the other, both ways of
    # leaving, and one that is read in its place
    ("total", 3, "(= (total $k $l $s) (if (== $k 0) $s (total (- $k 1) $l (+ $s (sumto $l 0))))) (= (sumto Nil $n) $n) (= (sumto (Cons $x $t) $n) (sumto $t (added $n $x))) (= (added $x $y) (+ $x $y))",
     ["3 (Cons 1 (Cons 2 Nil)) 0", "2 (Cons 1.5 Nil) 1", "2 foo 0", "0 $q 7"]),
    ("even", 1, "(= (even $n) (if (== $n 0) yes (odd (- $n 1)))) (= (odd $n) (if (== $n 0) no (even (- $n 1))))", ["0", "7", "1000", "1.0", "a"]),
    ("flat", 2, "(= (flat Nil $a) $a) (= (flat (Leaf $x) $a) (Cons $x $a)) (= (flat (Node $l $r) $a) (flat $l (flat $r $a)))", ["(Node (Leaf 1) (Node (Leaf b) (Leaf 3))) Nil", "(Node (Leaf 1) 2) Nil"]),
    ("sort", 1, "(= (sort Nil) Nil) (= (sort (Cons $x $l)) (into $x (sort $l))) (= (into $x Nil) (Cons $x Nil)) (= (into $x (Cons $y $l)) (if (<= $x $y) (Cons $x (Cons $y $l)) (Cons $y (into $x $l))))",
     ["(Cons 3 (Cons 1 (Cons 2 (Cons 1 Nil))))", "(Cons 3 (Cons 1.5 Nil))", "(Cons 3 (Cons a Nil))", "Nil"]),
    ("kept", 3, "(= (kept Nil $a $n) (if (== $n 0) $a $n)) (= (kept (Cons $x $t) $a $n) (kept $t $x (+ $n 1)))", ["Nil 7 0", "(Cons (a 1) Nil) 7 -1", "(Cons 1 Nil) 7 4611686018427387903"]),
]


def random_program(rng, name):
    """One to three functions; the first one is asked. A call hands on what is left of the list,
    or it goes to a later function, so every one of them ends."""
    names = [name, name + "g", name + "h"][:rng.choice([1, 1, 2, 3])]
    kinds = {f: [rng.choice("nnt") for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))] for f in names}
    return len(kinds[name]) + 1, " ".join(random_function(rng, f, names, kinds) for f in names), kinds[name]


def random_function(rng, name, names, all_kinds):
    kinds = all_kinds[name]
    extra = ["$" + c for c in "abc"[:len(kinds)]]
    fresh = iter("pqrsuvw")
    style = rng.choice(["tail", "tail", "stack", "build"])
    later = names[names.index(name) + 1:]

    def number(known, depth):
        r = rng.random()
        if depth == 0 or r < 0.45:
            return rng.choice(known["n"] + known["any"][:1]) if known["n"] + known["any"] and rng.random() < 0.75 else str(rng.choice([0, 1, 2, -1, 3, 7]))
        if r < 0.9: return f"({rng.choice('++-')} {number(known, depth - 1)} {number(known, depth - 1)})"
        return rng.choice([f"(max {number(known, 0)} {number(known, 0)})", f"(% {number(known, 0)} 3)", f"(* {number(known, 0)} 2)"])

    def term(known, deep=2):
        r = rng.random()
        names = known["t"] + known["any"] + known["rest"]
        if deep and r < 0.35: return f"({rng.choice(['Cons', 'Cons', 'Pair'])} {rng.choice([number(known, 1), term(known, deep - 1)])} {term(known, deep - 1)})"
        if names and r < 0.7: return rng.choice(names)
        return rng.choice(["foo", "3", "Nil", "True", number(known, 1), number(known, 1)])

    def condition(known, depth):
        r = rng.random()
        if depth and r < 0.2: return f"({rng.choice(['and', 'or'])} {condition(known, 0)} {condition(known, 0)})"
        if depth and r < 0.3: return f"(not {condition(known, 0)})"
        if (known["any"] or known["t"]) and r < 0.65: return f"(== {rng.choice(known['any'] + known['t'])} {rng.choice(['foo', '3', 'Nil', '0', 'True'])})"
        return f"({rng.choice(['==', '<', '<=', '>', '>='])} {number(known, 1)} {number(known, 1)})"

    def call(known):
        to = rng.choice(names) if known["rest"] else rng.choice(later)
        return f"({' '.join([to, *(known['rest'][:1] or ['Nil']), *(number(known, 1) if k == 'n' else term(known) for k in all_kinds[to])])})"

    def body(known, depth):
        r = rng.random()
        calls = bool(known["rest"] or later)
        if depth and r < 0.35: return f"(if {condition(known, 1)} {body(known, depth - 1)} {body(known, depth - 1)})"
        if depth and r < 0.5:
            x = "$" + next(fresh, "z")
            value, kind = (call(known), "any") if calls and rng.random() < 0.3 else (number(known, 2), "n")
            return f"(let {x} {value} {body({**known, kind: [*known[kind], x]}, depth - 1)})"
        if calls and style != "build" and r < 0.85:
            return call(known) if style == "tail" else f"({rng.choice('+-')} {number(known, 1)} {call(known)})"
        if calls and style == "build": return f"(Cons {rng.choice([number(known, 1), term(known, 1)])} {call(known)})"
        return number(known, 2) if style == "stack" or (style == "tail" and rng.random() < 0.5) else term(known)

    def equation(pattern, any_, rest):
        known = {"n": [x for x, k in zip(extra, kinds) if k == "n"], "t": [x for x, k in zip(extra, kinds) if k == "t"], "any": any_, "rest": rest}
        return f"(= ({' '.join([name, pattern, *extra])}) {body(known, 2)})"

    rows = [equation("Nil", [], [])]
    if rng.random() < 0.7: rows.append(equation("(Cons $x $l)", ["$x"], ["$l"]))
    else: rows += [equation("(Cons $x Nil)", ["$x"], []), equation("(Cons $x (Cons $y $l))", ["$x", "$y"], ["$l"])]
    if rng.random() < 0.4: rows.append(equation("(Skip $l)", [], ["$l"]))
    if rng.random() < 0.1: rows.pop(rng.randrange(len(rows)))
    if rng.random() < 0.05: rows.append(equation("$l", [], []))
    rng.shuffle(rows)
    return " ".join(rows)


def random_value(rng, deep=True):
    r = rng.random()
    if r < 0.6: return str(rng.choice([0, 1, 2, 3, -1, 5, 10, -7, 100]))
    if r < 0.75: return rng.choice(["foo", "bar", "Nil", "True"])
    if r < 0.83: return rng.choice(["4611686018427387903", "4611686018427387904", "-4611686018427387905", "9223372036854775807", "18446744073709551616"])
    if r < 0.92 or not deep: return rng.choice(["1.5", "3.0", '"text"', "(a 1)", "(Cons 1 Nil)", "()"])
    return "$q"


def random_list(rng):
    text = rng.choice(["Nil"] * 12 + ["foo", "(Cons 4)", "(Skip)", "(Cons 1 Nil 2)"])      # some with too few parts, or too many
    for _ in range(rng.choice([0, 1, 2, 3, 5])):
        text = f"(Skip {text})" if rng.random() < 0.15 else f"(Cons {random_value(rng)} {text})"
    return text


def main():
    cetta = os.path.abspath(sys.argv[1])
    count, seed = (int(a) for a in (sys.argv[2:4] + ["60", "1"][len(sys.argv[2:4]):]))
    rng = random.Random(seed)
    functions = list(FIXED)
    for i in range(count):
        arity, text, kinds = random_program(rng, f"f{i}")
        functions.append((f"f{i}", arity, text, [" ".join([random_list(rng), *(str(rng.randint(-5, 9)) if k == "n" and rng.random() < 0.95 else random_value(rng) for k in kinds)]) for _ in range(8)]))

    def said(folder, native):
        program = ["!(import! &self (library gslt_registers))"]
        for i, (name, arity, text, inputs) in enumerate(functions):
            program.append(text.replace(") (= (", ")\n(= ("))
            if native: program.append(f"!(println! (native {i} (registers:native {name} {arity})))")
            program += [f"!(println! (said {i} (collapse (catch ({name} {values})))))" for values in inputs]
        path = os.path.join(folder, "native.metta" if native else "plain.metta")
        with open(path, "w", encoding="utf-8") as f: f.write("\n".join(program) + "\n")
        ran = subprocess.run([cetta, "--quiet", "--no-results", "--lang", "petta", "--profile", "extended", path],
                             cwd=ROOT, capture_output=True, text=True, timeout=900)
        lines = [re.sub(r"\$\w+", "$x", line) for line in ran.stdout.splitlines()]
        wanted = sum(len(inputs) for *_, inputs in functions)
        if ran.returncode or len([l for l in lines if l.startswith("(said")]) != wanted:
            sys.exit(f"FAIL: {path} ended with {ran.returncode} after {len(lines)} lines\n{ran.stderr[-600:]}")
        return [l for l in lines if l.startswith("(said")], [l for l in lines if l.startswith("(native")]

    with tempfile.TemporaryDirectory() as folder:
        plain, _ = said(folder, False)
        native, moved = said(folder, True)
    asked = [(text, f"({name} {values})") for name, _, text, inputs in functions for values in inputs]
    wrong = [f"{t}\n{q}\nin PeTTa      {a}\non processor  {b}" for (t, q), a, b in zip(asked, plain, native) if a != b]
    on = sum("(Native" in m for m in moved)
    if wrong: sys.exit(f"FAIL: {len(wrong)} of {len(asked)} calls, {on} of {len(functions)} programs on the processor\n" + "\n\n".join(wrong[:4]))
    print(f"PASS: {on} of {len(functions)} programs over terms on the processor; {len(asked)} calls come to the same as in PeTTa, "
          f"{sum('(Error' in p for p in plain)} of them to an error, {sum(p.endswith(' ())') for p in plain)} to no answer")


if __name__ == "__main__": main()
