#!/usr/bin/env python3
"""Questions about collections with an unknown rest, in random theories.

usage: check_unknown_rests.py ENGINE LANG FIRST COUNT WORK [--show]

A question with a parameter asks for every value of it. Each question is put once with the parameters `xs` (a
collection), `p` (a term) and `f` (a function from terms to collections), and once for each choice of small
values. Proved has to hold for all of them, and a refusal has to be the refusal of one of them. What stays
unfinished is counted, with and without a value that refuses it. The theories have an ordinary constructor
around a collection and a declared carrier, for bags, sets and lists, with and without flattening and a unit;
rules and equations with members, a rest, a rest below a binder and premises; computed judgments; and places for
rewriting."""
import collections
import itertools
import json
import random
import re
import subprocess
import sys
from pathlib import Path

KINDS = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}
BUDGET = 20000


class Theory:
    """A term is a tuple: ("k", NAME), ("w", TERM), ("lam", NAME, TERM), ("b", NAME) for its bound name, ("v", NAME)
    for a variable of a rule, ("p",) for the unknown term, ("col", HEAD, ITEMS) for a collection and
    ("all", HEAD, REST) for one whose whole field is a rest. An item is a term or ("rest", REST), and REST is a
    variable of a rule, "xs" or a function of a term, ("f", TERM) in a question and ("g", TERM) in a rule.
    A premise is ("each", REST, STEP), ("step" or "path", TERM, TERM), ("in", REST, TERM), ("can", TERM) or
    ("drop", TERM, TERM)."""

    def __init__(self, seed):
        self.rng = rng = random.Random(seed)
        self.kind = rng.choice(list(KINDS))
        self.sort = f'({KINDS[self.kind]} "T")'
        self.flatten = rng.random() < 0.5
        self.unit = rng.random() < 0.5
        self.places = rng.random() < 0.6
        self.judged = rng.random() < 0.3
        self.bound = 0
        self.rules = []
        for _ in range(rng.choice([1, 1, 2, 2, 3])):
            self.rules.append(self.rule())

    def text(self):
        lines = ["(step one)", "(native-binder lam)"]
        lines += [f'(result-sort "{c}" "T")' for c in ("A", "B", "C", "D", "Ok", "Stop", "W", "Lam", "Bag", "Mid", "Par")]
        lines += [f'(congruence "{c}" 0 {self.sort})' for c in ("Bag", "Mid")]
        lines += ['(congruence "W" 0 "T")', f'(congruence {self.sort} each "T")', '(congruence "Par" each "T")']
        lines += ['(congruence "Lam" 0 (Arrow "T" "T") (body "T"))', f'(collection-members "in" (sorts {self.sort} "T"))']
        lines += [f'(collection "Par" {self.kind} (rest {self.sort}) (sort "T")' + " flatten" * self.flatten +
                  ' (unit ("Stop"))' * self.unit + ")"]
        if self.places:
            lines += ['(context "W" 0)', '(context "Bag" 0)', f"(context {self.sort} each)", '(context "Par" each)',
                      '(context "Lam" 0 (body "T"))']
        lines += ["(object-signature)"]
        if self.judged:
            lines += ['(mode can (in $t) (out) (sorts "T"))', '(infer CanA --- (can ("A")))',
                      '(infer CanW (($x "T")) (can $x) --- (can ("W" $x)))',
                      f'(infer CanBag (($r {self.sort})) --- (can ("Bag" ({self.sort} ("A") (@rest $r)))))',
                      '(mode drop (in $t) (out $u) (sorts "T" "T"))',
                      f'(infer Drop (($r {self.sort})) --- (drop ("Bag" ({self.sort} ("A") (@rest $r))) ("Bag" $r)))']
        for i, (tag, left, right, premises) in enumerate(self.rules):
            when = f' (when {" ".join(map(self.premise, premises))})' if premises else ""
            lines += [f'({tag} "R{i}" (at "T" {self.show(left)} {"~>" if tag == "rewrite" else "="} {self.show(right)}{when}))']
        return "\n".join(lines)

    # ---- rules ----------------------------------------------------------------
    def pattern(self, depth, names):
        rng = self.rng
        roll = rng.random()
        if roll < 0.35 or (depth == 0 and roll < 0.5):
            old = [n for n in names if n[0] == "x"]
            name = rng.choice(old) if old and rng.random() < 0.2 else f"x{len(names)}"
            names.setdefault(name, "T")
            return ("v", name)
        if depth == 0 or roll < 0.75:
            return ("k", rng.choice(["A", "A", "B"]))
        if roll < 0.9:
            return ("w", self.pattern(depth - 1, names))
        return self.carrier(depth - 1, names)

    def carrier(self, depth, names):
        rng = self.rng
        head = rng.choice(["Bag", "Bag", "Mid", "Par", "Par"])
        roll = rng.random()
        if head != "Par" and roll < 0.15:
            rest = f"r{len(names)}"
            names[rest] = self.sort
            return ("all", head, rest)
        items = [self.pattern(depth, names) for _ in range(rng.choice([0, 1, 1, 1, 2]))]
        if roll < 0.85:
            old = [n for n in names if n[0] == "r"]
            rest = rng.choice(old) if old and rng.random() < 0.3 else f"r{len(names)}"
            names[rest] = self.sort
            items.append(("rest", rest))
        return ("col", head, tuple(items))

    def made(self, depth, names):
        """The result of a rule, out of its variables."""
        rng = self.rng
        terms = [n for n, s in names.items() if s == "T"]
        roll = rng.random()
        if terms and roll < 0.25:
            return ("v", rng.choice(terms))
        if depth == 0 or roll < 0.4:
            return ("k", rng.choice(["A", "B", "Ok"]))
        if roll < 0.55:
            return ("w", self.made(depth - 1, names))
        head, rests = rng.choice(["Bag", "Mid", "Par"]), [n for n, s in names.items() if s != "T"]
        if head != "Par" and rests and rng.random() < 0.15:
            return ("all", head, rng.choice(rests))
        items = [self.made(0, names) for _ in range(rng.choice([0, 0, 1, 1, 2]))]
        items += [("rest", rng.choice(rests)) for _ in range(rng.choice([1, 1, 1, 2]) if rests else 0)]
        rng.shuffle(items)
        return ("col", head, tuple(items))

    def rule(self):
        """(tag, left, right, premises)"""
        rng, names = self.rng, {}
        tag = "rewrite" if rng.random() < 0.7 else "equation"
        if rng.random() < 0.12:
            body = tuple(self.pattern(0, names) for _ in range(rng.choice([0, 1])))
            left = ("lam", "y", ("col", rng.choice(["Bag", "Mid", "Par"]), body + (("rest", ("g", ("b", "y"))),)))
            made = [self.made(0, names) for _ in range(rng.choice([0, 1]))]
            made += [("rest", ("g", self.made(0, names))) for _ in range(rng.choice([1, 1, 2]))]
            return tag, left, ("col", rng.choice(["Bag", "Mid", "Par"]), tuple(made)), []
        left = self.carrier(1, names) if rng.random() < 0.9 else ("w", self.carrier(1, names))
        premises = []
        rests, terms = [n for n, s in names.items() if s != "T"], [n for n, s in names.items() if s == "T"]
        if rng.random() < 0.45:
            kinds = ["each", "in", "in"] * bool(rests) + ["step", "result", "part"] * bool(terms)
            kinds += ["can", "drop", "drop"] * bool(terms and self.judged)
            kind = rng.choice(kinds or [None])
            new = ("v", f"x{len(names)}")
            if kind in ("in", "result", "part", "drop"):
                names[new[1]] = "T"
            if kind == "each":
                premises = [("each", rng.choice(rests), rng.choice(["step", "path"]))]
            elif kind == "in":
                premises = [("in", rng.choice(rests), new)]
            elif kind == "step":
                premises = [(rng.choice(["step", "path"]), ("v", rng.choice(terms)), ("k", "B"))]
            elif kind == "result":
                premises = [("step", ("v", rng.choice(terms)), new)]
            elif kind == "part":
                more = (("rest", rng.choice(rests)),) if rests else ()
                items = (new,) + more if rng.random() < 0.8 else more + (new,)
                premises = [("step", ("v", rng.choice(terms)), ("col", "Bag", items))]
            elif kind == "can":
                premises = [("can", ("v", rng.choice(terms)))]
            elif kind == "drop":
                premises = [("drop", ("v", rng.choice(terms)), new)]
        return tag, left, self.made(1, names), premises

    def premise(self, p):
        if p[0] == "each":
            return f'(each {self.sort} ${p[1]} (z. ({p[2]} "T" z ("B"))))'
        if p[0] == "in":
            return f'(relation "in" (sorts {self.sort} "T") ${p[1]} {self.show(p[2])})'
        if p[0] in ("can", "drop"):
            return f'(relation "{p[0]}" (sorts{" ".join([""] + [chr(34) + "T" + chr(34)] * (len(p) - 1))}) {" ".join(map(self.show, p[1:]))})'
        return f'({p[0]} "T" {self.show(p[1])} {self.show(p[2])})'

    # ---- terms ----------------------------------------------------------------
    def show(self, t):
        if t[0] == "k":
            return f'("{t[1]}")'
        if t[0] == "w":
            return f'("W" {self.show(t[1])})'
        if t[0] == "v":
            return "$" + t[1]
        if t[0] == "p":
            return '((Free "T") "p")'
        if t[0] == "b":
            return t[1]
        if t[0] == "lam":
            return f'("Lam" ({t[1]}. {self.show(t[2])}))'
        if t[0] == "all":
            return f'("{t[1]}" {self.rest(t[2])})'
        items = "".join(" " + (f"(@rest {self.rest(i[1])})" if i[0] == "rest" else self.show(i)) for i in t[2])
        return f'("Par"{items})' if t[1] == "Par" else f'("{t[1]}" ({self.sort}{items}))'

    def rest(self, r):
        if r == "xs":
            return f'((Free {self.sort}) "xs")'
        if r[0] == "g" and isinstance(r, tuple):
            return f"(@apply $g {self.show(r[1])})"
        if isinstance(r, tuple):
            return f'(@apply ((Free (Arrow "T" {self.sort})) "f") {self.show(r[1])})'
        return "$" + r

    def put(self, t, terms, rests):
        """Replace variables and parameters. A rest is replaced by items."""
        if t[0] == "v" or t[0] == "p":
            return terms.get(t[-1], t)
        if t[0] == "w":
            return ("w", self.put(t[1], terms, rests))
        if t[0] == "lam":
            self.bound += 1  # the bound name of a copy is its own
            name = f"y{self.bound}"
            return ("lam", name, self.put(self.named(t[2], ("b", t[1]), ("b", name)), terms, rests))
        if t[0] in ("k", "b"):
            return t
        items = []
        for i in t[2] if t[0] == "col" else [("rest", t[2])]:
            if i[0] != "rest":
                items.append(self.put(i, terms, rests))
                continue
            rest = i[1]
            if isinstance(rest, tuple):
                argument = self.put(rest[1], terms, rests)
                items += [self.named(m, ("argument",), argument) for m in rests[rest[0]]] if rest[0] in rests else \
                    [("rest", (rest[0], argument))]
            else:
                items += rests[rest] if rest in rests else [i]
        whole = len(items) == 1 and items[0][0] == "rest"
        if t[1] != "Par" and whole and (t[0] == "all" or self.rng.random() < 0.3):
            return ("all", t[1], items[0][1])
        return ("col", t[1], tuple(items))

    def named(self, t, name, value):
        """Put VALUE for a name. The terms put in contain no name bound around the place."""
        if t == name:
            return value
        return tuple(self.named(x, name, value) if isinstance(x, tuple) else x for x in t)

    def known(self, depth=1):
        rng = self.rng
        if depth and rng.random() < 0.25:
            return ("w", self.known(depth - 1))
        return ("k", rng.choice(["A", "A", "B", "B", "C", "Ok"]))

    def unknown(self):
        rng = self.rng
        return "xs" if rng.random() < 0.8 else ("f", self.member())

    def member(self):
        return ("p",) if self.rng.random() < 0.25 else self.known()

    def items(self, known):
        rng = self.rng
        items = [self.member() for _ in range(rng.choice([0, 0, 1, 2]))]
        items += [("rest", self.unknown()) for _ in range(0 if known else rng.choice([0, 1, 1, 1, 2]))]
        if self.kind == "vec" and rng.random() < 0.3:
            rng.shuffle(items)
        return items

    def instance(self, rules=None, depth=2):
        """An instance of a rule with an unknown rest in it. Its premises often hold."""
        rng = self.rng
        tag, left, right, premises = rng.choice(rules or self.rules)
        names = sorted(set(re.findall(r"\$(\w+)", self.show(left) + " ".join(map(self.premise, premises)))))
        terms = {n: self.member() for n in names if n[0] == "x"}
        rests = {n: self.items(False) for n in names if n[0] == "r"}
        if "g" in names:
            place = ("argument",)
            rests["g"] = [rng.choice([place, ("w", place), self.known()]) for _ in range(rng.choice([0, 1, 1]))]
            rests["g"] += [("rest", rng.choice([("f", place), ("f", place), "xs"]))] * (rng.random() < 0.8)
        plain = [r for r in self.rules if not r[3] and r[0] == "rewrite"]
        for p in premises if rng.random() < 0.85 else []:
            if p[0] == "each":
                rests[p[1]] = [("k", "B")] * rng.choice([0, 1, 2])
            elif p[0] == "in":
                known = [i for i in rests[p[1]] if i[0] != "rest"]
                if not known:
                    known = [self.known()]
                    rests[p[1]] = known + rests[p[1]]
                terms[p[2][1]] = rng.choice(known)
            elif p[0] == "can":
                terms[p[1][1]] = rng.choice([("k", "A"), ("w", ("k", "A")), ("col", "Bag", (("k", "A"), *self.items(False)))])
            elif p[0] == "drop":
                items = tuple(self.items(False))
                terms[p[1][1]], terms[p[2][1]] = ("col", "Bag", (("k", "A"), *items)), ("col", "Bag", items)
            elif p[0] == "path" or p[2][0] == "k":
                terms[p[1][1]] = ("k", "B")
            elif plain and depth:
                _, terms[p[1][1]], result = self.instance(plain, depth - 1)
                if p[2][0] == "v":
                    terms[p[2][1]] = result
        return tag, self.put(left, terms, rests), self.put(right, terms, rests)

    def altered(self, t):
        """The same term with a part of it exchanged, left out or added."""
        rng = self.rng
        if t[0] == "w" and rng.random() < 0.6:
            return ("w", self.altered(t[1]))
        if t[0] == "lam" and rng.random() < 0.8:
            return ("lam", t[1], self.altered(t[2]))
        if t[0] == "col":
            items, roll = list(t[2]), rng.random()
            if items and roll < 0.35:
                i = rng.randrange(len(items))
                items[i] = self.known() if items[i][0] == "rest" else self.altered(items[i])
            elif items and roll < 0.6:
                items.pop(rng.randrange(len(items)))
            elif roll < 0.85:
                items.insert(rng.randrange(len(items) + 1), self.member() if rng.random() < 0.7 else ("rest", self.unknown()))
            else:
                return ("col", rng.choice(["Bag", "Mid", "Par"]), t[2])
            return ("col", t[1], tuple(items))
        return self.known()

    def around(self, a, b):
        rng = self.rng
        if rng.random() < 0.7:
            return a, b
        if rng.random() < 0.3:
            return ("w", a), ("w", b)
        if rng.random() < 0.3:
            self.bound += 1
            name = f"y{self.bound}"
            more = [rng.choice([("b", name), ("rest", ("f", ("b", name)))]) for _ in range(rng.choice([1, 2]))]
            return tuple(("lam", name, ("col", "Bag", (t, *more))) for t in (a, b))
        head = rng.choice(["Bag", "Par"])
        more = [self.member() for _ in range(rng.choice([0, 1]))] + [("rest", self.unknown())] * (rng.random() < 0.6)
        i = rng.randrange(len(more) + 1)
        return tuple(("col", head, tuple(more[:i] + [t] + more[i:])) for t in (a, b))

    def claim(self):
        rng = self.rng
        tag, a, b = self.instance()
        if rng.random() < 0.35:
            b = self.altered(b)
        elif rng.random() < 0.15:
            a = self.altered(a)
        a, b = self.around(a, b)
        op = rng.choice(["~>", "~>", "~>", "~>*"]) if tag == "rewrite" else rng.choice(["=", "=", "~>*"])
        if rng.random() < 0.05:
            op = rng.choice(["=", "~>", "~>*"])
        if op == "=" and rng.random() < 0.3:
            a, b = b, a
        return a, op, b

    # ---- values ---------------------------------------------------------------
    def collections(self, pool, most):
        if self.kind == "vec":
            return [list(v) for n in range(most + 1) for v in itertools.product(pool, repeat=n)]
        choose = itertools.combinations_with_replacement if self.kind == "bag" else itertools.combinations
        return [list(v) for n in range(most + 1) for v in choose(pool, n)]

    def values(self, a, b):
        """Choices for the parameters that occur. No member is a unit or a collection of the declared carrier,
        because a flattening carrier offers a rest in its flat form only."""
        shown = self.show(a) + self.show(b)
        k = [("k", c) for c in ("A", "B", "C", "D", "Ok")]
        w = ("w", ("k", "A"))
        rests = self.collections(k[:4] + [w], 2) + self.collections(k[:3], 3)[-10:]
        terms = [k[0], k[1], k[2], k[3], w]
        functions = [[], [("argument",)], [k[0]], [k[2], ("argument",)], [k[1], k[3]]]
        if '"xs"' not in shown:
            rests = [None]
        if '"p"' not in shown:
            terms = [None]
        if '"f"' not in shown:
            functions = [None]
        if len(rests) * len(terms) * len(functions) > 150:
            rests = [r for r in rests if len(r) < 2] + rests[-4:]
        return [(r, t, f) for r in rests for t in terms for f in functions]

    def at(self, t, value):
        rest, term, function = value
        terms = {} if term is None else {"p": term}
        rests = {**({} if rest is None else {"xs": rest}), **({} if function is None else {"f": function})}
        return self.put(t, terms, rests)


PROGRAM = """!(import! &self tcalc)
(= (verdict $text)
   (case (tcalc:outcomes $text "budget=%d")
     ((((proof $v $_1)) $v)
      (((conditional-proof $v $_2)) $v)
      (($w1 (proof $v $_3)) $v)
      (($w2 (conditional-proof $v $_4)) $v)
      ($other $other))))
""" % BUDGET


def ask(engine, lang, path, texts):
    with path.open("w") as out:
        out.write(PROGRAM)
        for i, text in enumerate(texts):
            out.write(f"!(println! (answer {i} (verdict {json.dumps(text)})))\n")
    done = subprocess.run([engine, "--lang", lang, "--no-results", path], capture_output=True, text=True, timeout=1200)
    found = {int(i): v for i, v in re.findall(r"^\(answer (\d+) (.*)\)$", done.stdout, re.M)}
    if done.returncode or len(found) != len(texts):
        sys.exit(f"{path}: exit {done.returncode}, {len(found)} of {len(texts)} answers\n{done.stdout[-600:]}{done.stderr[-600:]}")
    return [found[i] for i in range(len(texts))]


def main():
    engine, lang, first, count, work = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), Path(sys.argv[5])
    show = "--show" in sys.argv
    work.mkdir(parents=True, exist_ok=True)
    texts, asked = [], []
    for seed in range(first, first + count):
        theory = Theory(seed)
        rules = theory.text()
        for _ in range(4):
            a, op, b = theory.claim()
            goal = f'(prove "T" {theory.show(a)} {op} {theory.show(b)})'
            names = [n for n in ("xs", "p", "f") if f'"{n}")' in goal]
            if not names:
                continue
            start = len(texts)
            texts.append(f'{rules}\n(under (schematic (parameters {" ".join(json.dumps(n) for n in names)}) (premises)) {goal})')
            values = theory.values(a, b)
            for value in values:
                texts.append(f'{rules}\n(prove "T" {theory.show(theory.at(a, value))} {op} {theory.show(theory.at(b, value))})')
            asked.append((seed, start, len(values)))
    verdicts = ask(engine, lang, work / f"questions-{first}.{lang}.metta", texts)
    counts, wrong = collections.Counter(), []
    for seed, start, number in asked:
        verdict, values = verdicts[start], verdicts[start + 1:start + 1 + number]
        verdict = {"undecided": "unfinished"}.get(verdict, verdict)  # its name where judgments are declared
        refused = [i for i, v in enumerate(values) if v == "refused"]
        others = [v for v in values if v not in ("proved", "refused")]
        fact = "fails" if refused else "open" if others else "holds"
        counts[f"{verdict} {fact}"] += 1
        bad = (verdict == "proved" and refused) or (verdict == "refused" and fact == "holds") or \
            verdict not in ("proved", "refused", "unfinished")
        if bad:
            wrong.append((seed, start, refused))
        if bad or (show and verdict == "unfinished" and fact != "open"):
            at = texts[start + 1 + refused[0]].splitlines()[-1] if refused else ""
            print(f"seed {seed}: {verdict}, but {fact}" if bad else f"seed {seed}: unfinished, {fact}")
            print(re.sub(r"(?m)^\((step|native|result|congruence|object).*\n", "", texts[start]))
            print(f"  refused at {at}\n" if at else "")
    print("(asked", len(asked), *(f"({k} {v})" for k, v in sorted(counts.items())), "(wrong", f"{len(wrong)}))")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
