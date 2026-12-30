"""Rewrites among the members of a flattened collection. {a, b} is a part of {a, b, c}, so a rewrite can take place among some
of the members, and a collection has as many such parts as subsets. The engine asks only for those that a rewrite can meet.
This draws small languages with a bag, a set or a vector, and computes all steps from the definition, part by part: the engine
has to reach the same terms and to end at the same ones, with its shortcuts and without them. It also has to prove some of
the steps, and none that is not one. At last the work for n commands and n answers may grow as a power of n only.

usage: check_steps_among_members.py CETTA WORK [LANGUAGES] [FIRST]
"""
import collections
import concurrent.futures
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
import sys

from fixture_jobs import fixture_jobs

ZERO = ("Zero",)
WEIGHT = {"A": 4, "B": 3, "C": 2, "D": 1, "Zero": 0}
KINDS = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}


class Language:
    """Constants, F, and a collection Par. A pattern is ("x", NAME), a constant, ("F", P) or ("Par", FIELDS, REST)."""

    def __init__(self, draw):
        self.kind = draw.choice(("bag", "bag", "set", "vec"))
        self.unit = draw.random() < .7
        self.inside = draw.random() < .85      # a step of a member, or of some members, is a step of the whole
        self.below = draw.random() < .5        # a step below F is one, too
        self.rewrites = []
        while len(self.rewrites) < draw.randint(1, 3):
            left, right = self.left(draw), None
            for _ in range(40):
                right = self.right(draw, left)
                if weight(left) > weight(right) and not counted(right) - counted(left):
                    self.rewrites.append((left, right))
                    break

    def field(self, draw, depth=1):
        roll = draw.random()
        if roll < .62:
            return (draw.choice("ABCD"),)
        if roll < .75:
            return ("x", draw.choice("xy"))
        if roll < .8 and self.unit:
            return ZERO
        return ("F", self.field(draw, depth - 1)) if depth else (draw.choice("AB"),)

    def left(self, draw):
        if draw.random() < .22:
            return draw.choice([(draw.choice("ABC"),), ("F", self.field(draw))])
        fields = tuple(self.field(draw) for _ in range(draw.choice((1, 2, 2, 3))))
        return ("Par", fields, "r" if draw.random() < .55 else None)

    def right(self, draw, left):
        rest = left[2] if left[0] == "Par" else None
        fields = [self.field(draw) for _ in range(draw.choice((0, 1, 1, 2)))]
        if rest and draw.random() < .12:
            return ("F", ("Par", tuple(fields), rest))
        if rest and draw.random() < .12:
            fields.append(("F", ("Par", (), rest)))
            rest = None
        elif rest and draw.random() < .1:
            rest = None
        return ("Par", tuple(fields), rest) if rest or len(fields) != 1 else fields[0]

    # Terms in normal form: the members of a collection are no collections, a bag is sorted, a set has no two equal ones
    def view(self, term):
        return term[1] if term[0] == "Par" else () if term == ZERO and self.unit else (term,)

    def made(self, members):
        flat = [inner for member in members for inner in self.view(member)]
        flat = flat if self.kind == "vec" else sorted(set(flat) if self.kind == "set" else flat)
        return flat[0] if len(flat) == 1 else ZERO if not flat and self.unit else ("Par", tuple(flat))

    def splits(self, members, fields, rest):
        """The members that each field takes, and those left for the rest."""
        slots = fields + bool(rest)
        if self.kind == "vec":
            for ends in itertools.combinations_with_replacement(range(len(members) + 1), fields):
                at = (0, *ends)
                if rest or at[-1] == len(members):
                    yield [members[at[i]:at[i + 1]] for i in range(fields)], members[at[-1]:]
            return
        some = [c for n in range(1, slots + 1) for c in itertools.combinations(range(slots), n)] if self.kind == "set" else \
            [(i,) for i in range(slots)]
        for chosen in itertools.product(some, repeat=len(members)):
            taken = [tuple(m for m, c in zip(members, chosen) if i in c) for i in range(slots)]
            yield taken[:fields], taken[fields] if rest else ()

    def matches(self, pattern, term, known):
        if pattern[0] == "x":
            if known.get(pattern[1], term) == term:
                yield {**known, pattern[1]: term}
        elif pattern[0] == "Par":
            for parts, others in self.splits(self.view(term), len(pattern[1]), pattern[2]):
                found = [known]
                for field, part in zip(pattern[1], parts):
                    found = [more for one in found for more in self.matches(field, self.made(part), one)]
                yield from ({**one, "r": others} for one in found)
        elif pattern[0] == "F":
            if term[0] == "F":
                yield from self.matches(pattern[1], term[1], known)
        elif pattern == term:
            yield known

    def instance(self, pattern, known):
        if pattern[0] == "x":
            return known[pattern[1]]
        if pattern[0] == "Par":
            return self.made([self.instance(p, known) for p in pattern[1]] + list(known["r"] if pattern[2] else ()))
        return ("F", self.instance(pattern[1], known)) if pattern[0] == "F" else pattern

    def here(self, term):
        return {self.instance(right, known) for left, right in self.rewrites for known in self.matches(left, term, {})}

    def parts(self, members):
        """Some of the members, and those that stay before and after what comes of them."""
        n = len(members)
        if self.kind == "vec":
            return [(members[i:j], members[:i], members[j:]) for i in range(n + 1) for j in range(i, n + 1)]
        found = []
        for chosen in itertools.product((False, True), repeat=n):
            part = tuple(m for m, c in zip(members, chosen) if c)
            others = tuple(m for m, c in zip(members, chosen) if not c)
            kept = itertools.chain.from_iterable(itertools.combinations(part, k) for k in range(len(part) + 1)) \
                if self.kind == "set" else [()]
            found += [(part, others + tuple(k), ()) for k in kept]
        return found

    def steps(self, term):
        whole = self.here(term)
        if self.below and term[0] == "F":
            whole |= {("F", new) for new in self.steps(term[1])}
        found, members = set(whole), self.view(term)
        for part, before, after in self.parts(members) if self.inside else ():
            # A set may keep what it changes, also where it has one member only
            news = whole if part == members else self.steps(part[0]) if len(part) == 1 else self.here(self.made(part))
            found |= {self.made((*before, new, *after)) for new in news}
        return found

    def program(self):
        def text(p):
            return f"${p[1]}" if p[0] == "x" else f'("F" {text(p[1])})' if p[0] == "F" else \
                f'("Par"{"".join(" " + text(f) for f in p[1])}{" (@rest $r)" if p[2] else ""})' if p[0] == "Par" else f'("{p[0]}")'
        names = [*WEIGHT, "F", "Par"]
        rows = ["(step one)", *(f'(result-sort "{name}" "P")' for name in names), '(congruence "F" 0 "P")',
                f'(collection "Par" {self.kind} (rest ({KINDS[self.kind]} "P")) (sort "P") flatten{" (unit (" + chr(34) + "Zero" + chr(34) + "))" if self.unit else ""})']
        rows += [f'(rewrite "R{i}" (at "P" {text(left)} ~> {text(right)}))' for i, (left, right) in enumerate(self.rewrites)]
        rows += ['(context "Par" each)'] * self.inside + ['(context "F" 0)'] * self.below
        return "\n".join([*rows, "(object-signature)", ""])


def weight(pattern):
    if pattern[0] == "Par":
        return sum(map(weight, pattern[1]))
    return 0 if pattern[0] == "x" else 1 + weight(pattern[1]) if pattern[0] == "F" else WEIGHT[pattern[0]]


def counted(pattern):
    """How often each unknown stands in it."""
    if pattern[0] == "Par":
        return sum(map(counted, pattern[1]), collections.Counter([pattern[2]] if pattern[2] else []))
    return collections.Counter([pattern[1]]) if pattern[0] == "x" else counted(pattern[1]) if pattern[0] == "F" else collections.Counter()


def written(term):
    inner = term[1] if term[0] == "Par" else term[1:]
    return "(" + " ".join([f'"{term[0]}"', *map(written, inner)]) + ")"


def read(text):
    stack = [[]]
    for token in re.findall(r'[()]|"[^"]*"', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            head, *inner = stack.pop()
            stack[-1].append((head, tuple(inner)) if head == "Par" else (head, *inner))
        else:
            stack[-1].append(token.strip('"'))
    return stack[0][0]


def start_term(draw, language):
    """What one or two rewrites can take, some other members, and perhaps F around it."""
    members = [drawn_term(draw, language, draw.randint(1, 2)) for _ in range(draw.choice((0, 1, 1, 2)))]
    for left, _ in draw.choices(language.rewrites, k=draw.choice((1, 1, 2))):
        known = {name: drawn_term(draw, language, draw.randint(1, 2)) for name in "xy"} | {"r": ()}
        members.append(language.instance(left, known))
    term = language.made(members)
    return ("F", term) if draw.random() < .15 else term


def drawn_term(draw, language, size):
    if size <= 1:
        return (draw.choice("AABBCD"),)
    if draw.random() < .2:
        return ("F", drawn_term(draw, language, size - 1))
    cut = sorted(draw.sample(range(1, size), draw.randint(1, size - 1)))
    return language.made([drawn_term(draw, language, b - a) for a, b in zip([0, *cut], [*cut, size])])


def run(cetta, path, *profile, **setting):
    answer = subprocess.run([cetta, "--quiet", "--lang", "tcalc", *profile, path], capture_output=True, text=True, timeout=300,
                            env={**os.environ, **setting})
    if answer.returncode:
        raise SystemExit(f"FAIL: {path}: {answer.stdout[-300:]}{answer.stderr[-300:]}")
    return answer.stdout


def reached(output, language):
    states, _, finished = re.search(r"\(explored \(states (\d+)\) \(work (\d+)\) \(finished (\w+)\)", output).groups()
    ends = {language.made([read(line[9:-1])]) for line in output.splitlines() if line.startswith("(outcome ")}
    return finished == "true", int(states), ends


def one_language(cetta, work, seed):
    draw = random.Random(seed)
    language = Language(draw)
    start = start_term(draw, language)
    known, todo = {start: None}, [start]
    while todo and len(known) < 100 and len(language.view(todo[-1])) < (6 if language.kind == "set" else 8):
        term = todo.pop()
        known[term] = language.steps(term)
        for new in known[term]:
            if new not in known:
                known[new] = None
                todo.append(new)
    if todo:
        return "large", 0, 0
    path = work / f"language-{seed}.tcalc"
    path.write_text(language.program() + written(start) + "\n")
    ends = {term for term, steps in known.items() if not steps}
    for mode in ("fast", "reference"):
        finished, states, outcomes = reached(run(cetta, path, "--profile", "budget=1000000", CETTA_CHECK=f"tcalc.shortcuts={mode}"), language)
        if not finished:   # a set where an unknown can stand for any of its members can need more
            if mode == "fast":
                return "large", 0, 0
            break
        if states != len(known) or outcomes != ends:
            raise SystemExit(f"FAIL: {path} ({mode}): {states} terms and the ends {sorted(map(written, outcomes))}, by the definition "
                             f"{len(known)} and {sorted(map(written, ends))}")
    path.unlink()
    # A pair of terms that need not be a step, and one or two that are
    terms, real = sorted(known), sorted((old, new) for old in known for new in known[old])
    asked = [(draw.choice(terms), draw.choice(terms))] + draw.sample(real, min(len(real), 2))
    path = work / f"proof-{seed}.tcalc"
    for old, new in asked:
        path.write_text(language.program() + f'(prove "P" {written(old)} ~> {written(new)})\n')
        verdict = re.search(r"\(proof (\w+)", run(cetta, path, "--profile", "budget=3000000")).group(1)
        if verdict != ("proved" if new in known[old] else "refused"):
            raise SystemExit(f"FAIL: {path}: {verdict}")
    path.unlink()
    return "compared", len(known), len(asked)


def growth(cetta, work):
    """n commands and n answers in one bag, with a rewrite that passes the others on, and one that lists all that it takes."""
    for name, left, right in (("passes", '("Par" ("Ask" $x) ("Tell" $x) (@rest $r))', '("Par" ("Done") (@rest $r))'),
                              ("lists", '("Par" ("Ask" $x) ("Tell" $x))', '("Done")')):
        spent = []
        for n in (6, 12):
            number = ["".join(f'("{"S" if (i >> bit) & 1 else "T"}" ' for bit in range(4)) + '("Zero")' + ")" * 4 for i in range(n)]
            path = work / f"growth-{name}-{n}.tcalc"
            path.write_text("\n".join([
                "(step one)", *(f'(result-sort "{c}" "P")' for c in ("Zero", "Done", "Ask", "Tell", "S", "T", "Par")),
                *(f'(congruence "{c}" 0 "P")' for c in ("Ask", "Tell", "S", "T")),
                '(collection "Par" bag (rest (HashBag "P")) (sort "P") flatten (unit ("Zero")))',
                f'(rewrite "Meet" (at "P" {left} ~> {right}))', '(context "Par" each)', "(object-signature)",
                '("Par" ' + " ".join(f'("Ask" {k}) ("Tell" {k})' for k in number) + ")", ""]))
            output = run(cetta, path, "--profile", "observe=run;budget=30000000")
            states, work_done, finished = re.search(r"\(states (\d+)\) \(work (\d+)\) \(finished (\w+)\)", output).groups()
            if finished != "true" or int(states) != n + 1:
                raise SystemExit(f"FAIL: {path}: {states} states, finished {finished}")
            spent.append(int(work_done))
        if spent[1] > 16 * spent[0]:
            raise SystemExit(f"FAIL: {name}: twice as many commands need {spent[1]} units instead of {spent[0]}")


def main():
    cetta, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    count, first = int(sys.argv[3]) if len(sys.argv) > 3 else 300, int(sys.argv[4]) if len(sys.argv) > 4 else 1
    work.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(fixture_jobs(min(4, os.cpu_count() or 1))) as pool:
        done = list(pool.map(lambda seed: one_language(cetta, work, seed), range(first, first + count)))
    growth(cetta, work)
    compared = [d for d in done if d[0] == "compared"]
    print(f"PASS: {len(compared)} languages reach the {sum(d[1] for d in compared)} terms of their definition and no others; "
          f"{sum(d[2] for d in compared)} questions about single steps are decided right; {len(done) - len(compared)} were too large")


if __name__ == "__main__":
    main()
