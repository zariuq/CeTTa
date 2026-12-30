"""Steps, paths and equalities up to an equation that only cancels, as Quote(Drop(n)) = n in rho. Each term has one form in
which nothing can be cancelled, and no rewrite looks at Quote. So t goes to u up to the equation exactly when the form of t
goes to that of u, and this is what is computed here. The engine is asked about terms with cancelling pairs put in at random.
It has to decide every question, and to accept each proof that it gives.

usage: check_cancelling_equation.py CETTA WORK [LANGUAGES] [FIRST]
"""
import concurrent.futures
import os
from pathlib import Path
import random
import re
import subprocess
import sys

from fixture_jobs import fixture_jobs

# Processes: Zero, A, B, (Drop NAME), (Out NAME PROCESS). Names: K, (Quote PROCESS). An unknown is ("x", NAME).
SORT = {"Zero": "P", "A": "P", "B": "P", "Drop": "P", "Out": "P", "K": "N", "Quote": "N"}
FIELDS = {"Drop": "N", "Out": "NP", "Quote": "P"}
WEIGHT = {"Zero": 0, "A": 2, "B": 1, "K": 0, "Drop": 1, "Quote": 1, "Out": 2}


def size(term):
    return 0 if term[0] in "xyn" else WEIGHT[term[0]] + sum(map(size, term[1:]))


def unknowns(term):
    return [term[0]] if term[0] in "xyn" else [u for part in term[1:] for u in unknowns(part)]


def drawn(draw, sort, depth, names=()):
    """A term of the sort; NAMES are the unknowns that it may use, each with its sort."""
    own = [u for u, s in names if s == sort]
    if own and draw.random() < .45:
        return (draw.choice(own),)
    if sort == "N":
        return ("K",) if depth <= 0 or draw.random() < .4 else ("Quote", drawn(draw, "P", depth - 1, names))
    head = draw.choice(("Zero", "A", "B")) if depth <= 0 else draw.choice(("Zero", "A", "B", "Drop", "Out", "Out"))
    return (head, *(drawn(draw, s, depth - 1, names) for s in FIELDS.get(head, "")))


def form(term):
    parts = tuple(map(form, term[1:]))
    return parts[0][1] if term[0] == "Quote" and parts[0][0] == "Drop" else (term[0], *parts)


def spelled(draw, term):
    """The same term with cancelling pairs around some of its names."""
    term = (term[0], *(spelled(draw, part) for part in term[1:]))
    while term[0] in ("K", "Quote") and draw.random() < .3:
        term = ("Quote", ("Drop", term))
    return term


def match(pattern, term, known):
    if pattern[0] in "xyn":
        if known.setdefault(pattern[0], term) != term:
            return None
        return known
    if pattern[0] != term[0]:
        return None
    for left, right in zip(pattern[1:], term[1:]):
        if match(left, right, known) is None:
            return None
    return known


def instance(pattern, known):
    return known[pattern[0]] if pattern[0] in "xyn" else (pattern[0], *(instance(part, known) for part in pattern[1:]))


class Language:
    def __init__(self, draw):
        names = [("x", "P"), ("y", "P"), ("n", "N")]
        self.rewrites = []
        while len(self.rewrites) < draw.randint(1, 3):
            left = drawn(draw, "P", 2, names)
            right = drawn(draw, "P", 2, [(u, s) for u, s in names if u in unknowns(left)])
            fewer = all(unknowns(right).count(u) <= unknowns(left).count(u) for u in "xyn")
            if left[0] not in "xyn" and "Quote" not in str(left) and fewer and size(left) > size(right):
                self.rewrites.append((left, right))
        self.inside = [place for place in (("Out", 1), ("Drop", 0), ("Out", 0)) if draw.random() < .5]

    def steps(self, term):
        found = set()
        for left, right in self.rewrites:
            known = match(left, term, {})
            if known is not None and SORT[term[0]] == "P":
                found.add(form(instance(right, known)))
        for head, port in self.inside:
            if term[0] == head:
                found |= {form((*term[:port + 1], new, *term[port + 2:])) for new in self.steps(term[port + 1])}
        return found

    def program(self):
        rows = ["(step one)", *(f'(result-sort "{c}" "{s}")' for c, s in SORT.items()),
                *(f'(congruence "{c}" {i} "{s}")' for c, sorts in FIELDS.items() for i, s in enumerate(sorts)),
                '(equation "Cancel" ("Quote" ("Drop" $n)) = $n)']
        rows += [f'(rewrite "R{i}" (at "P" {written(left)} ~> {written(right)}))' for i, (left, right) in enumerate(self.rewrites)]
        rows += [f'(context "{head}" {port})' for head, port in self.inside]
        return "\n".join([*rows, "(object-signature)", ""])


def written(term):
    return f"${term[0]}" if term[0] in "xyn" else "(" + " ".join([f'"{term[0]}"', *map(written, term[1:])]) + ")"


def reached(language, term, limit=200):
    known, todo = {term}, [term]
    while todo and len(known) < limit:
        for new in language.steps(todo.pop()) - known:
            known.add(new)
            todo.append(new)
    return known


def ask(cetta, path, program, claim):
    path.write_text(program + claim + "\n")
    answer = subprocess.run([cetta, "--quiet", "--lang", "tcalc", "--profile", "budget=1000000", path],
                            capture_output=True, text=True, timeout=300)
    if answer.returncode:
        raise SystemExit(f"FAIL: {path}: {answer.stdout[-300:]}{answer.stderr[-300:]}")
    verdict = re.search(r"\(proof (\w+)", answer.stdout).group(1)
    witness = re.search(r"^\(witness.*$", answer.stdout, re.M)
    return verdict, witness and witness.group(0)


def one_language(cetta, work, seed):
    draw = random.Random(seed)
    language = Language(draw)
    program, path = language.program(), work / f"language-{seed}.tcalc"
    left, _ = draw.choice(language.rewrites)
    start = form(instance(left, {"x": drawn(draw, "P", 2), "y": drawn(draw, "P", 1), "n": drawn(draw, "N", 2)}))
    if draw.random() < .4:
        start = form(("Out", drawn(draw, "N", 2), start))
    after, all_after = language.steps(start), reached(language, start)
    ends = sorted(after)[:2] + sorted(all_after)[:2] + [start, form(drawn(draw, "P", 2))]
    asked = 0
    for end in dict.fromkeys(ends):
        for relation, holds in (("~>", end in after), ("~>*", end in all_after), ("=", end == start)):
            claim = f'"P" {written(spelled(draw, start))} {relation} {written(spelled(draw, end))}'
            verdict, witness = ask(cetta, path, program, f"(prove {claim})")
            if verdict != ("proved" if holds else "refused"):
                raise SystemExit(f"FAIL: {path}: {verdict}")
            if holds and ask(cetta, path, program, f"(prove {claim} {witness})")[0] != "checked":
                raise SystemExit(f"FAIL: {path}: its own proof is not accepted")
            asked += 1
    path.unlink()
    return asked


def main():
    cetta, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    count, first = int(sys.argv[3]) if len(sys.argv) > 3 else 120, int(sys.argv[4]) if len(sys.argv) > 4 else 1
    work.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(fixture_jobs(min(4, os.cpu_count() or 1))) as pool:
        asked = sum(pool.map(lambda seed: one_language(cetta, work, seed), range(first, first + count)))
    print(f"PASS: {asked} questions about steps, paths and equalities in {count} languages are decided as their normal forms say, "
          "and every proof is accepted")


if __name__ == "__main__":
    main()
