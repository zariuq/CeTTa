#!/usr/bin/env python3
"""Random grammars: what the parsers answer, against a reading of the rules.

Usage: check_random_grammars.py CETTA_BINARY WORK [--grammars N] [--seed N]

The grammars are small and made to be difficult: few words, used again and
again, empty rules, rules that begin alike, recursion on every side, several
readings. Some of the words can also be names. Such a word is itself wherever
a sentence can go on with it after the tokens before it, and a name elsewhere:
an Earley recognizer decides this from token to token, and then every split of
the tokens is tried to list their trees. The general parser, the one that the
generator chooses, and the one that gives evidence have to answer these trees.
The first two also give them by the parts that they share: written out these
are the same trees, every one once. With few trees of each part they are the
first ones of the same parts, and it is told whether others are left out.
"""
import argparse
from functools import lru_cache
from itertools import product
import json
import os
from pathlib import Path
import random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "tests/support"))
from cetta_atoms import atoms  # noqa: E402

WORDS, SIGNS, NAMES = ("let", "in", "of", "if"), ("(", ")", "=", ",", "+", "++"), ("x", "y1", "lets", "i")
MANY = 300  # trees of one text; a text with more is left out
PARSERS = ("general", "chosen", "general shared", "chosen shared", "general few", "evidence")


def grammar(rng):
    """Rules (LABEL, CATEGORY, ITEMS), the first category is the start. An item is (word, W), (name, "") or (rule, C).
    Every other grammar has a category that can stand twice side by side, so that texts have many trees."""
    categories, rules = [f"N{i}" for i in range(rng.randint(1, 4))], []
    for category in categories:
        for number in range(rng.randint(1, 5)):
            items = []
            for _ in range(rng.choice((0, 1, 1, 2, 2, 3, 3, 4)) if number else rng.randint(1, 3)):
                kind = rng.random()
                items.append(("word", rng.choice(WORDS)) if kind < .45 else ("word", rng.choice(SIGNS)) if kind < .6
                             else ("name", "") if kind < .8 or not number else ("rule", rng.choice(categories)))
            if all(items != rule[2] or category != rule[1] for rule in rules):
                rules.append((f"R{len(rules)}", category, items))
    if rng.random() < .5:
        category, between = rng.choice(categories), rng.choice(([], [("word", rng.choice(SIGNS))]))
        rules.append((f"R{len(rules)}", category, [("rule", category), *between, ("rule", category)]))
    return rules


def without_words(rules):
    """The categories that can be empty."""
    empty = set()
    while True:
        more = {c for _, c, items in rules if all(kind == "rule" and s in empty for kind, s in items)} | empty
        if more == empty:
            return empty
        empty = more


def usable(rules):
    """Every category has a sentence, and none stands for itself alone, which would be infinitely many trees."""
    categories, empty = {c for _, c, _ in rules}, without_words(rules)
    ended, alone = set(), {c: set() for c in categories}
    for _ in categories:
        ended |= {c for _, c, items in rules if all(kind != "rule" or s in ended for kind, s in items)}
    for _, c, items in rules:
        for i, (kind, s) in enumerate(items):
            if kind == "rule" and all(k == "rule" and t in empty for k, t in items[:i] + items[i + 1:]):
                alone[c].add(s)
    for _ in categories:
        alone = {c: found.union(*(alone[s] for s in found)) for c, found in alone.items()}
    return ended == categories and all(c not in found for c, found in alone.items())


def hidden(rules):
    """Whether a category begins with itself behind something empty. The parser that gives evidence repeats the empty
    part there until its work limit, so it is not asked."""
    empty, begins, behind = without_words(rules), {c: {c} for _, c, _ in rules}, set()
    for _, c, items in rules:
        for i, (kind, s) in enumerate(items):
            if kind != "rule":
                break
            begins[c].add(s)
            behind |= {(c, s)} if i else set()
            if s not in empty:
                break
    for _ in begins:
        begins = {c: found.union(*(begins[s] for s in found)) for c, found in begins.items()}
    return any(c in begins[s] for c, s in behind)


class Earley:
    """The sentences that begin with the tokens read so far."""

    def __init__(self, rules):
        self.rules, self.empty, self.sets = rules, without_words(rules), []
        self.add({(i, 0, 0) for i, rule in enumerate(rules) if rule[1] == rules[0][1]})

    def add(self, items):
        at, items, todo = len(self.sets), set(items), list(items)
        self.sets.append(items)
        while todo:
            number, dot, origin = todo.pop()
            _, category, rule = self.rules[number]
            if dot == len(rule):
                new = [(n, d + 1, o) for n, d, o in list(self.sets[origin]) if self.rules[n][2][d:d + 1] == [("rule", category)]]
            elif rule[dot][0] == "rule":
                new = [(n, 0, at) for n, other in enumerate(self.rules) if other[1] == rule[dot][1]]
                new += [(number, dot + 1, origin)] if rule[dot][1] in self.empty else []
            else:
                new = []
            for item in new:
                if item not in items:
                    items.add(item)
                    todo.append(item)

    def read(self, token):
        """Whether a sentence can go on with the token; then it is read."""
        after = {(n, d + 1, o) for n, d, o in self.sets[-1] if self.rules[n][2][d:d + 1] == [token]}
        if after:
            self.add(after)
        return bool(after)


def decided(rules, soft, words):
    """The tokens of a text, or None if a word cannot stand where it does."""
    used = {s for _, _, items in rules for kind, s in items if kind == "word"}
    reader, tokens = Earley(rules), []
    for word in words:
        for token in [("word", word)] * (word in used or word in SIGNS) + [("name", "")] * (word in soft or word not in {*used, *SIGNS}):
            if reader.read(token):
                tokens.append(token)
                break
        else:
            return None
    return tokens


def trees(rules, tokens, words):
    """All trees (LABEL, PARTS) of the tokens; the parts are names and trees."""
    empty = without_words(rules)

    @lru_cache(None)
    def of(category, i, j):
        found = [[label, parts] for label, c, items in rules if c == category for parts in split(tuple(items), i, j)]
        if len(found) > MANY:
            raise OverflowError
        return found

    @lru_cache(None)
    def split(items, i, j):
        if not items:
            return [[]] if i == j else []
        (kind, symbol), rest = items[0], items[1:]
        if kind != "rule":
            fits = i < j and tokens[i] == (kind, symbol)
            return [[words[i]] * (kind == "name") + parts for parts in split(rest, i + 1, j)] if fits else []
        # Only what can be empty gets nothing. This ends, since no category stands for itself alone.
        first = i if symbol in empty else i + 1
        last = j if all(k == "rule" and s in empty for k, s in rest) else j - 1
        return [[tree, *parts] for k in range(first, last + 1) for parts in split(rest, k, j) for tree in of(symbol, i, k)]
    return of(rules[0][1], 0, len(tokens))


def sentence(rng, rules, category, depth=0):
    """The words of a random sentence, with words of the grammar for some names, and often with a category side by side."""
    choices = [items for _, c, items in rules if c == category]
    if depth < 4 and rng.random() < .6:
        choices = [items for items in choices if items.count(("rule", category)) > 1] or choices
    if depth > 4:
        choices = [min(choices, key=lambda items: sum(kind == "rule" for kind, _ in items))]
    out = []
    for kind, symbol in rng.choice(choices):
        if kind == "rule":
            out += sentence(rng, rules, symbol, depth + 1) if depth < 12 else ["x"]
        else:
            out.append(symbol if kind == "word" else rng.choice(NAMES + WORDS))
    return out


def written(rng, words):
    """The words with random space between them, and none only where they stay apart."""
    out = ""
    for before, word in zip(["", *words], words):
        joins = before[-1:].isalnum() and word[0].isalnum() or before in SIGNS and word in SIGNS
        out += rng.choice((" ", "  ", "\n", " \t") if joins else ("", " ", " ", "\n")) + word
    return out + rng.choice(("", " ", "\n"))


def listed(values):
    out = "LNil"
    for value in reversed(values):
        out = f"(LCons {json.dumps(value)} {out})"
    return out


def plain(value):
    """An answer as lists, strings and numbers"""
    if isinstance(value, bytes):
        return value.decode()
    if isinstance(value, list):
        return [plain(part) for part in value]
    return value.removeprefix("Word:") if isinstance(value, str) else value


def ordered(value):
    return sorted(value, key=repr) if isinstance(value, list) else value


def written_out(given):
    """The trees of an answer (TREES PARTS MORE) in which a number K stands for each tree of the K-th part"""
    whole, parts, more = given
    if whole == "rejected" or more != "False":
        return whole if (parts, more) == ([], "False") else given

    def out(tree, within):
        if isinstance(tree, int):
            if not within < tree <= len(parts):
                raise ValueError(f"part {tree} within part {within}")
            return of(tree)
        if not isinstance(tree, list):
            return [tree]
        return [list(some) for some in product(*(out(piece, within) for piece in tree))]

    @lru_cache(None)
    def of(number):
        return [tree for shared in parts[number - 1] for tree in out(shared, number)]
    return [tree for shared in whole for tree in out(shared, 0)]


def first_ones(given, few):
    """An answer (TREES PARTS MORE) with FEW trees of the text and of each part"""
    whole, parts, more = given
    cut = whole != "rejected" and any(len(part) > few for part in [whole, *parts])
    return [whole if whole == "rejected" else whole[:few], [part[:few] for part in parts], str(cut)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cetta")
    parser.add_argument("work")
    parser.add_argument("--grammars", type=int, default=60)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--language", default="petta")
    options = parser.parse_args()
    rng, cases, lines, shown, few = random.Random(options.seed), {}, [], {}, {}
    while len(shown) < options.grammars:
        rules = grammar(rng)
        if not usable(rules):
            continue
        key = len(shown)
        used = {s for _, _, items in rules for kind, s in items if kind == "word"}
        soft = [word for word in WORDS if word in used and rng.random() < .7]
        shown[key] = " ".join(f"{label} . {category} ::= " + " ".join(
            json.dumps(s) if kind == "word" else "Ident" if kind == "name" else s for kind, s in items) + " ;"
            for label, category, items in rules) + " entrypoints N0 ;"
        inputs = []
        for _ in range(30):
            words = sentence(rng, rules, "N0")
            if words and rng.random() < .5:
                words[rng.randrange(len(words))] = rng.choice((*WORDS, *SIGNS, "x"))
            if words and rng.random() < .2:
                del words[rng.randrange(len(words))]
            if "++" not in used:  # then it is "+" twice
                words = [part for word in words for part in (("+", "+") if word == "++" else (word,))]
            tokens = decided(rules, soft, words)
            try:
                wanted = [] if tokens is None else trees(rules, tokens, words)
            except OverflowError:
                continue
            text = written(rng, words)
            if len(words) < 10 and (key, text) not in cases and len(inputs) < 12:
                cases[key, text] = (soft, ordered(wanted) or "rejected", tokens)
                inputs.append(text)
        asked = "all" if not hidden(rules) else "without-evidence"
        names, few[key] = rng.choice((["N"], ["N"], ["N"], ["N0", "N2"], [])), rng.choice((0, 1, 2, 3))
        shown_names = "(" + " ".join(map(json.dumps, names)) + ")"
        lines.append(f"!(random:grammar {key} {json.dumps(shown[key])} \"N0\" {listed(soft)} {asked} {shown_names} {few[key]} {listed(inputs)})")

    os.makedirs(options.work, exist_ok=True)
    program = Path(options.work) / f"grammars{options.seed}.metta"
    program.write_text(f"!(import! &self {json.dumps(str(HERE / 'random_grammars.metta'))})\n" + "\n".join(lines) + "\n")
    result = subprocess.run([os.path.abspath(options.cetta), "--lang", options.language, "--profile", "extended",
                             "--no-results", program], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    failures, routes, accepted, names, shared = 0, {}, 0, 0, 0
    for answer in map(plain, atoms(result.stdout)):
        if answer[0] == "route":
            routes[str(answer[2])] = routes.get(str(answer[2]), 0) + 1
        if answer[0] != "answer":
            continue
        soft, wanted, tokens = cases.pop((answer[1], answer[2]))
        accepted += wanted != "rejected"
        names += wanted != "rejected" and any(t == ("name", "") and w in soft for t, w in zip(tokens, answer[2].split()))
        shared += len(answer[5][1]) > 0
        for parser_name, given in zip(PARSERS, answer[3:]):
            if parser_name == "general few":
                right = given == first_ones(answer[5], few[answer[1]])
            else:
                right = ordered(written_out(given) if "shared" in parser_name else given) == wanted
            if not right:
                failures += 1
                print(f"FAIL {shown[answer[1]]}\n  names {soft}, text {answer[2]!r}, {parser_name}:\n"
                      f"  {given}\n  instead of {wanted}")
    print(f"{len(shown)} grammars, parsers {routes}, {accepted} texts accepted, {names} of them with a word as a name, "
          f"{shared} with parts that several trees share")
    if result.returncode or cases:
        failures += 1
        print(f"FAIL exit {result.returncode}, {len(cases)} texts without an answer: {result.stdout[-600:]}")
    print("FAIL" if failures else "PASS: every parser gives the trees of the grammar, and no others")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
