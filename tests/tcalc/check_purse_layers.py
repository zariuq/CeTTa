#!/usr/bin/env python3
"""Ask languages with a layer over them for the steps of their terms.

The theories and questions of purse_layers.metta have the answers of purse_layers.expected. After them come random
languages with one or two layers. The steps of each term are computed here in the language below, with all that fires for
each of them: the rewrite, and what has fired in its conditions. Each of these takes from the purse and puts back in turn.
The engine has to find exactly these steps in the theory that the layer makes, each with the purse that is left. Some of the
languages put terms together in a bag, where a step of some members is a step of the whole. At last the work for n messages
and n receivers in such a bag, which pay, may grow as a power of n only."""

import argparse
from dataclasses import dataclass, field
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random
import re
import subprocess

from check_transform_steps import focus_results
from direct_observations import Probe, native, require_complete
from transform_program import compile_module, trees

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


# ---- the languages ----
# A term is (CONSTRUCTOR, ARGUMENT, ..) or the name of a variable. A purse is a list of coins with the uppermost first. A
# coin is a term, too: its constructor has the rest of the purse for a further argument, before or behind the others.
# (BAG, MEMBERS) is a bag of two terms or more, none of which is a bag, in alphabetical order. NOTHING is the empty bag. In a
# rewrite there can be (BAG, PATTERNS, REST) with a name for the other members, or none.

BAG, NOTHING = "bag", ("nothing",)


def members(term):
    return term[1] if term[0] == BAG else () if term == NOTHING else (term,)


def together(terms):
    flat = tuple(sorted(member for term in terms for member in members(term)))
    return NOTHING if not flat else flat[0] if len(flat) == 1 else (BAG, flat)


@dataclass(frozen=True)
class Rewrite:
    """if CONDITIONS then LEFT ~> RIGHT. A condition is a pair of variables, a step from one to the other, or the one
    variable of which a judgment is asked."""
    left: tuple
    conditions: tuple
    right: object


@dataclass(frozen=True)
class Toll:
    """What the rewrite takes from the purse and what it puts back, and the judgments that it asks of the rest: the
    number of a judgment, with a name or none"""
    takes: tuple
    leaves: tuple
    asks: tuple


@dataclass
class Layer:
    coins: dict         # of each constructor of a coin, the sorts of its arguments
    behind: set         # those with the rest behind the other arguments
    tolls: dict         # of some rewrites, by their numbers


@dataclass
class Language:
    constructors: dict = field(default_factory=dict)    # of each constructor of a term, the sorts of its arguments
    good: frozenset = frozenset()                       # the constructors of terms that are good
    rewrites: list = field(default_factory=list)
    layers: list = field(default_factory=list)
    bag: str = ""       # if terms are put together in a bag: how the module says that a member can step


NAMES = ("n0", "n1")


class Drawing:
    """A random language."""

    def __init__(self, rng):
        self.rng, language = rng, Language()
        for i in range(rng.randint(2, 3)):
            language.constructors[f"c{i}"] = ()
        for i in range(rng.randint(2, 4)):
            language.constructors[f"f{i}"] = tuple(rng.choices("TTN", k=rng.randint(1, 2)))
        language.good = frozenset(rng.sample(sorted(language.constructors), 2))
        self.language = language
        for _ in range(rng.randint(1, 2)):
            language.rewrites.append(self.rewrite(False))
        for _ in range(rng.randint(2, 5)):
            language.rewrites.append(self.rewrite(True))
        if rng.random() < 0.5:
            language.bag = rng.choice(("context", "Within"))
            for _ in range(rng.randint(1, 3)):
                language.rewrites.insert(rng.randint(0, len(language.rewrites)), self.among())
        for depth in range(rng.choice((1, 1, 2))):
            language.layers.append(self.layer("AB"[depth], depth))

    def rewrite(self, within):
        """The conditions step from variables of the left side, so that they are about smaller terms. WITHIN tells whether
        there can be some."""
        rng = self.rng
        label = rng.choice([c for c, sorts in self.language.constructors.items() if bool(sorts) == within])
        variables, left = {"T": [], "N": []}, [label]
        for sort in self.language.constructors[label]:
            left.append(self.pattern(sort, variables, 1))
        conditions, results = [], []
        for x in variables["T"]:
            if rng.random() < 0.65:
                results.append(f"y{len(results)}")
                conditions.append((x, results[-1]))
        if variables["T"] and rng.random() < 0.25:
            conditions.insert(rng.randint(0, len(conditions)), rng.choice(variables["T"] + results))
            conditions = self.known_first(conditions, variables["T"])
        right = self.term({"T": variables["T"] + results * 3, "N": variables["N"]}, 2)
        return Rewrite(tuple(left), tuple(conditions), right)

    def among(self):
        """A rewrite of some members of a bag. Most of them leave the others as they are."""
        rng, variables = self.rng, {"T": [], "N": []}
        labels = sorted(self.language.constructors)
        fields = []
        for _ in range(rng.choice((1, 2, 2, 3))):
            label = rng.choice(labels)
            fields.append((label, *(self.pattern(sort, variables, 0) for sort in self.language.constructors[label])))
        conditions = ()
        if variables["T"] and rng.random() < 0.3:
            conditions = ((rng.choice(variables["T"]), "y0"),)
        known = {"T": variables["T"] + ["y0"] * 2 * len(conditions), "N": variables["N"]}
        made, others = tuple(self.term(known, 1) for _ in range(rng.choice((0, 1, 1, 2)))), rng.choice((None, "rest", "rest"))
        if others and rng.random() < 0.15:      # the others are gone, or they are all in one term
            label = next((c for c, sorts in self.language.constructors.items() if sorts == ("T",)), None)
            right = (label, (BAG, made, others)) if label and rng.random() < 0.5 else (BAG, made, None)
        else:
            right = (BAG, made, others)
        return Rewrite((BAG, tuple(fields), others), conditions, right)

    @staticmethod
    def known_first(conditions, known):
        """A judgment is asked of a variable behind the step that gives its value."""
        steps, known = [c for c in conditions if isinstance(c, tuple)], set(known)
        for condition in conditions:
            if isinstance(condition, str) and condition not in known:
                at = next(i for i, step in enumerate(steps) if step[1] == condition)
                return steps[:at + 1] + [condition] + steps[at + 1:]
        return conditions

    def pattern(self, sort, variables, depth):
        rng = self.rng
        if sort == "N":
            if rng.random() < 0.3:
                return rng.choice(NAMES)
        elif depth and rng.random() < 0.25:
            label = rng.choice(sorted(self.language.constructors))
            return (label, *(self.pattern(s, variables, 0) for s in self.language.constructors[label]))
        name = f"{'x' if sort == 'T' else 'm'}{len(variables[sort])}"
        variables[sort].append(name)
        return name

    def term(self, variables, depth):
        rng = self.rng
        if variables["T"] and rng.random() < 0.6:
            return rng.choice(variables["T"])
        labels = [c for c, sorts in self.language.constructors.items() if depth or not sorts]
        label = rng.choice(labels)
        return (label, *(self.term(variables, depth - 1) if sort == "T" else rng.choice(variables["N"] or NAMES)
                         for sort in self.language.constructors[label]))

    def layer(self, letter, depth):
        """The coins of the second layer can hold the rest of the first purse, R0."""
        rng = self.rng
        coins = {f"{letter.lower()}{i}": () for i in range(2)}
        coins[f"{letter.lower()}n"] = ("N",)
        coins[f"{letter.lower()}t"] = ("T",) if rng.random() < 0.5 else ("N", "T")
        if depth:
            coins[f"{letter.lower()}r"] = ("P",)
        tolls = {}
        for i, rewrite in enumerate(self.language.rewrites):
            if rng.random() < 0.7:
                left = {"N": names_in(rewrite.left, "m"), "T": names_in(rewrite.left, "x"), "P": ["R0"]}
                every = {**left, "T": left["T"] + [c[1] for c in rewrite.conditions if isinstance(c, tuple)]}
                asks = []
                if rng.random() < 0.3:
                    asks.append((0, None))
                if rng.random() < 0.3:
                    asks.append((1, rng.choice(left["N"] or NAMES)))
                tolls[i] = Toll(self.coins(coins, left), self.coins(coins, every), tuple(asks))
        return Layer(coins, {c for c in coins if rng.random() < 0.7}, tolls)

    def coins(self, coins, variables):
        rng, drawn = self.rng, []
        for _ in range(rng.choice((0, 0, 1, 1, 1, 2))):
            coin = rng.choice(sorted(coins))
            if all(sort == "N" or variables[sort] for sort in coins[coin]):
                drawn.append((coin, *(rng.choice(variables[sort] or NAMES) for sort in coins[coin])))
        return tuple(drawn)


def names_in(term, letter):
    if isinstance(term, str):
        return [term] if term.startswith(letter) else []
    if term[0] == BAG:
        return [name for part in term[1] for name in names_in(part, letter)]
    return [name for part in term[1:] for name in names_in(part, letter)]


# ---- as a module ----

def written(term):
    if isinstance(term, str):
        return f"({term.upper()})" if term in NAMES else term
    if term[0] == BAG:
        return f"{{{', '.join([*map(written, term[1]), *(f'...{rest}' for rest in term[2:] if rest)])}}}"
    return f"({' '.join([term[0].upper(), *map(written, term[1:])])})"


def stacked(coins, behind, rest):
    """The coins on what is below them"""
    for coin in reversed(coins):
        parts = [*coin[1:], rest] if coin[0] in behind else [rest, *coin[1:]]
        rest = (coin[0], *parts)
    return rest


def condition_text(condition):
    return f"{condition[0]} ~> {condition[1]}" if isinstance(condition, tuple) else f"good({condition})"


def layer_text(language, depth):
    layer, letter = language.layers[depth], "AB"[depth]
    purse, held, below = f"P{depth}", f"R{depth}", "T" if depth == 0 else f"S{depth - 1}"
    kinds = {"T": "T", "N": "N", "P": "P0"}
    text = f"    Types {{ {purse}; }}\n    Terms {{\n      E{depth} . {purse} ::= \"e{depth}\";\n"
    for coin, sorts in layer.coins.items():
        fields = [kinds[sort] for sort in sorts]
        fields = [*fields, purse] if coin in layer.behind else [purse, *fields]
        text += f'      {coin.upper()} . {purse} ::= "{coin}" {" ".join(fields)};\n'
    text += f"    }}\n    Judgments {{ rich{depth}({purse}); has{depth}(N, {purse}); }}\n    Inferences {{\n"
    first, named = f"{letter.lower()}0", f"{letter.lower()}n"
    text += f"      Rich{depth}: rich{depth}({written(stacked([(first,)], layer.behind, 'r'))});\n"
    text += f"      Has{depth}: has{depth}(m, {written(stacked([(named, 'm')], layer.behind, 'r'))});\n"
    for coin, sorts in layer.coins.items():
        parts = [f"a{i}" for i in range(len(sorts))]
        text += f"      Below{coin.upper()}: if has{depth}(m, r) then has{depth}(m, {written(stacked([(coin, *parts)], layer.behind, 'r'))});\n"
    text += f"    }}\n    Layer Beside{depth} . S{depth} ::= {below} \"beside{depth}\" {held}:{purse} {{\n"
    for i, toll in layer.tolls.items():
        asks = [f"rich{depth}({held})" if judgment == 0 else f"has{depth}({written(name)}, {held})" for judgment, name in toll.asks]
        text += (f"      W{i}: {'if ' + ', '.join(asks) + ' then ' if asks else ''}"
                 f"{written(stacked(toll.takes, layer.behind, held))} ~> {written(stacked(toll.leaves, layer.behind, held))};\n")
    return text + "    }\n"


def module_text(language):
    text = "Module Random {\n  Theory Drawn {\n    Types { T; N; }\n    Terms {\n      N0 . N ::= \"n0\";  N1 . N ::= \"n1\";\n"
    if language.bag:
        within = ", context" if language.bag == "context" else ""
        text += f'      {NOTHING[0].upper()} . T ::= "0";\n      {BAG.upper()} . T ::= "{{" HashBag(T) sep("|") "}}" ![flatten, unit "{NOTHING[0].upper()}"{within}];\n'
    for label, sorts in language.constructors.items():
        text += f'      {label.upper()} . T ::= "{label}" {" ".join(sorts)};\n'
    text += "    }\n    Judgments { good(T); }\n    Inferences {\n"
    for label in sorted(language.good):
        sorts = language.constructors[label]
        text += f"      Good{label.upper()}: good({written((label, *(f'a{i}' for i in range(len(sorts)))))});\n"
    text += "    }\n    Rewrites {\n"
    for i, rewrite in enumerate(language.rewrites):
        conditions = ", ".join(map(condition_text, rewrite.conditions))
        left, right = written(rewrite.left), written(rewrite.right)
        # Every other rewrite declares its variables.
        known = names_in(rewrite.left, "x") + [c[1] for c in rewrite.conditions if isinstance(c, tuple)]
        fields = [f"{x}:T" for x in known] + [f"{m}:N" for m in names_in(rewrite.left, "m")]
        text += f"      W{i}{'(' + ', '.join(fields) + ')' if fields and i % 2 else ''}: "
        text += f"{f'if {conditions} then ' if conditions else ''}{left} ~> {right};\n"
    if language.bag == "Within":
        text += "      Within: if s ~> t then {s, ...rest} ~> {t, ...rest};\n"
    text += "    }\n" + "".join(layer_text(language, depth) for depth in range(len(language.layers)))
    top = f"S{len(language.layers) - 1}"
    return text + f"    Judgments {{ step({top}) ~> ({top}); }}\n  }}\n}}\n"


# ---- the steps of a language, and what they pay ----

def matches(pattern, term, found):
    """All values of the variables with which the pattern is this term. A pattern in a bag takes one member."""
    if isinstance(pattern, str) or pattern[0] != BAG:
        if isinstance(pattern, str) or isinstance(term, str) or pattern[0] != term[0]:
            values = matched(pattern, term, found)
            yield from [] if values is None else [values]
            return
        rests = [found]
        for part, other in zip(pattern[1:], term[1:]):
            rests = [values for rest in rests for values in matches(part, other, rest)]
        yield from rests
        return
    _, fields, others = pattern
    for chosen in permutations(range(len(members(term))), len(fields)):
        left = tuple(member for i, member in enumerate(members(term)) if i not in chosen)
        if others is None and left:
            continue
        rests = [{**found, others: left} if others else found]
        for part, i in zip(fields, chosen):
            rests = [values for rest in rests for values in matches(part, members(term)[i], rest)]
        yield from rests


def matched(pattern, term, found):
    """The values of the variables, or None"""
    if isinstance(pattern, str) and pattern not in NAMES:
        return {**found, pattern: term} if found.get(pattern, term) == term else None
    if isinstance(pattern, str) or isinstance(term, str) or pattern[0] != term[0]:
        return found if pattern == term else None
    for part, other in zip(pattern[1:], term[1:]):
        found = matched(part, other, found)
        if found is None:
            return None
    return found


def filled(pattern, found):
    if isinstance(pattern, str):
        return found.get(pattern, pattern)
    if pattern[0] == BAG:
        return together([*(filled(part, found) for part in pattern[1]), *(member for name in pattern[2:] if name for member in found[name])])
    return (pattern[0], *(filled(part, found) for part in pattern[1:]))


def parts(language, term):
    """The term, and if there is a bag, each part of it that is none, with the other members"""
    yield term, ()
    if language.bag:
        here = members(term)
        for size in range(1, len(here)):
            for chosen in combinations(range(len(here)), size):
                yield together([here[i] for i in chosen]), tuple(member for i, member in enumerate(here) if i not in chosen)


def firings(language, term):
    """Each step of a term as (RESULT, NUMBER OF THE REWRITE, VALUES, FIRINGS IN ITS CONDITIONS)"""
    for part, others in parts(language, term):
        for i, rewrite in enumerate(language.rewrites):
            for found in matches(rewrite.left, part, {}):
                for values, within in answered(language, rewrite.conditions, found):
                    result = filled(rewrite.right, values)
                    yield together([result, *others]) if others else result, i, values, within


def answered(language, conditions, found):
    if not conditions:
        yield found, ()
        return
    first, later = conditions[0], conditions[1:]
    if isinstance(first, str):
        if found[first][0] in language.good:
            yield from answered(language, later, found)
        return
    for firing in list(firings(language, found[first[0]])):
        for values, within in answered(language, later, {**found, first[1]: firing[0]}):
            yield values, (firing, *within)


def pays(language, firing, purses, backwards=False):
    """The purses that are left, or None. A purse is taken from in the order in which the conditions stand."""
    _, i, found, within = firing
    after = []
    for depth, layer in enumerate(language.layers):
        toll, purse = layer.tolls.get(i, Toll((), (), ())), purses[depth]
        for coin in toll.takes:
            found_too = matched(coin, purse[0], found) if purse else None
            if found_too != found:
                return None
            purse = purse[1:]
        found = {**found, f"R{depth}": purse}
        for judgment, name in toll.asks:
            holds = any(c == (f"{'ab'[depth]}n", filled(name, found)) for c in purse) if judgment else bool(
                purse) and purse[0][0] == f"{'ab'[depth]}0"
            if not holds:
                return None
        after.append(purse)
    for part in reversed(within) if backwards else within:
        after = pays(language, part, after, backwards)
        if after is None:
            return None
    left = []
    for depth, layer in enumerate(language.layers):
        # The second layer speaks of the rest that was there when the rewrite began.
        toll = layer.tolls.get(i, Toll((), (), ()))
        left.append(tuple(filled(coin, found) for coin in toll.leaves) + tuple(after[depth]))
    return left


def wanted(language, firing, drawn):
    """Purses that are likely to be enough: what the firing takes on top of what was drawn"""
    purses = [list(purse) for purse in drawn]
    for _ in range(12):
        paid = pays(language, firing, [tuple(p) for p in purses])
        if paid is not None:
            break
        missing = first_missing(language, firing, [tuple(p) for p in purses])
        if missing is None:
            break
        depth, coin, at = missing
        purses[depth].insert(at, coin)
    return [tuple(p) for p in purses]


def first_missing(language, firing, purses):
    """The first coin that is not there, with its layer and its place in the purse at the beginning, or None"""
    placed = [list(range(len(p))) for p in purses]
    now = [list(zip(p, places)) for p, places in zip(purses, placed)]

    def walk(part):
        _, i, found, within = part
        for depth, layer in enumerate(language.layers):
            toll = layer.tolls.get(i, Toll((), (), ()))
            for coin in toll.takes:
                if any(name.startswith("R") for name in coin[1:]):
                    coin = (coin[0], tuple(c for c, _ in now[0]))
                else:
                    coin = filled(coin, found)
                if not now[depth] or now[depth][0][0] != coin:
                    at = next((place for _, place in now[depth] if place is not None), len(purses[depth]))
                    return depth, coin, at
                now[depth].pop(0)
        for inner in within:
            missing = walk(inner)
            if missing:
                return missing
        for depth, layer in enumerate(language.layers):
            toll = layer.tolls.get(i, Toll((), (), ()))
            put = [(filled(coin, found), None) for coin in toll.leaves]
            now[depth][:0] = put
        return None

    return walk(firing)


# ---- the questions ----

def every_term(language, depth):
    if depth == 0:
        return [(c,) for c, sorts in language.constructors.items() if not sorts]
    below = every_term(language, depth - 1)
    terms = [(c,) for c, sorts in language.constructors.items() if not sorts]
    for label, sorts in language.constructors.items():
        if sorts:
            terms += [(label, *parts) for parts in product(*(below if sort == "T" else NAMES for sort in sorts))]
    return terms


def drawn_purse(language, depth, terms, rng):
    layer, purse = language.layers[depth], []
    for _ in range(rng.randint(0, 3)):
        coin = rng.choice([c for c, sorts in layer.coins.items() if "P" not in sorts])
        purse.append((coin, *(rng.choice(terms) if sort == "T" else rng.choice(NAMES) for sort in layer.coins[coin])))
    return tuple(purse)


def object_text(language, term):
    """A term as the program writes it"""
    if isinstance(term, str):
        return f'("{term.upper()}")'
    if term[0] == BAG:
        return f'("{BAG.upper()}" {" ".join(object_text(language, member) for member in term[1])})'
    return "(" + " ".join([f'"{term[0].upper()}"', *(object_text(language, part) for part in term[1:])]) + ")"


def purse_text(language, depth, purse):
    text = f'("E{depth}")'
    for coin in reversed(purse):
        parts = [purse_text(language, 0, part) if isinstance(part, tuple) and (not part or isinstance(part[0], tuple))
                 else object_text(language, part) for part in coin[1:]]
        parts = [*parts, text] if coin[0] in language.layers[depth].behind else [text, *parts]
        text = "(" + " ".join([f'"{coin[0].upper()}"', *parts]) + ")"
    return text


def beside(language, term, purses):
    text = object_text(language, term)
    for depth, purse in enumerate(purses):
        text = f'("Beside{depth}" {text} {purse_text(language, depth, purse)})'
    return text


def bags(language, rng, count):
    """Some bags with what a rewrite can take and other members"""
    small, found = every_term(language, 1), []
    for _ in range(count):
        drawn = [rng.choice(small) for _ in range(rng.choice((0, 1, 1, 2)))]
        for rewrite in rng.choices(language.rewrites, k=rng.choice((1, 1, 2))):
            values = {**{x: rng.choice(small) for x in names_in(rewrite.left, "x")}, **{m: rng.choice(NAMES) for m in names_in(rewrite.left, "m")}}
            drawn.append(filled(rewrite.left, {**values, "rest": ()}))
        found.append(together(drawn))
    return [term for term in found if len(members(term)) < 6]


def questions(language, rng, count, backwards):
    """Each question with the steps that are its answers"""
    terms, asked = bags(language, rng, 60) if language.bag else every_term(language, 2), []
    moving = [t for t in terms if any(True for _ in firings(language, t))]
    for k in range(count):
        term = rng.choice(moving if moving and k % 4 else terms)
        purses = [drawn_purse(language, depth, every_term(language, 1), rng) for depth in range(len(language.layers))]
        steps = list(firings(language, term))
        if steps and rng.random() < 0.8:
            purses = wanted(language, rng.choice(steps), purses)
        ends = set()
        for firing in steps:
            left = pays(language, firing, purses, backwards)
            if left is not None:
                ends.add(beside(language, firing[0], left))
        asked.append((beside(language, term, purses), ends))
    return asked


# ---- the engine ----

def run(command, **options):
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, **options)


def compiled(binary, languages, work):
    """The programs of the languages, each in a file beside its module"""
    lines = [f'!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_transform.metta"))})', "!(import! &self (library fs))"]
    for i, language in enumerate(languages):
        module, program = work / f"random-{i}.module", work / f"random-{i}.tcalc"
        module.write_text(module_text(language))
        lines.append(f'''!(case (gslt:compile-transform {json.dumps(str(module))} "Drawn" LNil)
  (((Compiled $rules $frames $text) (let $_ (fs:write {json.dumps(str(program))} $text) (println! (made {i}))))
   ($other (println! ({i} $other)))))''')
    driver = work / "random.metta"
    driver.write_text("\n".join(lines) + "\n")
    result = run([binary, "--no-results", driver])
    said = [line for line in result.stdout.splitlines() if line not in ("", "true", "()")]
    assert result.returncode == 0 and said == [f"(made {i})" for i in range(len(languages))], (
        str(work), [line[:300] for line in said if not line.startswith("(made ")][:3], result.stderr[-400:])


def in_order(text):
    """A text with the members of its bags in alphabetical order"""
    stack = [[]]
    for token in re.findall(r'[()]|"[^"]*"', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            head, *inner = stack.pop()
            stack[-1].append(f"({' '.join([head, *(sorted(inner) if head == json.dumps(BAG.upper()) else inner)])})")
        else:
            stack[-1].append(token)
    return " ".join(stack[0])


def asked_steps(binary, program, texts):
    """Run each request in its own space. Blocked subgoals are not answers."""
    replies = []
    for text in texts:
        asked = f"(goal (step {text} $result) (@ (answer $result)))"
        result = run([binary, "--lang", "tcalc", "/dev/stdin"],
                     input=f"{program}(budget 4000000)\n{asked}\n", timeout=12)
        assert not result.returncode and not result.stderr, (text, result.stderr[-400:])
        assert "(finished true)" in result.stdout, (text, result.stdout[-400:])
        assert "(shortcuts disagreed)" not in result.stdout
        ends = {in_order(value) for value in re.findall(
            r"^\(outcome \(answer (.*)\)\)$", result.stdout, re.MULTILINE)}
        replies.append(ends)
    return replies


def check_random(binary, work, count, seed, backwards):
    rng = random.Random(seed)
    languages = [Drawing(rng).language for _ in range(count)]
    compiled(binary, languages, work)
    steps = still = second = among = 0
    for i, language in enumerate(languages):
        asked = questions(language, rng, 16, backwards)
        replies = asked_steps(binary, (work / f"random-{i}.tcalc").read_text(), [text for text, _ in asked])
        assert len(replies) == len(asked), (i, len(replies), len(asked))
        for (text, ends), found in zip(asked, replies):
            ends = set(map(in_order, ends))
            assert found == ends, (
                f"{work}/random-{i}.module", text, "expected", sorted(ends), "but", sorted(found))
            steps += len(ends)
            still += not ends
            second += len(language.layers) > 1
            among += bool(language.bag)
    print(f"{count} random languages: {steps} paid steps, and {still} terms that wait; {second} questions with two layers, "
          f"{among} about terms in a bag.")


def equation_question(sort, value, target):
    return (f'(transform "observe" (take (result {target})) (make (answer yes)))\n'
            f'(focus "{sort}" (e. {value}) (r. (@ (result (@apply r unit)))))')


def pending(binary, image, question):
    """Infinite expansions cannot give a complete negative observation."""
    lines, status = native(binary, image, question, 3000, 15, "shortest", record=True)
    assert not lines and status["finished"] == "false" and status["work"] == "3000", (question, lines, status)


def check_layers(binary, work, page):
    """An empty bag, a self-loop guard and a name chosen by the author."""
    cases = {
        "SameEndpoints": [
            ('("Paid" ("A") ("None"))', '("Paid" ("B") ("None"))'),
            ('("Paid" ("Par" ("A") ("C")) ("None"))', None)],
        "EmptySource": [
            ('("Paid" ("Zero") ("None"))', '("Paid" ("C") ("None"))'),
            ('("Paid" ("B") ("None"))', None),
            ('("Paid" ("Par" ("A") ("B")) ("None"))', '("Paid" ("Par" ("B") ("B")) ("None"))')],
        "CalledRest": [
            ('("Paid" ("Par" ("A") ("C")) ("Coin" ("None")))', '("Paid" ("Par" ("B") ("C")) ("None"))'),
            ('("Paid" ("Par" ("A") ("C")) ("None"))', None)],
    }
    for name, examples in cases.items():
        program = compile_module(binary, work, page, name)
        for value, target in examples:
            got = focus_results([binary, "--lang", "tcalc"], work / f"{name}-test.tcalc", program, "Account", value)
            assert got == (trees(target) if target else []), (name, value, got, target)


def check_equations(binary, work):
    """Check exact endpoints, keeping reciprocal expansions available."""
    page = HERE / "purse_layers.module"
    command = [binary, "--lang", "tcalc"]
    check_layers(binary, work, page)

    def witness(key, program, sort, value, target, label, changed):
        probe = Probe(binary, work / key, 500000, 30, None, key)
        job = equation_question(sort, value, target)
        result = probe.witness("answer", program, job)
        assert result.used[label], (key, result)
        altered = result.steps.replace(json.dumps(label), '"Changed"', 1)
        probe.invalid("label", program, job, altered)
        probe.invalid("claim", program, changed, result.steps)
        return result

    # Insertion or deletion of two Boxes preserves parity. Check both
    # directions at all short representatives with the actual redex relation.
    folded = compile_module(binary, work, page, "Folded")
    assert '"reading.equality.reverse.0.Twice"' in folded
    paid = lambda term: f'("Paid" {term} ("Coin" ("None")))'
    target = '("Paid" ("B") ("None"))'
    box = '("A")'
    for depth in range(5):
        direct = f'(redex "Account" (e. {paid(box)}) (r. (@ (answer (@apply r unit)))))'
        lines, status = native(binary, folded, direct, 10000, 15)
        require_complete(status, 10000)
        answers = [line for line in lines if line.startswith("(outcome (answer ")]
        assert answers == ([f'(outcome (answer {target}))'] if depth == 0 else []), (box, answers)
        box = f'("Box" {box})'
    odd = equation_question("Account", paid('("Box" ("A"))'), target)
    pending(binary, folded, odd)
    even = paid('("Box" ("Box" ("A")))')
    proof = witness("folded", folded, "Account", even, target, "One", odd)
    assert proof.used["reading.equality.forward.0.Twice"] == 1
    group = paid('("Par" ("Box" ("Box" ("A"))) ("C"))')
    end = '("Paid" ("Par" ("B") ("C")) ("None"))'
    proof = witness("folded-group", folded, "Account", group, end, "Among",
                    equation_question("Account", group, target))
    assert proof.used["One"] == 1 and proof.used["reading.equality.forward.0.Twice"] == 1

    purse = compile_module(binary, work, page, "Purse")
    stop = '("Stop")'
    drop = '("Drop" ("Coin") ("Iron") ("Stop"))'
    # The diagonal can contract only equal coins. Check its premise
    # separately and exhaust the raw reduction on the resulting coins.
    for metal in ("Gold", "Iron"):
        question = f'(goal (same ("Gold") ("{metal}")) (@ (answer yes)))'
        Probe(binary, work / f"coin-{metal}", 10000, 10, None, metal).require(
            "same", purse, question, "yes" if metal == "Gold" else False)
    for i, (subject, normal) in enumerate([(stop, stop), (f'("Par" {stop} {stop} {stop})', f'("Par" {stop})'),
                                         (f'("Par" {drop} {stop})', f'("Par" {drop})')]):
        def value(coin):
            return (f'("With" ("Drop" ("Coin") ("Iron") {subject}) '
                    f'("Cons" ("Coin") {coin} ("Nil" ("Coin"))))')
        gold = value('("Two" ("Gold") ("Gold"))')
        iron = value('("Two" ("Gold") ("Iron"))')
        want = f'("With" {normal} ("Nil" ("Coin")))'
        other = equation_question("Account", iron, want)
        pending(binary, purse, other)
        proof = witness(f"diagonal-{i}", purse, "Account", gold, want, "Dropped", other)
        assert proof.used["Same"] == proof.used["reading.equality.forward.0.Either"] == 1
        assert sum(count for label, count in proof.used.items()
                   if label.endswith(".Rest") and ".forward." in label) == (0, 2, 1)[i]
        for representative, ok in [(value('("Gold")'), True), (iron, False)]:
            job = f'(redex "Account" (e. {representative}) (r. (@ (answer (@apply r unit)))))'
            rows, summary = native(binary, purse, job, 10000, 15)
            require_complete(summary, 10000)
            raw = f'("With" {subject} ("Nil" ("Coin")))'
            assert [r for r in rows if r.startswith("(outcome (answer ")] == (
                [f'(outcome (answer {raw}))'] if ok else []), rows
    nested = work / "Nested.module"
    nested.write_text('''Module Involutions {
  Theory Nested() {
    Types { T; }
    Terms {
      Box . p:T |- "box" p : T;
      Lam . ^p:[T -> T] |- "fn" p : T;
      Read . p:T |- "read" p : T;
    }
    Equations { Flip . whole:T |- "Box"("Box"(whole)) = whole; }
    Rewrites { Reveal . k:T |- "Read"(k) ~> k; }
  }
  theory Nested()
}''')
    rules = compile_module(binary, work, nested, "Nested")
    for i, leaf in enumerate(["x", "y", '("Box" x)', '("Lam" (z. x))']):
        start = f'("Read" ("Lam" (x. ("Lam" (y. ("Box" ("Box" {leaf})))))))'
        expected = f'("Lam" (x. ("Lam" (y. {leaf}))))'
        changed = f'("Lam" (x. ("Lam" (y. ("Box" {leaf})))))'
        proof = witness(f"nested-{i}", rules, "T", start, expected, "Reveal",
                        equation_question("T", start, changed))
        assert proof.used["reading.equality.forward.0.Flip"] == 1, proof
    print("Odd box and unequal coin expansion searches remain pending. Raw reductions exhausted.")
    small = compile_module(binary, work, page, "OnSmall")
    for tree, expected in [('("A")', '("B")'), ('("Wrap" ("A"))', '("Wrap" ("B"))'), ('("B")', None)]:
        before = f'(goal (steps {tree} $x) (@ (answer $x)))'
        result = run([*command, "/dev/stdin"], input=f"{small}\n{before}\n", timeout=10)
        assert not result.returncode and "(finished true)" in result.stdout, result
        got = re.findall(r"^\(outcome \(answer (.*)\)\)$", result.stdout, re.MULTILINE)
        assert got == ([expected] if expected else []), (before, got)
    print("Involution, conditional diagonal, nonempty bag and step premises agreed.")


def check_growth(binary, work):
    """n messages and n receivers, each on a channel of its own, and a coin for each of them"""
    module = work / "growth.module"
    module.write_text("""Module Growth {
  Theory Messages {
    Types { P; N; Coins; }
    Terms {
      Zero . P ::= "0";  Bag . P ::= "{" HashBag(P) sep("|") "}" ![flatten, unit "Zero", context];
      Send . P ::= "send" N;  Get . P ::= "get" N;  Done . P ::= "done";
      One . N ::= "one";  Twice . N ::= "twice" N;  More . N ::= "more" N;
      None . Coins ::= "none";  Coin . Coins ::= "coin" Coins;
    }
    Rewrites { Meet: {(Send n), (Get n)} ~> (Done); }
    Layer Paid . Account ::= P "with" R:Coins { Meet: (Coin R) ~> R; }
  }
}
""")
    program = work / "growth.tcalc"
    driver = work / "growth.metta"
    driver.write_text(f'''!(import! &self {json.dumps(str(ROOT / "lib/tcalc_gslt_transform.metta"))})
!(import! &self (library fs))
!(let (Compiled $rules $frames $text) (gslt:compile-transform {json.dumps(str(module))} "Messages" LNil) (fs:write {json.dumps(str(program))} $text))
''')
    run([binary, "--no-results", driver])
    spent = []
    for n in (6, 12):
        names = ["".join(f'("{"More" if (i >> bit) & 1 else "Twice"}" ' for bit in range(4)) + '("One")' + ")" * 4 for i in range(n)]
        bag = " ".join(f'("Send" {name}) ("Get" {name})' for name in names)
        coins = "".join('("Coin" ' for _ in range(n)) + '("None")' + ")" * n
        asked = work / f"growth-{n}.tcalc"
        again = '(transform again (take (answer $t)) (make (focus "Account" (e. $t) (r. (@ (answer (@apply r unit)))))))'
        asked.write_text(f'{program.read_text()}{again}\n'
                         f'(focus "Account" (e. ("Paid" ("Bag" {bag}) {coins})) (r. (@ (answer (@apply r unit)))))\n')
        told = run([binary, "--quiet", "--lang", "tcalc", "--profile", "observe=run;budget=30000000", asked]).stdout
        states, cost, finished = re.search(r"\(states (\d+)\) \(work (\d+)\) \(finished (\w+)\)", told).groups()
        # One communication and one resumption per coin, plus the entry state.
        assert finished == "true" and int(states) == 2 * n + 1, (str(asked), told[-300:])
        last = [line for line in told.splitlines() if line.startswith("(state ")][-1]
        assert last.count('("Done")') == n and '("Coin"' not in last, last
        spent.append(int(cost))
    assert spent[1] <= 16 * spent[0], f"twice as many messages cost {spent[1]} units instead of {spent[0]}"
    print(f"{6} messages that pay cost {spent[0]} units, {12} of them {spent[1]}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--count", type=int, default=40, help="random languages")
    parser.add_argument("--seed", type=int, default=20261226)
    parser.add_argument("--backwards", action="store_true",
                        help="expect the last condition to be paid first, so that the check has to fail")
    options = parser.parse_args()
    binary, work = options.cetta.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    told = run([binary, "--no-results", HERE / "purse_layers.metta"])
    (work / "purse_layers.out").write_text(told.stdout)
    expected = (HERE / "purse_layers.expected").read_text()
    assert told.returncode == 0 and told.stdout == expected, (
        [pair for pair in zip(told.stdout.splitlines(), expected.splitlines()) if pair[0] != pair[1]][:3],
        len(told.stdout), len(expected), told.stderr[-400:])
    print(f"purse_layers.metta: {len(expected.splitlines())} lines as expected.")
    check_equations(binary, work)
    check_random(binary, work, options.count, options.seed, options.backwards)
    check_growth(binary, work)


if __name__ == "__main__":
    main()
