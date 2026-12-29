#!/usr/bin/env python3
"""Compare the short forms of a clause with the same thing written out.

The theories of short_forms.metta have the answers of short_forms.expected. After them come random inferences without
declarations. What such an inference means is worked out here: which binders each name mentions, below which of them a
condition is asked, and which world is handed on. Written out, with every name declared and every condition below its
binders, it has to make the same program. Those that leave out a world which nothing gives them have to be refused."""

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

LANGUAGE = """  Theory Language {
    Types { Term; Name; World; }
    Terms {
      Here . Name ::= "here";
      Key . Term ::= "key";
      Var . Term ::= Name;
      App . Term ::= Term Term;
      Lam . Term ::= "lam" x:Name "." ^x.Term;
      Two . Term ::= "two" x:Name y:Name "." ^x.^y.Term;
    }
    Judgments {
      safe(Term);  same(Term, Term);  finds(Term) -> (Term);
      reads([W:World], Term) -> (Term);  steps([W:World], Term) -> ([V:World], Term);
      closed(Term);  stuck([W:World], Term) -> (Term);
    }
  }
"""
# Of each judgment the number of its inputs and that of all its arguments, and whether it is asked in a world and changes it
JUDGMENTS = {"safe": (1, 1, False, False), "same": (2, 2, False, False), "finds": (1, 2, False, False),
             "reads": (1, 2, True, False), "steps": (1, 2, True, True), "closed": (1, 1, False, False), "stuck": (1, 2, True, False)}
AFTER_NOT = "closed", "stuck"       # no conclusion has these, so that nothing before not leads back to itself
SORTS = {"s": "Term", "t": "Term", "u": "Term", "v": "Term", "a": "Name", "b": "Name"}


# ---- terms ----
# A term is ("name", X) for a variable or a binder, or (CONSTRUCTOR, ARGUMENT, ..), and (CONSTRUCTOR, BINDERS, BODY) for a
# body below binders. A call is (JUDGMENT, TERMS), a condition a call or ("not", CALL).

BINDS = {"Lam": 1, "Two": 2}


def written(term, name=lambda x, scope: x, scope=()):
    """The text of a term. NAME writes a name below the binders of SCOPE, which has the innermost one first."""
    if term[0] == "name": return name(term[1], scope)
    if term[0] in BINDS:
        return f"({term[0]} {''.join(f'^{x}.' for x in term[1])}{written(term[2], name, (*reversed(term[1]), *scope))})"
    return f"({' '.join([term[0], *(written(part, name, scope) for part in term[1:])])})"


def places(term, scope=()):
    """Every name of a term with the binders around it, the innermost first"""
    if term[0] == "name": yield term[1], scope
    elif term[0] in BINDS: yield from places(term[2], (*reversed(term[1]), *scope))
    else:
        for part in term[1:]: yield from places(part, scope)


def binders(term):
    if term[0] == "name": return set()
    if term[0] in BINDS: return set(term[1]) | binders(term[2])
    return set().union(*(binders(part) for part in term[1:]))


# ---- random clauses ----

@dataclass
class Clause:
    conditions: list
    conclusion: tuple


def random_term(draw, homes, scope, sort, depth):
    """HOMES says which binders each name wants around it. A name stands only there, so most clauses make sense."""
    if sort == "Name":
        here = [("Here",)] + [("name", x) for x in scope] * 3
        return draw.choice(here + [("name", x) for x, home in homes.items() if SORTS[x] == "Name" and home <= set(scope)])
    names = [("name", x) for x, home in homes.items() if SORTS[x] == "Term" and home <= set(scope)]
    if depth == 0 or draw.random() < .15: return draw.choice(names * 4 + [("Key",)])
    fresh = [x for x in "xyz" if x not in scope]
    kinds = ["App", "App", "Var"] + ["Lam"] * (2 if fresh else 0) + ["Two"] * (len(fresh) > 1)
    kind = draw.choice(kinds)
    if kind == "Var": return "Var", random_term(draw, homes, scope, "Name", 0)
    if kind in BINDS:
        own = tuple(draw.sample(fresh, BINDS[kind]))
        return kind, own, random_term(draw, homes, (*reversed(own), *scope), "Term", depth - 1)
    return "App", random_term(draw, homes, scope, "Term", depth - 1), random_term(draw, homes, scope, "Term", depth - 1)


def random_clause(draw):
    homes = {x: set(draw.sample("xyz", draw.choice((0, 1, 1, 2)))) for x in SORTS}
    def call(judgment, scope):
        return judgment, [random_term(draw, homes, scope, "Term", draw.choice((1, 2, 2, 3))) for _ in range(JUDGMENTS[judgment][1])]
    positive = [judgment for judgment in JUDGMENTS if judgment not in AFTER_NOT]
    conclusion = call(draw.choice(positive), ())
    around = set().union(*map(binders, conclusion[1]))
    given = {x for term in conclusion[1][:JUDGMENTS[conclusion[0]][0]] for x, _ in places(term)} | around
    conditions = []
    for _ in range(draw.choice((0, 1, 1, 2, 3))):
        scope = tuple(x for x in "xyz" if x in around)
        judgment, terms = call(draw.choice(AFTER_NOT), scope)
        inputs = terms[:JUDGMENTS[judgment][0]]
        if draw.random() < .3 and {x for term in inputs for x, _ in places(term)} <= given:     # not asks about known terms only
            conditions.append(("not", (judgment, inputs)))
        else: conditions.append(call(draw.choice(positive), scope))
    return Clause(conditions, conclusion)


# ---- what a clause means ----

class Unclear(Exception):
    """The clause has to be refused: a name is bound and free, or its place does not have the binders that it mentions."""


class Refused(Exception):
    """A world is left out that nothing hands on."""


class Reading:
    def __init__(self, clause):
        self.clause = clause
        ends = [place for term in clause.conclusion[1] for place in places(term)]
        self.named = set().union(*map(binders, clause.conclusion[1]))   # a condition that names such a binder means it
        ends = [(x, scope) for x, scope in ends if x not in scope]
        if self.named & {x for x, _ in ends}: raise Unclear
        self.known = self.highest(ends)
        while not self.all_asked(): pass

    @staticmethod
    def highest(found):
        """The binders around each name at its highest place, the first of several"""
        out = {}
        for x, scope in found:
            if x not in out or len(scope) < len(out[x]): out[x] = scope
        return out

    def all_asked(self):
        """Ask the conditions, each when the names at its inputs are known, and learn where the names stand that they find.
        If one stands higher than before, a condition can have been asked at the wrong place: then begin again."""
        self.seen, waiting = dict(self.known), list(self.clause.conditions)
        def unknown(condition):
            return [x for term in self.inputs(condition) for x, scope in places(term) if x not in {*scope, *self.named, *self.seen}]
        while waiting:
            at = next((i for i, condition in enumerate(waiting) if not unknown(condition)), 0)
            condition = waiting.pop(at)
            for x in unknown(condition): self.seen[x] = ()      # nothing has found it: it stands outside of all binders
            if condition[0] == "not": continue
            new, outputs = self.missing(self.inputs(condition)), condition[1][JUDGMENTS[condition[0]][0]:]
            found = self.highest([(x, scope) for term in outputs for x, scope in places(term, new) if x not in {*scope, *self.named}])
            for x, scope in found.items():
                if x in self.seen and len(scope) < len(self.seen[x]):
                    self.known[x] = scope
                    return False
            self.seen = {**found, **self.seen}
        return True

    def mentions(self, name):
        return self.seen.get(name, ())

    def inputs(self, condition):
        judgment, terms = condition
        return terms[1] if judgment == "not" else terms[:JUDGMENTS[judgment][0]]

    @staticmethod
    def meant(wanted, around):
        """Which of the binders around a place are those that a name mentions: the ones with the same names. If there are none,
        they are counted from the outside, provided that no name stands at two distances. Or None"""
        if set(wanted) <= set(around): return wanted
        further = len(around) - len(wanted)
        if further < 0 or len({*around}) < len(around) or any(x in around and around.index(x) != i + further for i, x in enumerate(wanted)):
            return None
        return around[further:]

    def missing(self, terms):
        """The binders below which a condition is asked, the innermost first"""
        new = ()
        for term in terms:
            for x, scope in places(term):
                if x in scope: continue
                wanted = (x,) if x in self.named else self.mentions(x)
                if (x not in (*scope, *new)) if x in self.named else self.meant(wanted, (*scope, *new)) is None:
                    new = (*(y for y in wanted if y not in (*scope, *new)), *new)
        return new

    def name(self, x, scope):
        if x in scope: return x
        binders_here = self.meant(self.mentions(x), scope)
        if binders_here is None: raise Unclear
        return f"?{x}[{', '.join(reversed(binders_here))}]" if binders_here else x

    # ---- the world ----
    def worlds(self):
        """The world of each condition before and after it, and those of the conclusion"""
        _, _, asked, changed = JUDGMENTS[self.clause.conclusion[0]]
        world, out, later = "W", [], False
        for condition in self.clause.conditions:
            _, _, here, changes = JUDGMENTS[condition[1][0] if condition[0] == "not" else condition[0]]
            changes = changes and condition[0] != "not"
            later = later or here and world == "V"
            out.append((world if here else None, "V" if changes else None))
            if changes: world = "V"
        if not asked and any(before for before, _ in out): raise Refused("a condition leaves out what the conclusion does not hand on to it")
        if later: raise Refused("a condition changes what a later one leaves out")
        if world == "V" and not changed: raise Refused("a condition changes what the conclusion does not hand on")
        return out, ("W" if asked else None, world if changed else None)

    def call(self, judgment, terms, worlds, scope=()):
        inputs = JUDGMENTS[judgment][0]
        texts = [written(term, self.name, scope) for term in terms]
        before, after = ([world] if world else [] for world in worlds)
        return f"{judgment}({', '.join([*before, *texts[:inputs], *after, *texts[inputs:]])})"

    def in_full(self):
        """The clause with every name declared and every condition below its binders"""
        around, (before, after) = self.worlds()
        asked = []
        for condition, worlds in zip(self.clause.conditions, around):
            new = self.missing(self.inputs(condition))
            text = f"not {self.call(*condition[1], (worlds[0], None), new)}" if condition[0] == "not" else self.call(*condition, worlds, new)
            for x in new: text = f"fresh {x}:Name in {{ {text} }}"
            asked.append(text)
        told = self.call(*self.clause.conclusion, (before, after))
        text = " ".join([*asked, told])
        names = [x for x in SORTS if re.search(rf"(?<![\w^]){x}(?!\w)", text)]
        declared = [f"{x}:{'Name -> ' * len(self.mentions(x))}{SORTS[x]}" for x in names]
        declared += [f"{world}:World" for world in "WV" if re.search(rf"\b{world}\b", text)]
        return (f"({', '.join(declared)}): " if declared else ": ") + (f"if {', '.join(asked)} then {told};" if asked else f"{told};")


def in_short(clause):
    def call(judgment, terms): return f"{judgment}({', '.join(map(written, terms))})"
    asked = [f"not {call(*condition[1])}" if condition[0] == "not" else call(*condition) for condition in clause.conditions]
    return ": " + (f"if {', '.join(asked)} then {call(*clause.conclusion)};" if asked else f"{call(*clause.conclusion)};")


# ---- the engine ----

def compiled(binary, module, theories, work):
    script = work / "random_forms.metta"
    asked = "".join(f"!(println! (theory {json.dumps(name)} (gslt:compile-transform {json.dumps(str(module))} {json.dumps(name)} LNil)))\n"
                    for name in theories)
    script.write_text(f'!(import! &self "{ROOT}/lib/tcalc_gslt_transform.metta")\n{asked}')
    result = subprocess.run([binary, "--no-results", script], cwd=ROOT, capture_output=True, text=True)
    assert result.returncode == 0, result.stderr[-600:]
    parts = re.split(r'(?m)^\(theory "(\w+)" ', result.stdout)
    return dict(zip(parts[1::2], parts[2::2]))


def inferences(answer):
    """The inferences of a program by their names, each with its declarations in alphabetical order"""
    text = re.search(r'\(Compiled \d+ \d+ "((?:[^"\\]|\\.)*)"', answer, re.S)
    assert text, answer[:900]
    out = {}
    for line in text[1].replace('\\"', '"').replace("\\n", "\n").splitlines():
        if not line.startswith("(infer "): continue
        name, rest = re.match(r"\(infer (\w+) (.*)", line).groups()
        declared = []
        if rest.startswith("(("):
            depth = 0
            for end, character in enumerate(rest):
                depth += {"(": 1, ")": -1}.get(character, 0)
                if depth == 0: break
            declared, rest = sorted(re.findall(r'\(\$\w+ (?:"\w+"|\([^$]*?\)+)(?=\)| )', rest[:end + 1])), rest[end + 1:]
        out[name] = declared, rest.strip()
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--clauses", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261226)
    options = parser.parse_args()
    binary, work = options.cetta.resolve(), options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    result = subprocess.run([binary, "--no-results", HERE / "short_forms.metta"], cwd=ROOT, capture_output=True, text=True)
    (work / "short_forms.out").write_text(result.stdout)
    said, wanted = result.stdout.splitlines(), (HERE / "short_forms.expected").read_text().splitlines()
    assert result.returncode == 0 and said == wanted, (
        [pair for pair in zip(said, wanted) if pair[0] != pair[1]][:3], len(said), len(wanted), result.stderr[-400:])

    draw, right, wrong = random.Random(options.seed), [], []
    while len(right) < options.clauses or len(wrong) < options.clauses // 5:
        clause = random_clause(draw)
        try: right.append((in_short(clause), Reading(clause).in_full()))
        except Refused as why: wrong.append((in_short(clause), str(why)))
        except Unclear: pass
    right, wrong = right[:options.clauses], wrong[:options.clauses // 5]
    size, theories = 25, []
    def theory(name, clauses):
        theories.append(f"  Theory {name} {{\n    Language\n    Inferences {{\n"
                        + "".join(f"      R{i}{text}\n" for i, text in clauses) + "    }\n  }\n")
        return name
    numbered = list(enumerate(right))
    names = [(theory(f"Short{k}", [(i, short) for i, (short, _) in numbered[k:k + size]]),
              theory(f"Full{k}", [(i, full) for i, (_, full) in numbered[k:k + size]])) for k in range(0, len(right), size)]
    refused = theory("Refused", [(i, short) for i, (short, _) in enumerate(wrong)])
    module = work / "random_forms.module"
    module.write_text(f"Module RandomForms {{\n{LANGUAGE}{''.join(theories)}}}\n")
    answers = compiled(binary, module, [*(name for pair in names for name in pair), refused], work)

    seen = Counter()
    for short, full in names:
        ours, theirs = inferences(answers[short]), inferences(answers[full])
        assert ours.keys() == theirs.keys(), (short, ours.keys() ^ theirs.keys())
        for name in ours:
            i = int(name[1:])
            assert ours[name] == theirs[name], f"{module}\nR{i}{right[i][0]}\nR{i}{right[i][1]}\n{ours[name]}\n{theirs[name]}"
            seen.update({"below binders": "fresh " in right[i][1], "in a world": "W:World" in right[i][1],
                         "in one that changes": "V:World" in right[i][1], "with a function": "->" in right[i][1]})
    for i, (short, why) in enumerate(wrong):
        assert re.search(rf'\("[^"]*{re.escape(why)}[^"]*" \("R{i}" ', answers[refused]), f"R{i}{short}\n{why}\n{answers[refused][:1500]}"
    print(f"short_forms.metta: {len(wanted)} lines as expected. {len(right)} random inferences are the same written out, "
          f"{seen['with a function']} with names that mention binders, {seen['below binders']} with conditions below binders, "
          f"{seen['in a world']} in a world, {seen['in one that changes']} of them in one that changes; "
          f"{len(wrong)} are refused.")


if __name__ == "__main__":
    main()
