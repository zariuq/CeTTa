#!/usr/bin/env python3
"""Print a page of random rules about names.

random_name_rules.py MODULE FIRST COUNT

Theory R<seed> has one rule, for the seeds FIRST ... FIRST+COUNT-1. The rules have names below binders and
beside them, binders that hide each other, substitutions, rests of collections, freshness tests, steps, paths
and conditions for all members. Some names are declared, some are no plain words. modules/names/RandomRules
is such a page, with the theories that the formal definition reads."""
import random
import sys

LANGUAGE = """  Theory Words() {
    Types { Name; Term; }
    Terms {
      "A" . |- "a" : Term;
      "Ok" . |- "ok" : Term;
      "Var" . n:Name |- "var" n : Term;
      "Pair" . u:Term, v:Term |- "pair" u v : Term;
      "Lam" . ^x.p:[Name -> Term] |- "lam" p : Term;
      "Bind" . ^x.p:[Term -> Term] |- "bind" p : Term;
      "Two" . ^[x,y].p:[Name -> Name -> Term] |- "two" p : Term;
      "Bag" . xs:HashBag(Term) |- "bag" "{" xs sep("|") "}" : Term;
    }
    Judgments { related(Term); }
    Inferences { Same . u:Term |- related(u); }
  }
"""
SORTS = {"Term": ["p", "q", "r", "p'"], "Name": ["n", "m", "x", "α"], "HashBag(Term)": ["xs", "ys"]}
BINDERS = ["x", "y", "n", "z"]


class Rule:
    def __init__(self, seed):
        self.rng = random.Random(seed)
        self.used = {}

    def name(self, sort):
        """A name of the rule. Those that the rule already has are more frequent."""
        known = [n for n, s in self.used.items() if s == sort]
        name = self.rng.choice(known) if known and self.rng.random() < 0.6 else self.rng.choice(SORTS[sort])
        self.used.setdefault(name, sort)
        return name

    def variable(self, sort, scope):
        """A name that means this sort at a place below the binders of the scope, innermost last."""
        seen = dict(scope)
        bound = [n for n, s in seen.items() if s == sort]
        if bound and self.rng.random() < 0.6:
            return self.rng.choice(bound)
        name = self.name(sort)
        return name if seen.get(name, sort) == sort else self.rng.choice(bound or [None])

    def below(self, count, sort, depth, scope):
        names = self.rng.sample(BINDERS, count)
        return names, self.term(depth - 1, scope + [(n, sort) for n in names])

    def term(self, depth, scope=()):
        scope, roll = list(scope), self.rng.random()
        if depth <= 0 or roll < 0.3:
            if self.rng.random() < 0.3 and (name := self.variable("Name", scope)):
                return f'"Var"({name})'
            return (self.variable("Term", scope) if self.rng.random() < 0.85 else None) or self.rng.choice(['"A"()', '"Ok"()'])
        if roll < 0.55:
            return f'"Pair"({self.term(depth - 1, scope)}, {self.term(depth - 1, scope)})'
        if roll < 0.8:
            head, count, sort = self.rng.choice([("Lam", 1, "Name")] * 3 + [("Bind", 1, "Term"), ("Two", 2, "Name")])
            names, body = self.below(count, sort, depth, scope)
            return f'"{head}"(^{names[0] if count == 1 else "[" + ",".join(names) + "]"}.{body})'
        if roll < 0.9:
            members = [self.term(depth - 1, scope) for _ in range(self.rng.choice([0, 0, 1, 1, 2]))]
            rest = ["..." + self.name("HashBag(Term)")] if self.rng.random() < 0.8 else []
            return f'"Bag"({{{", ".join(members + rest)}}})'
        sort = self.rng.choice(["Name", "Name", "Term"])
        (name,), body = self.below(1, sort, depth, scope)
        value = self.variable(sort, scope) or '"A"()'
        return f"(subst ^{name}.{body} {value})"

    def premise(self, members=()):
        roll, tested = self.rng.random(), [("c", "Term")] if members else []
        if roll < 0.35:
            return f"{self.rng.choice([self.name('Name'), self.rng.choice(BINDERS)])} # {self.term(1, tested)}"
        if roll < 0.75:
            return f"{self.term(1, tested)} {'~>*' if roll > 0.65 else '~>'} {self.term(1, tested)}"
        if roll < 0.9 and not members:
            rest = self.name("HashBag(Term)")
            return f"forAll({rest}, c, {self.premise((rest,))})"
        return f"related({self.term(1, tested)})"

    def text(self):
        law = self.rng.random() < 0.15
        left = self.term(3)
        while not left.startswith('"'):
            left = self.term(3)
        right = self.term(2)
        premises = [self.premise() for _ in range(self.rng.choice([0, 1, 1, 1, 2, 2, 3]))]
        if law:
            premises = [p for p in premises if "~>" not in p and "related" not in p]
        declared = ", ".join(f"{n}:{s}" for n, s in self.used.items() if self.rng.random() < 0.35)
        rule = f'"Go" . {declared + " " if declared else ""}{"| " + ", ".join(premises) + " " if premises else ""}|- '
        return ("Equations", f"{rule}{left} = {right};") if law else ("Rewrites", f"{rule}{left} ~> {right};")


def page(module, seeds):
    rules = []
    for seed in seeds:
        block, rule = Rule(seed).text()
        rules.append(f"  Theory R{seed}() {{\n    Words()\n    {block} {{ {rule} }}\n  }}\n")
    return f"-- Random rules, see random_name_rules.py.\nModule {module} {{\n{LANGUAGE}{''.join(rules)}}}\n"


if __name__ == "__main__":
    print(page(sys.argv[1], range(int(sys.argv[2]), int(sys.argv[2]) + int(sys.argv[3]))), end="")
