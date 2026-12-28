#!/usr/bin/env python3
"""Random typed theories and questions about them, for tcalc_random_questions.c.

random_theories.py SEED FOLDER [values]   writes theory.tcalc, other.tcalc, extra.tcalc and questions.txt

A theory has one to three sorts, constructors with fields (terms, abstractions, structural collections),
declared collections (bag, set, vector; with and without flattening and a unit), permissions to rewrite
below constructors, rewrites and equations with patterns, remainders, applied parameters, bare sides and
premises, and sometimes a cancellation law. The other theory has the same constructors under other laws,
places and rules. The extra text declares further constructors and laws for constructors that the
questions already mention. With "values" the theory also has rules whose result names a parameter that
only a premise (inhabited SORT TERM) supplies, and questions about their steps; nothing else changes."""
import json
import random
import re
import sys
from pathlib import Path

KINDS = {"bag": "HashBag", "set": "HashSet", "vec": "Vec"}


def q(name):
    return json.dumps(name)


class Theory:
    def __init__(self, rng):
        self.rng = rng
        self.sorts = [f"S{i}" for i in range(rng.choice([1, 1, 2, 2, 3]))]
        self.plain = {}       # head -> (fields, sort); a field is ("term", S), ("body", D, C) or ("many", kind, S)
        self.many = {}        # head -> (kind, sort, flatten, unit)
        for s in self.sorts:
            for i in range(rng.randint(2, 4)):
                self.plain[f"K{i}{s}"] = ([], s)
        for i in range(rng.randint(2, 5)):
            fields = []
            for _ in range(rng.choice([1, 1, 2, 2, 3])):
                roll = rng.random()
                if roll < 0.68:
                    fields.append(("term", self.sort()))
                elif roll < 0.86:
                    fields.append(("body", self.sort(), self.sort()))
                else:
                    fields.append(("many", rng.choice(list(KINDS)), self.sort()))
            self.plain[f"F{i}"] = (fields, self.sort())
        for i in range(rng.choice([0, 0, 1, 1, 2])):
            self.many[f"C{i}"] = self.law(self.sort())
        self.text_sort = self.sort() if rng.random() < 0.4 else None
        self.integer_sort = self.sort() if rng.random() < 0.3 else None
        if self.integer_sort == self.text_sort:
            self.integer_sort = None
        self.dependent = rng.random() < 0.3
        self.late = {f"L{i}": ([("term", self.sort())] if rng.random() < 0.6 else [], self.sort())
                     for i in range(rng.randint(1, 3))}
        self.late_many = {f"M{i}": self.law(self.sort()) for i in range(rng.randint(0, 2))}

    def sort(self):
        return self.rng.choice(self.sorts)

    def law(self, sort):
        rng = self.rng
        flatten = rng.random() < 0.6
        unit = rng.choice([h for h, (f, s) in self.plain.items() if not f and s == sort]) if rng.random() < 0.6 else None
        return rng.choice(list(KINDS)), sort, flatten, unit

    # ---- terms ----------------------------------------------------------------
    def term(self, sort, depth, env=(), strange=0.0):
        rng = self.rng
        if strange and rng.random() < strange:
            roll = rng.random()
            if roll < 0.3:
                return self.term(self.sort(), depth, env)
            if roll < 0.5:
                return f'({q("Unknown")})'
            if roll < 0.7:
                return f'((Free {q(sort)}) {q(rng.choice("ab"))})'
            if roll < 0.85:
                return q("text")
            return str(rng.randint(-2, 9))
        bound = [name for name, s in env if s == sort]
        if bound and rng.random() < 0.45:
            return rng.choice(bound)
        if sort == self.text_sort and rng.random() < 0.1:
            return q(rng.choice(["t", "u"]))
        if sort == self.integer_sort and rng.random() < 0.1:
            return str(rng.randint(0, 3))
        if depth > 0 and rng.random() < 0.1:
            domain = self.sort()
            name = f"b{len(env)}"
            return (f"(@apply ({name}. {self.term(sort, depth - 1, env + ((name, domain),), strange)}) "
                    f"{self.term(domain, depth - 1, env, strange)})")
        many = [h for h, law in {**self.many, **self.late_many}.items() if law[1] == sort]
        if many and depth > 0 and rng.random() < 0.5:
            head = rng.choice(many)
            return self.carrier(q(head), sort, depth, env, strange)
        heads = [h for h, (f, s) in self.plain.items() if s == sort and (depth > 0 or not f)]
        if strange:
            heads += [h for h, (f, s) in self.late.items() if s == sort and (depth > 0 or not f)]
        if depth > 0 and rng.random() < 0.75:
            heads = [h for h in heads if h[0] == "F"] or heads
        head = rng.choice(heads)
        fields = {**self.plain, **self.late}[head][0]
        return "(" + " ".join([q(head)] + [self.field(f, depth - 1, env, strange) for f in fields]) + ")"

    def closed(self, head):
        """A constructor on nullary fields, for tables of facts."""
        nullary = {s: [h for h, (f, t) in self.plain.items() if not f and t == s] for s in self.sorts}
        return "(" + " ".join([q(head)] + [f"({q(self.rng.choice(nullary[f[1]]))})" for f in self.plain[head][0]]) + ")"

    def carrier(self, head, sort, depth, env, strange):
        members = [self.term(sort, depth - 1, env, strange) for _ in range(self.rng.choice([0, 1, 2, 2, 3, 4]))]
        if members and self.rng.random() < 0.3:
            members.append(self.rng.choice(members))
        return "(" + " ".join([head] + members) + ")"

    def field(self, field, depth, env, strange):
        if field[0] == "term":
            return self.term(field[1], depth, env, strange)
        if field[0] == "body":
            name = f"b{len(env)}"
            return f"({name}. {self.term(field[2], depth, env + ((name, field[1]),), strange)})"
        return self.carrier(f"({KINDS[field[1]]} {q(field[2])})", field[2], max(depth, 1), env, strange)

    # ---- patterns: variables maps a name to its sort, ("body", D, C) or ("many", carrier, S) ----
    def pattern(self, sort, depth, variables, env=(), bare=0.4):
        rng = self.rng
        if rng.random() < bare:
            if env:
                if rng.random() < 0.8:
                    names = [n for n, _ in env]
                    chosen = rng.sample(names, rng.randint(1, len(names)))
                    key = ("body", tuple(dict(env)[n] for n in chosen), sort)
                    known = [v for v, k in variables.items() if k == key]
                    name = rng.choice(known) if known and rng.random() < 0.3 else f"$f{len(variables)}"
                    variables[name] = key
                    return f"(@apply {name} {' '.join(chosen)})"
            known = [v for v, k in variables.items() if k == sort]
            name = rng.choice(known) if known and rng.random() < 0.25 else f"$v{len(variables)}"
            variables[name] = sort
            return name
        many = [h for h, law in self.many.items() if law[1] == sort]
        if many and depth > 0 and rng.random() < 0.55:
            return self.carrier_pattern(rng.choice(many), None, sort, depth, variables, env)
        heads = [h for h, (f, s) in self.plain.items() if s == sort and (depth > 0 or not f)]
        if depth > 0:
            heads = [h for h in heads if h[0] == "F"] * 3 + heads
        head = rng.choice(heads)
        parts = [q(head)]
        for field in self.plain[head][0]:
            if field[0] == "term":
                parts.append(self.pattern(field[1], depth - 1, variables, env, 0.6))
            elif field[0] == "body":
                name = f"b{len(env)}"
                parts.append(f"({name}. {self.pattern(field[2], depth - 1, variables, env + ((name, field[1]),), 0.7)})")
            else:
                parts.append(self.carrier_pattern(None, field, field[2], max(depth, 1), variables, env))
        return "(" + " ".join(parts) + ")"

    def carrier_pattern(self, head, field, sort, depth, variables, env):
        rng = self.rng
        if field and rng.random() < 0.3 and not env:
            name = f"$c{len(variables)}"
            variables[name] = ("many", KINDS[field[1]], sort)
            return name
        parts = [q(head) if head else f"({KINDS[field[1]]} {q(field[2])})"]
        for _ in range(rng.choice([0, 1, 1, 2, 2])):
            parts.append(self.pattern(sort, depth - 1, variables, env, 0.5))
        if rng.random() < 0.6 and not env:
            name = f"$r{len(variables)}"
            variables[name] = ("many", KINDS[self.many[head][0] if head else field[1]], sort)
            parts.append(f"(@rest {name})")
        return "(" + " ".join(parts) + ")"

    def result(self, sort, depth, variables, env=()):
        rng = self.rng
        bound = [name for name, s in env if s == sort]
        if bound and rng.random() < 0.4:
            return rng.choice(bound)
        same = [v for v, k in variables.items() if k == sort]
        if same and rng.random() < 0.6:
            return rng.choice(same)
        applied = [(v, k) for v, k in variables.items() if k[0] == "body" and k[2] == sort]
        if applied and depth > -2 and rng.random() < 0.7:
            name, kind = rng.choice(applied)
            return f"(@apply {name} {' '.join(self.result(d, depth - 1, variables, env) for d in kind[1])})"
        many = [h for h, law in self.many.items() if law[1] == sort]
        if many and depth > 0 and rng.random() < 0.5:
            head = rng.choice(many)
            return self.carrier_result(q(head), KINDS[self.many[head][0]], sort, depth, variables, env)
        heads = [h for h, (f, s) in self.plain.items() if s == sort and (depth > 0 or not f)]
        head = rng.choice(heads)
        parts = [q(head)]
        for field in self.plain[head][0]:
            if field[0] == "term":
                parts.append(self.result(field[1], depth - 1, variables, env))
            elif field[0] == "body":
                name = f"b{len(env)}"
                parts.append(f"({name}. {self.result(field[2], depth - 1, variables, env + ((name, field[1]),))})")
            else:
                parts.append(self.carrier_result(f"({KINDS[field[1]]} {q(field[2])})", KINDS[field[1]], field[2],
                                                 max(depth, 1), variables, env))
        return "(" + " ".join(parts) + ")"

    def carrier_result(self, head, kind, sort, depth, variables, env):
        rng = self.rng
        parts = [head] + [self.result(sort, depth - 1, variables, env) for _ in range(rng.choice([0, 1, 1, 2]))]
        rests = [v for v, k in variables.items() if k == ("many", kind, sort)]
        if rests and rng.random() < 0.8:
            parts.append(f"(@rest {rng.choice(rests)})")
        return "(" + " ".join(parts) + ")"

    # ---- rules ------------------------------------------------------------------
    def premises(self, variables):
        rng = self.rng
        out = []
        for _ in range(rng.choice([1, 1, 2])):
            roll = rng.random()
            sort = self.sort()
            if roll < 0.55:
                source = self.result(sort, 1, variables)
                new = {}
                target = self.pattern(sort, 1, new, (), 0.7)
                # Repeated premise outputs may constrain one another only
                # at the same sort, including abstraction and carrier fields.
                prefix = "$p"
                while any(variables.get(prefix + v[1:], kind) != kind for v, kind in new.items()):
                    prefix += "p"
                target = target.replace("$", prefix)
                variables.update({prefix + v[1:]: kind for v, kind in new.items()})
                out.append(f"(step {q(sort)} {source} {target})")
            elif roll < 0.7:
                out.append(f'(relation "ok" (sorts {q(sort)}) {self.result(sort, 1, variables)})')
            elif roll < 0.85:
                rests = [(v, k) for v, k in variables.items() if k[0] == "many"]
                if not rests:
                    continue
                name, kind = rng.choice(rests)
                inner = rng.choice([f'(relation "ok" (sorts {q(kind[2])}) x)', f"(step {q(kind[2])} x {self.term(kind[2], 0)})"])
                out.append(f"(each ({kind[1]} {q(kind[2])}) {name} (x. {inner}))")
            else:
                domain = self.sort()
                body = self.result(sort, 1, variables, (("n0", domain),))
                target = self.term(sort, 1, (("n0", domain),))
                out.append(f"(scope (sorts {q(domain)}) (n0. (step {q(sort)} {body} {target})))")
        return f" (when {' '.join(out)})" if out else ""

    def rule(self, name, equation):
        rng = self.rng
        variables = {}
        sort = self.sort()
        left = self.pattern(sort, 2, variables, (), 0.12)
        guard = self.premises(variables) if rng.random() < 0.3 else ""
        right = self.result(sort, 2, variables)
        if equation:
            if rng.random() < 0.3:
                left, right = right, left
            return f"(equation {q(name)} (at {q(sort)} {left} = {right}{guard}))"
        return f"(rewrite {q(name)} (at {q(sort)} {left} ~> {right}{guard}))"

    def value_rules(self):
        """Rules with a parameter that their left side does not have, and steps by them to ask for."""
        rng = self.rng
        rules, asked = [], []
        simple = [h for h, (f, s) in self.plain.items() if all(p[0] == "term" for p in f)]
        for i in range(rng.choice([1, 1, 2, 3])):
            head = rng.choice([h for h in simple if h[0] == "F"] * 2 + simple)
            fields, sort = self.plain[head]
            variables = {f"$v{k}": f[1] for k, f in enumerate(fields)}
            left = "(" + " ".join([q(head), *variables]) + ")"
            premises = []
            for k in range(rng.choice([1, 1, 1, 2])):
                name, target = f"$o{k}", self.sort()
                around = [h for h in simple if h[0] == "F" and self.plain[h][1] == target]
                if around and rng.random() < 0.3:
                    outer = rng.choice(around)
                    inner = {f"{name}{j}": f[1] for j, f in enumerate(self.plain[outer][0])}
                    variables.update(inner)
                    premises.append(f"(inhabited {q(target)} ({' '.join([q(outer), *inner])}))")
                else:
                    variables[name] = target
                    premises.append(f"(inhabited {q(target)} {name})")
                    if rng.random() < 0.25:
                        variables[f"$p{k}"] = target
                        premises.append(f"(step {q(target)} {name} $p{k})")
            right = self.result(sort, 2, variables)
            equation = rng.random() < 0.2
            rules.append(f"({'equation' if equation else 'rewrite'} {q(f'V{i}')} (at {q(sort)} {left} "
                         f"{'=' if equation else '~>'} {right} (when {' '.join(premises)})))")
            for _ in range(2):
                values = {name: self.term(s, 1) for name, s in variables.items()}
                source, result = (re.sub(r"\$\w+", lambda m: values[m.group()], side) for side in (left, right))
                relation = "=" if equation else rng.choice(["~>", "~>", "~>*"])
                asked.append(f"(prove {q(sort)} {source} {relation} {result})")
                asked.append(f"({rng.choice(['outgoing', 'successors', 'derivations', 'reachable'])} {q(sort)} {source})")
        return rules, asked

    def text(self, rules):
        rng = self.rng
        out = ["(step one)", "(native-binder lam)"]
        self.many = {h: self.law(law[1]) if rng.random() < 0.6 else law for h, law in self.many.items()} \
            if rules > 0 and getattr(self, "written", False) else self.many
        self.written = True
        for head, (kind, sort, flatten, unit) in self.many.items():
            out.append(self.law_text(head, kind, sort, flatten, unit))
        for head, (fields, sort) in self.plain.items():
            out += self.constructor_text(head, fields, sort)
        for head, law in self.many.items():
            out.append(f"(result-sort {q(head)} {q(law[1])})")
            out.append(f"(congruence {q(head)} each {q(law[1])})")
        for head, (fields, sort) in self.plain.items():
            for i, field in enumerate(fields):
                if rng.random() < 0.6 and field[0] == "term":
                    out.append(f"(context {q(head)} {i})")
                elif rng.random() < 0.5 and field[0] == "body":
                    out.append(f"(context {q(head)} {i} (body {q(field[1])}))")
        for head in self.many:
            if rng.random() < 0.7:
                out.append(f"(context {q(head)} each)")
        if self.dependent:
            out += ['(telescope "Zero" (result "N"))', '(telescope "Succ" (Pi "N" (x. (result "N"))))',
                    '(telescope "FZ" (Pi "N" (n. (result ("Fin" ("Succ" n))))))',
                    '(telescope "FS" (Pi "N" (n. (Pi ("Fin" n) (i. (result ("Fin" ("Succ" n))))))))']
            if rng.random() < 0.8:
                out.append('(context "FS" 1)')
            size = rng.randint(1, 3)
            left, right = self.finite(size, 0), self.finite(size, 0)
            out.append(f'(rewrite "D" (at {self.fin_sort(size)} {left} ~> {right}))')
        for i in range(rules):
            out.append(self.rule(f"R{i}", False))
        for i in range(rng.choice([0, 0, 1, 1, 2])):
            out.append(self.rule(f"E{i}", True))
        unary = [h for h, (f, s) in self.plain.items() if len(f) == 1 and f[0][0] == "term" and f[0][1] == s]
        if len(unary) > 1 and rng.random() < 0.6:
            outer, inner = rng.sample(unary, 2)
            if self.plain[outer][1] == self.plain[inner][1]:
                out.append(f"(equation {q('Cancel')} ({q(outer)} ({q(inner)} $x)) = $x)")
        known = [h for h, (f, s) in self.plain.items() if s == self.sorts[0] and all(p[0] == "term" for p in f)]
        tuples = " ".join(f"(tuple {self.closed(rng.choice(known))})" for _ in range(rng.randint(0, 3)))
        out.append(f'(relation-table "ok" (sorts {q(self.sorts[0])}) {tuples})')
        signature = [f"(String {q(self.text_sort)})"] * bool(self.text_sort) + \
                    [f"(Integer {q(self.integer_sort)})"] * bool(self.integer_sort)
        if rng.random() < 0.8:
            out.append("(object-signature" + "".join(" " + part for part in signature) + ")")
        return "\n".join(out) + "\n"

    @staticmethod
    def law_text(head, kind, sort, flatten, unit):
        return (f"(collection {q(head)} {kind} (rest ({KINDS[kind]} {q(sort)})) (sort {q(sort)})"
                f"{' flatten' if flatten else ''}{f' (unit ({q(unit)}))' if unit else ''})")

    @staticmethod
    def constructor_text(head, fields, sort):
        out = [f"(result-sort {q(head)} {q(sort)})"]
        for i, field in enumerate(fields):
            if field[0] == "term":
                out.append(f"(congruence {q(head)} {i} {q(field[1])})")
            elif field[0] == "body":
                out.append(f"(congruence {q(head)} {i} (Arrow {q(field[1])} {q(field[2])}) (body {q(field[1])}))")
            else:
                out.append(f"(congruence {q(head)} {i} ({KINDS[field[1]]} {q(field[2])}))")
        return out

    def extra(self):
        out = []
        for head, (fields, sort) in self.late.items():
            out += self.constructor_text(head, fields, sort)
        for head, law in self.late_many.items():
            out.append(self.law_text(head, *law))
            out += [f"(result-sort {q(head)} {q(law[1])})", f"(congruence {q(head)} each {q(law[1])})"]
        return "\n".join(out) + "\n"

    # ---- dependent terms: "FS" n i has the sort Fin (n + 1) if i has the sort Fin n --------
    @staticmethod
    def number(n):
        return '("Zero")' if n == 0 else f'("Succ" {Theory.number(n - 1)})'

    def fin_sort(self, n):
        return f'("Fin" {self.number(n)})'

    def finite(self, n, strange):
        index = n - 1 + (self.rng.choice([-1, 1]) if self.rng.random() < strange else 0)
        index = max(index, 0)
        if n <= 1 or self.rng.random() < 0.3:
            return f'("FZ" {self.number(index)})'
        return f'("FS" {self.number(index)} {self.finite(n - 1, strange)})'

    def dependent_question(self):
        rng = self.rng
        size = rng.randint(1, 4)
        term = self.finite(size, rng.choice([0, 0.2]))
        sort = self.fin_sort(size if rng.random() < 0.8 else rng.randint(1, 4))
        kind = rng.choice(["formed", "formed", "canonical", "successors", "outgoing", "reachable", "prove"])
        return f"(prove {sort} {term} ~>* {self.finite(size, 0)})" if kind == "prove" else f"({kind} {sort} {term})"

    def shared_body(self):
        """One body below two abstractions, whose variables have other sorts."""
        rng = self.rng
        places = [(h, i, f, s) for h, (fields, s) in self.plain.items() for i, f in enumerate(fields) if f[0] == "body"]
        if not places:
            return []
        _, _, field, _ = rng.choice(places)
        body = self.term(field[2], 2, (("b0", field[1]),))
        out = []
        for head, at, other, sort in rng.sample(places, min(3, len(places))):
            parts = [f"(b0. {body})" if i == at else self.field(f, 0, (), 0) for i, f in enumerate(self.plain[head][0])]
            out.append(f"({rng.choice(['formed', 'formed', 'canonical'])} {q(sort)} ({q(head)} {' '.join(parts)}))")
        return out

    # ---- questions ----------------------------------------------------------------
    def question(self):
        rng = self.rng
        if self.dependent and rng.random() < 0.3:
            return self.dependent_question()
        strange = rng.choice([0, 0, 0, 0.08, 0.25])
        sort = self.sort()
        depth = rng.choice([1, 2, 2, 3, 3, 4])
        term = self.term(sort, depth, (), strange)
        kind = rng.choice(["canonical", "successors", "successors", "outgoing", "derivations", "reachable", "prove",
                           "prove", "state", "normal", "formed", "formed"])
        if kind in ("canonical", "successors", "outgoing", "derivations", "reachable"):
            goal = f"({kind} {q(sort)} {term})"
        elif kind == "prove":
            other = term if rng.random() < 0.3 else self.term(sort, rng.choice([0, 1, 2]), (), strange)
            goal = f"(prove {q(sort)} {term} {rng.choice(['~>', '~>', '~>*', '='])} {other})"
        elif kind == "formed":
            return f"(formed {q(sort)} {term})"
        else:
            return f"({kind} {term})"
        if kind != "canonical" and rng.random() < 0.15:
            goal = f"(compatible {goal})"
        elif kind != "canonical" and rng.random() < 0.12:
            given = f"(step {q(sort)} {self.term(sort, 1)} {self.term(sort, 1)})"
            goal = f"(under (premises {given}) {goal})"
        return goal


def main():
    seed, folder = int(sys.argv[1]), Path(sys.argv[2])
    rng = random.Random(seed)
    theory = Theory(rng)
    folder.mkdir(parents=True, exist_ok=True)
    text, asked = theory.text(rng.randint(2, 6)), []
    if "values" in sys.argv[3:]:
        theory.rng = random.Random(f"values {seed}")
        rules, asked = theory.value_rules()
        theory.rng = rng
        assert text.count('(relation-table "ok"') == 1
        text = text.replace('(relation-table "ok"', "\n".join([*rules, '(relation-table "ok"']))
    (folder / "theory.tcalc").write_text(text)
    questions = [theory.question() for _ in range(10)] + theory.shared_body() + asked
    (folder / "extra.tcalc").write_text(theory.extra())
    (folder / "other.tcalc").write_text(theory.text(rng.randint(1, 5)))
    questions += [theory.question() for _ in range(4)]
    (folder / "questions.txt").write_text("\n".join(questions) + "\n")


if __name__ == "__main__":
    main()
