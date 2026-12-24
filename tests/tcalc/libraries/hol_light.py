"""HOL Light's record of its inferences (hol_light_record.py), read again: what each inference concludes, and which ones the
named theorems need. Whether an inference is right is not asked here. The calculus decides it."""
from array import array
from collections import Counter
import sys

from session import Refused

sys.setrecursionlimit(1000000)
VARIABLE, CONSTANT, APPLICATION, ABSTRACTION, BOUND = range(5)


class Terms:
    """Types and terms by number, each once. A bound variable is its distance from its binder, so two terms are the same
    number exactly when HOL Light takes one for the other: up to the names of bound variables."""

    def __init__(self):
        self.sets, self.set_number, self.unions = [frozenset()], {frozenset(): 0}, {}         # finite sets, each once
        self.type_name, self.type_args, self.type_vars, self.type_number = [], [], [], {}     # a variable has no arguments, but None
        self.kind, self.number = bytearray(), {}
        self.a, self.b, self.type, self.free, self.tyfree = (array("i") for _ in range(5))
        self.names, self.name_number = [], {}
        self.bool = self.typ("bool", ())
        x = self.typ("A", None)
        self.general = {"=": self.fun(x, self.fun(x, self.bool))}                             # the general types of the constants

    def set(self, s):
        n = self.set_number.get(s)
        if n is None:
            n = self.set_number[s] = len(self.sets)
            self.sets.append(s)
        return n

    def union(self, i, j):
        if i == j or not j: return i
        if not i: return j
        n = self.unions.get((i, j))
        if n is None: n = self.unions[i, j] = self.set(self.sets[i] | self.sets[j])
        return n

    def typ(self, name, args):
        n = self.type_number.get((name, args))
        if n is None:
            n = self.type_number[name, args] = len(self.type_name)
            self.type_name.append(name), self.type_args.append(args)
            self.type_vars.append(self.set(frozenset([n]) if args is None else frozenset().union(*(self.sets[self.type_vars[t]] for t in args))))
        return n

    def fun(self, a, b): return self.typ("fun", (a, b))

    def by_name(self, types): return sorted(types, key=lambda y: self.type_name[y])

    def new(self, kind, a, b, type_, free, tyfree):
        key = a << 34 | b << 3 | kind
        n = self.number.get(key)
        if n is None:
            n = self.number[key] = len(self.kind)
            self.kind.append(kind), self.a.append(a), self.b.append(b), self.type.append(type_), self.tyfree.append(tyfree)
            self.free.append(self.set(frozenset([n])) if kind == VARIABLE else free)
        return n

    def leaf(self, kind, name, type_):
        """a variable or a constant, by the number of its name, or the bound variable at a distance"""
        return self.new(kind, name, type_, type_, 0, self.type_vars[type_])

    def called(self, kind, name, type_):
        n = self.name_number.get(name)
        if n is None:
            n = self.name_number[name] = len(self.names)
            self.names.append(name)
        return self.leaf(kind, n, type_)

    def app(self, f, x):
        n = self.number.get(f << 34 | x << 3 | APPLICATION)
        if n is not None: return n
        t = self.type[f]
        args = self.type_args[t]
        if self.type_name[t] != "fun" or args is None or args[0] != self.type[x]: raise Refused("an application whose types do not agree")
        return self.new(APPLICATION, f, x, args[1], self.union(self.free[f], self.free[x]), self.union(self.tyfree[f], self.tyfree[x]))

    def lam(self, type_, body):
        n = self.number.get(type_ << 34 | body << 3 | ABSTRACTION)
        if n is not None: return n
        return self.new(ABSTRACTION, type_, body, self.fun(type_, self.type[body]), self.free[body], self.union(self.type_vars[type_], self.tyfree[body]))

    def abstracted(self, v, body):
        """the abstraction of a term over the variable v"""
        if self.kind[v] != VARIABLE: raise Refused("an abstraction over something that is not a variable")
        seen = {}

        def go(n, depth):
            if v not in self.sets[self.free[n]]: return n
            r = seen.get((n, depth))
            if r is None:
                k = self.kind[n]
                if k == VARIABLE: r = self.leaf(BOUND, depth, self.type[n])
                elif k == APPLICATION: r = self.app(go(self.a[n], depth), go(self.b[n], depth))
                else: r = self.lam(self.a[n], go(self.b[n], depth + 1))
                seen[n, depth] = r
            return r
        return self.lam(self.type[v], go(body, 0))

    def changed(self, theta, types):
        """the function that puts the values of theta for its variables, or for its type variables, everywhere at once"""
        keys, free, seen = theta.keys(), self.tyfree if types else self.free, {}
        of_type = self.type_changed(theta) if types else lambda y: y

        def go(n):
            if keys.isdisjoint(self.sets[free[n]]): return n
            r = seen.get(n)
            if r is None:
                k = self.kind[n]
                if k == APPLICATION: r = self.app(go(self.a[n]), go(self.b[n]))
                elif k == ABSTRACTION: r = self.lam(of_type(self.a[n]), go(self.b[n]))
                else: r = self.leaf(k, self.a[n], of_type(self.b[n])) if types else theta[n]
                seen[n] = r
            return r
        return go

    def type_changed(self, theta):
        def go(y):
            args = self.type_args[y]
            if y not in seen: seen[y] = theta.get(y, y) if args is None else self.typ(self.type_name[y], tuple(map(go, args)))
            return seen[y]
        seen = {}
        return go

    def equation(self, left, right):
        y = self.type[left]
        return self.app(self.app(self.called(CONSTANT, "=", self.fun(y, self.fun(y, self.bool))), left), right)

    def sides(self, n):
        """(left, right) of an equation, otherwise None"""
        f = self.a[n]
        if self.kind[n] == APPLICATION and self.kind[f] == APPLICATION:
            e = self.a[f]
            if self.kind[e] == CONSTANT and self.names[self.a[e]] == "=": return self.b[f], self.b[n]
        return None

    def constants(self, n):
        """the names of the constants of a term"""
        seen, todo = {n}, [n]
        while todo:
            n = todo.pop()
            parts = {APPLICATION: (self.a[n], self.b[n]), ABSTRACTION: (self.b[n],)}.get(self.kind[n], ())
            todo += [x for x in parts if x not in seen]
            seen.update(parts)
        return {self.names[self.a[n]] for n in seen if self.kind[n] == CONSTANT}

    def parameters(self, constant):
        """the type variables of the general type of a constant, by name"""
        return self.by_name(self.sets[self.type_vars[self.general[constant]]])

    def instance(self, n):
        """the types at which a constant is taken, one for each of its parameters"""
        found, constant = {}, self.names[self.a[n]]

        def match(general, y):
            args, given = self.type_args[general], self.type_args[y]
            if args is None: same = found.setdefault(general, y) == y
            else: same = self.type_name[general] == self.type_name[y] and given is not None and len(args) == len(given)
            if not same: raise Refused(f"{constant} at a type that is no instance of its own")
            for pair in zip(args or (), given or ()): match(*pair)
        if constant not in self.general: raise Refused(f"the constant {constant} is not declared")
        match(self.general[constant], self.type[n])
        return [found[y] for y in self.parameters(constant)]

    def show_type(self, y):
        args = self.type_args[y] or ()
        if self.type_name[y] == "fun": return f"({self.show_type(args[0])}->{self.show_type(args[1])})"
        return f"({' '.join([self.type_name[y], *map(self.show_type, args)])})" if args else self.type_name[y]

    def show(self, n):
        k = self.kind[n]
        if k == APPLICATION: return f"({self.show(self.a[n])} {self.show(self.b[n])})"
        if k == ABSTRACTION: return f"(\\{self.show_type(self.a[n])}. {self.show(self.b[n])})"
        return f"#{self.a[n]}" if k == BOUND else self.names[self.a[n]]


class Library:
    """A record. The items of its library are, in their order, (kind, ...) of

        type NAME ARITY      constant NAME        declared by new_type and new_constant
        definition I         new type I           the inferences C and A, with what they declare
        axiom I              lemma I

    A lemma is an inference that the others cite: it has a name, or it is used more than once, or at an instance, or its
    proof would be long in one piece. An instance itself is no inference here. It is the values with which the one below
    it is cited."""

    LONG = 8

    def __init__(self, lines):
        self.t, self.types, self.terms = Terms(), [], array("i")
        self.first, self.second = array("i"), array("i")                 # the parts of the terms as they stand in the record
        self.op, self.p, self.q, self.more = bytearray(), array("i"), array("i"), {}
        self.arity, self.waiting, self.declared, self.named = {"bool": 0, "fun": 2}, [], [], []
        self.defined = {}                                                # constant -> what it is defined as
        for number, line in enumerate(lines, 1):
            try: self.read(line)
            except Refused as why: raise Refused(f"line {number}: {why}") from None
            except (IndexError, ValueError): raise Refused(f"line {number} is no line of a record: {line.strip()[:100]}") from None
        self.declare()
        self.conclusion, self.hypotheses = array("i", [-1]) * len(self.op), array("i", [0]) * len(self.op)
        self.choose()

    # ---- the lines

    def read(self, line):
        tag, rest, t = line[0], line[2:].rstrip("\n"), self.t
        if tag in "ef":
            a, b = map(int, rest.split())
            f, x = self.term(a), self.term(b)
            self.terms.append(t.app(f, x) if tag == "e" else t.abstracted(f, x)), self.first.append(a), self.second.append(b)
        elif tag in "vc":
            type_, name = rest.split(" ", 1)
            if tag == "c" and name not in t.general: raise Refused(f"the constant {name} is not declared")
            self.terms.append(t.called(VARIABLE if tag == "v" else CONSTANT, name, self.of(self.types, int(type_)))), self.first.append(-1), self.second.append(-1)
        elif tag == "a": self.types.append(t.typ(rest, None))
        elif tag == "b":
            args, name = line[1:].rstrip("\n").split(" | ")
            args = tuple(self.of(self.types, int(x)) for x in args.split())
            if self.arity.get(name) != len(args): raise Refused(f"the type {name} is not declared with {len(args)} arguments")
            self.types.append(t.typ(name, args))
        elif tag == "y":
            arity, name = rest.split(" ", 1)
            if name in self.arity: raise Refused(f"the type {name} is declared already")
            self.arity[name] = int(arity)
            self.waiting.append(("type", name, int(arity)))
        elif tag == "k":
            type_, name = rest.split(" ", 1)
            if name in t.general: raise Refused(f"the constant {name} is declared already")
            t.general[name] = self.of(self.types, int(type_))
            self.waiting.append(("constant", name))
        elif tag == "N":
            said, name = rest.split(" | ", 1)
            i, *formulas = map(int, said.split())
            self.named.append((self.of(range(len(self.op)), i), frozenset(map(self.term, formulas[:-1])), self.term(formulas[-1]), name))
        elif tag != "M": self.inference(tag, rest)

    def of(self, column, i):
        if not 0 <= i < len(column): raise Refused(f"the number {i} is not there yet")
        return column[i]

    def term(self, i): return self.of(self.terms, i)

    def declare(self):
        """What was declared and is not part of a definition stands for itself."""
        self.declared += [(len(self.op), what) for what in self.waiting]
        self.waiting = []

    def inference(self, tag, rest):
        i, more = len(self.op), None
        earlier = lambda x: self.of(range(i), int(x))
        if tag in "VEPZ": p, q = map(earlier, rest.split())
        elif tag == "F": p, q = self.term(int(rest.split()[0])), earlier(rest.split()[1])
        elif tag in "RUX": p, q = self.term(int(rest)), -1
        elif tag == "B": p, q = int(rest), self.term(int(rest))
        elif tag in "ST":
            p, *pairs = rest.split()
            values = [self.of(self.terms if tag == "S" else self.types, int(x)) for x in pairs]
            p, q, more = earlier(p), -1, tuple(values)
        elif tag == "C":
            p, name = rest.split(" ", 1)
            if self.waiting != [("constant", name)]: raise Refused(f"the constant {name} is not the one that was declared last")
            p, q, more, self.waiting = self.term(int(p)), -1, name, []
            self.defined[name] = p
        elif tag == "A":
            p, *names = rest.split()
            if [w[1] for w in self.waiting] != names or [w[0] for w in self.waiting] != ["type", "constant", "constant"]:
                raise Refused(f"the type {names[0]} and its functions are not what was declared last")
            p, q, more, self.waiting = earlier(p), -1, names, []
        elif tag == "D": p, q = self.p[i - 1], -1
        else: raise ValueError(tag)
        self.declare()
        self.op.append(ord(tag)), self.p.append(p), self.q.append(q)
        if more is not None: self.more[i] = more

    def premises(self, i):
        o = chr(self.op[i])
        return (self.p[i], self.q[i]) if o in "VEPZ" else (self.q[i],) if o == "F" else (self.p[i],) if o in "STAD" else ()

    # ---- what the inferences conclude

    def sides(self, i):
        pair = self.t.sides(self.conclusion[i])
        if pair is None: raise Refused(f"inference {i} is taken for an equation")
        return pair

    def values(self, i):
        """what an instance puts for variables or for type variables; the first value of a variable counts"""
        return dict(zip(self.more[i][-2::-2], self.more[i][::-2]))

    def conclude(self, i):
        """(the hypotheses, the conclusion) of inference i, if it is right"""
        t, o, p, q = self.t, chr(self.op[i]), self.p[i], self.q[i]
        said, assumed = self.conclusion, self.hypotheses
        if o == "R": return 0, t.equation(p, p)
        if o == "U": return t.set(frozenset([p])), p
        if o == "X": return 0, p
        if o == "B":
            f, x = self.first[p], self.second[p]
            if f < 0 or t.kind[q] != APPLICATION or t.kind[self.terms[f]] != ABSTRACTION or self.first[f] != x: raise Refused("BETA of something else")
            return 0, t.equation(q, self.terms[self.second[f]])
        if o == "F":
            left, right = self.sides(q)
            return assumed[q], t.equation(t.abstracted(p, left), t.abstracted(p, right))
        if o in "EV":
            (a, b), (x, y) = self.sides(p), self.sides(q)
            return t.union(assumed[p], assumed[q]), t.equation(t.app(a, x), t.app(b, y)) if o == "E" else t.equation(a, y)
        if o == "P": return t.union(assumed[p], assumed[q]), self.sides(p)[1]
        if o == "Z": return t.set(t.sets[assumed[p]] - {said[q]} | t.sets[assumed[q]] - {said[p]}), t.equation(said[p], said[q])
        if o in "ST":
            values = self.values(i)
            if any((t.type_args[y] is not None) if o == "T" else (t.kind[y] != VARIABLE or t.type[y] != t.type[x]) for y, x in values.items()):
                raise Refused("an instance at something that is no variable, or at another type")
            change = t.changed(values, o == "T")
            return t.set(frozenset(map(change, t.sets[assumed[p]]))), change(said[p])
        if o == "C":
            name = self.more[i]
            if t.free[p]: raise Refused(f"the definition of {name} has a free variable")
            if not t.sets[t.tyfree[p]] <= t.sets[t.type_vars[t.type[p]]]: raise Refused(f"the definition of {name} has a type variable that its type does not have")
            if t.type[p] != t.general[name]: raise Refused(f"the definition of {name} has another type than {name}")
            if name in t.constants(p): raise Refused(f"the definition of {name} mentions {name}")
            return 0, t.equation(t.called(CONSTANT, name, t.type[p]), p)
        type_, abs_, rep = self.more[i if o == "A" else i - 1]
        if t.kind[said[p]] != APPLICATION: raise Refused(f"the theorem for the type {type_} is not of the form P x")
        predicate, value = t.a[said[p]], t.b[said[p]]
        old, new = t.type[value], t.typ(type_, tuple(t.by_name(t.sets[t.tyfree[predicate]])))
        abs_, rep = t.called(CONSTANT, abs_, t.fun(old, new)), t.called(CONSTANT, rep, t.fun(new, old))
        if o == "A":
            if assumed[p]: raise Refused(f"the theorem for the type {type_} has a hypothesis")
            if t.free[predicate]: raise Refused(f"the predicate for the type {type_} has a free variable")
            if len(t.type_args[new]) != self.arity[type_]: raise Refused(f"the type {type_} does not take the type variables of its predicate")
            x = t.called(VARIABLE, "a", new)
            return 0, t.equation(t.app(abs_, t.app(rep, x)), x)
        x = t.called(VARIABLE, "r", old)
        return 0, t.equation(t.app(predicate, x), t.equation(t.app(rep, t.app(abs_, x)), x))

    # ---- the lemmas

    def base(self, i):
        """the inference below a chain of instances"""
        while self.op[i] in b"ST": i = self.p[i]
        return i

    def choose(self):
        op, n, goals = self.op, len(self.op), {i for i, *_ in self.named}
        needed, uses, length = bytearray(n), array("i", [0]) * n, array("i", [0]) * n
        for i in reversed(range(n)):
            if i in goals or op[i] in b"CXAD": needed[i] = 1
            if needed[i]:
                for j in self.premises(i): needed[j] = 1
        cited = self.cited = {i for i in goals} | {self.base(i) for i in goals} | {self.base(self.p[i]) for i in range(n) if op[i] in b"A"}
        for i in range(n):
            if not needed[i]: continue
            try: self.hypotheses[i], self.conclusion[i] = self.conclude(i)
            except Refused as why: raise Refused(f"inference {i}: {why}") from None
            if op[i] in b"ST": continue
            for j in self.premises(i):
                uses[self.base(j)] += 1
                if op[j] in b"ST": cited.add(self.base(j))
        for i in range(n):
            if not needed[i] or op[i] in b"ST": continue
            length[i] = 1 + sum(1 if j in cited else length[j] for j in map(self.base, self.premises(i)))
            if length[i] >= self.LONG or uses[i] > 1 and length[i] > 1 or op[i] in b"CXAD": cited.add(i)
        self.last = array("i", range(n))        # the last lemma that cites an inference; in one that is not cited, the lemma that it is part of
        for i in reversed(range(n)):
            if not needed[i] or op[i] in b"ST" and i not in goals: continue
            for j in map(self.base, self.premises(i)): self.last[j] = max(self.last[j], i if i in cited else self.last[i])
        for i, hypotheses, formula, name in self.named:
            if (self.t.set(hypotheses), formula) != (self.hypotheses[i], self.conclusion[i]): raise Refused(f"the theorem {name} says something else than its inference")

    def items(self):
        """What the library consists of, in its order."""
        declared = iter([*self.declared, (len(self.op) + 1, None)])
        place, what = next(declared)
        for i in [*sorted(self.cited), len(self.op)]:
            while place <= i:
                yield what
                place, what = next(declared)
            if i == len(self.op): return
            kind = {"C": "definition", "A": "new type", "X": "axiom", "D": None}.get(chr(self.op[i]), "lemma")
            if kind: yield kind, i

    # ---- a statement, and an instance of it

    def statement(self, i):
        """(its type variables, its variables, its hypotheses, its conclusion) of inference i, each in a fixed order"""
        t, formulas = self.t, [*sorted(self.t.sets[self.hypotheses[i]]), self.conclusion[i]]
        together = lambda column: frozenset().union(*(t.sets[column[n]] for n in formulas))
        return t.by_name(together(t.tyfree)), sorted(together(t.free)), formulas[:-1], formulas[-1]

    def instance(self, i):
        """(j, f, g) when inference i is inference j at other types and terms: f(y) is what the type y becomes, g(n) the term n"""
        changes = []
        while self.op[i] in b"ST":
            changes.insert(0, (self.op[i] in b"T", self.values(i)))
            i = self.p[i]
        types = [self.t.type_changed(values) for of_types, values in changes if of_types]
        terms = [self.t.changed(values, of_types) for of_types, values in changes]

        def after(functions):
            def change(x):
                for f in functions: x = f(x)
                return x
            return change
        return i, after(types), after(terms)

    def used(self, i, top=True):
        """the variables and the type variables in the proof of inference i that it does not bind itself"""
        t, o = self.t, chr(self.op[i])
        if o in "ST" or i in self.cited and not top:
            j, of_type, of_term = self.instance(i)
            types, variables, _, _ = self.statement(j)
            terms, sorts = list(map(of_term, variables)), list(map(of_type, types))
        elif o in "RU": terms, sorts = [self.p[i]], []
        elif o == "B": terms, sorts = [self.q[i]], []
        else:
            parts = [self.used(j, False) for j in self.premises(i)]
            found, types = (frozenset().union(*column) for column in zip(*parts))
            return (found - {self.p[i]}, types | t.sets[t.tyfree[self.p[i]]]) if o == "F" else (found, types)
        return (frozenset().union(*(t.sets[t.free[n]] for n in terms)),
                frozenset().union(*(t.sets[t.tyfree[n]] for n in terms), *(t.sets[t.type_vars[y]] for y in sorts)))
