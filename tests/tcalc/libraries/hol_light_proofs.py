"""The inferences of HOL Light's kernel, written as proofs of the theorems that have names.

    hol_light_proofs.py INFERENCES RECORD [SIZE]

INFERENCES is a file of hol_light_record.py, which says what stands in its lines. It does not say what an inference
concludes, and many inferences are of no use for a theorem with a name. Library finds the ones that are, with their
conclusions, and Record writes them as langdef/hol_light/HolSyntax.module says, in parts of SIZE lemmas. The program that checks
RECORD trusts nothing of this: a wrong conclusion here gives a proof that is refused there."""
from array import array
import sys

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

    def parameters(self, y):
        """the type variables of a type in the order in which they stand in it"""
        args = self.type_args[y]
        return [y] if args is None else list(dict.fromkeys(v for x in args for v in self.parameters(x)))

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

    def another(self, v):
        """a further variable of the same name and type"""
        self.names.append(self.names[self.a[v]])
        return self.leaf(VARIABLE, len(self.names) - 1, self.b[v])

    def app(self, f, x):
        n = self.number.get(f << 34 | x << 3 | APPLICATION)
        if n is not None: return n
        return self.new(APPLICATION, f, x, self.type_args[self.type[f]][1], self.union(self.free[f], self.free[x]), self.union(self.tyfree[f], self.tyfree[x]))

    def lam(self, type_, body):
        n = self.number.get(type_ << 34 | body << 3 | ABSTRACTION)
        if n is not None: return n
        return self.new(ABSTRACTION, type_, body, self.fun(type_, self.type[body]), self.free[body], self.union(self.type_vars[type_], self.tyfree[body]))

    def abstracted(self, v, body):
        """the abstraction of a term over the variable v"""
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


class Library:
    """The inferences. A lemma is one that a proof cites: it has a name, or it is used more than once, or at an instance, or
    its own proof would be long in one piece. An instance itself is no inference here. It is the values at which the one
    below it is cited, and an instance of REFL, BETA or ASSUME is another one."""

    LONG = 8

    def __init__(self, lines):
        self.t, self.types, self.terms = Terms(), [], array("i")
        self.first, self.second = array("i"), array("i")                 # the parts of the terms as they stand in the text
        self.op, self.p, self.q, self.more = bytearray(), array("i"), array("i"), {}
        self.pairs = array("i")                                         # of all instances: how many numbers, and these
        self.general, self.waiting, self.declared, self.named, self.statements = {}, [], [], {}, {}
        for line in lines: self.read(line)
        self.declare()
        self.conclusion, self.hypotheses = array("i", [-1]) * len(self.op), array("i", [0]) * len(self.op)
        self.choose()

    # ---- the lines

    def read(self, line):
        tag, rest, t = line[0], line[2:].rstrip("\n"), self.t
        if tag in "ef":
            a, b = map(int, rest.split())
            f, x = self.terms[a], self.terms[b]
            self.terms.append(t.app(f, x) if tag == "e" else t.abstracted(f, x)), self.first.append(a), self.second.append(b)
        elif tag in "vc":
            type_, name = rest.split(" ", 1)
            self.terms.append(t.called(VARIABLE if tag == "v" else CONSTANT, name, self.types[int(type_)])), self.first.append(-1), self.second.append(-1)
        elif tag == "a": self.types.append(t.typ(rest, None))
        elif tag == "b":
            args, name = line[1:].rstrip("\n").split(" | ")
            self.types.append(t.typ(name, tuple(self.types[int(x)] for x in args.split())))
        elif tag == "y":
            arity, name = rest.split(" ", 1)
            self.waiting.append(("primitive type", name, int(arity)))
        elif tag == "k":
            type_, name = rest.split(" ", 1)
            self.general[name] = self.types[int(type_)]
            self.waiting.append(("primitive constant", name))
        elif tag == "N":
            said, name = rest.split(" | ", 1)
            i, *formulas = map(int, said.split())
            *hypotheses, conclusion = (self.terms[x] for x in formulas)
            self.named.setdefault(i, []).append((name, t.set(frozenset(hypotheses)), conclusion))
        elif tag != "M": self.inference(tag, rest)

    def declare(self):
        """What was declared and is not part of a definition stands for itself."""
        self.declared += [(len(self.op), what) for what in self.waiting]
        self.waiting = []

    def inference(self, tag, rest):
        i, more, q = len(self.op), None, -1
        if tag in "VEPZ": p, q = map(int, rest.split())
        elif tag == "F":
            p, q = map(int, rest.split())
            p = self.terms[p]
        elif tag in "RUX": p = self.terms[int(rest)]
        elif tag == "B": p, q = int(rest), self.terms[int(rest)]
        elif tag in "ST":
            p, *pairs = map(int, rest.split())
            q, stands = len(self.pairs), self.terms if tag == "S" else self.types
            self.pairs.append(len(pairs)), self.pairs.extend(stands[x] for x in pairs)
        elif tag == "C":
            p, more = rest.split(" ", 1)
            p, self.waiting = self.terms[int(p)], []
        elif tag == "A":
            p, *more = rest.split()
            p, self.waiting = int(p), []
        elif tag == "D": p = self.p[i - 1]
        self.declare()
        self.op.append(ord(tag)), self.p.append(p), self.q.append(q)
        if more is not None: self.more[i] = more

    def premises(self, i):
        o = self.op[i]
        return (self.p[i], self.q[i]) if o in b"VEPZ" else (self.q[i],) if o in b"F" else (self.p[i],) if o in b"STAD" else ()

    # ---- what the inferences conclude

    def values(self, i):
        """what an instance puts for variables or for type variables; the first value of a variable counts"""
        start = self.q[i] + 1
        pairs = self.pairs[start:start + self.pairs[start - 1]]
        return dict(zip(pairs[-2::-2], pairs[::-2]))

    def type_definition(self, i):
        """(the predicate, the value for which it is shown, the type of this value, the new type) of the inference A"""
        t, said = self.t, self.conclusion[self.p[i]]
        predicate, value = t.a[said], t.b[said]
        return predicate, value, t.type[value], t.typ(self.more[i][0], tuple(t.by_name(t.sets[t.tyfree[predicate]])))

    def conclude(self, i):
        """(the hypotheses, the conclusion) of inference i"""
        t, o, p, q = self.t, chr(self.op[i]), self.p[i], self.q[i]
        said, assumed = self.conclusion, self.hypotheses
        if o == "R": return 0, t.equation(p, p)
        if o == "U": return t.set(frozenset([p])), p
        if o == "X": return 0, p
        if o == "B": return 0, t.equation(q, self.terms[self.second[self.first[p]]])
        if o == "F":
            left, right = t.sides(said[q])
            return assumed[q], t.equation(t.abstracted(p, left), t.abstracted(p, right))
        if o in "EV":
            (a, b), (x, y) = t.sides(said[p]), t.sides(said[q])
            return t.union(assumed[p], assumed[q]), t.equation(t.app(a, x), t.app(b, y)) if o == "E" else t.equation(a, y)
        if o == "P": return t.union(assumed[p], assumed[q]), t.sides(said[p])[1]
        if o == "Z": return t.set(t.sets[assumed[p]] - {said[q]} | t.sets[assumed[q]] - {said[p]}), t.equation(said[p], said[q])
        if o in "ST":
            change = t.changed(self.values(i), o == "T")
            return t.set(frozenset(map(change, t.sets[assumed[p]]))), change(said[p])
        if o == "C": return 0, t.equation(t.called(CONSTANT, self.more[i], t.type[p]), p)
        predicate, _, old, new = self.type_definition(i if o == "A" else i - 1)
        _, abs_, rep = self.more[i if o == "A" else i - 1]
        abs_, rep = t.called(CONSTANT, abs_, t.fun(old, new)), t.called(CONSTANT, rep, t.fun(new, old))
        if o == "A":
            x = t.called(VARIABLE, "a", new)
            return 0, t.equation(t.app(abs_, t.app(rep, x)), x)
        x = t.called(VARIABLE, "r", old)
        return 0, t.equation(t.app(predicate, x), t.equation(t.app(rep, t.app(abs_, x)), x))

    # ---- the lemmas

    def base(self, i):
        """the inference below a chain of instances"""
        while self.op[i] in b"ST": i = self.p[i]
        return i

    def rule(self, i):
        """its letter, and that of the inference below if every instance of this one is another one"""
        below = self.op[self.base(i)]
        return chr(below if below in b"RBU" else self.op[i])

    def choose(self):
        op, n, t = self.op, len(self.op), self.t
        needed, uses, length = bytearray(n), array("i", [0]) * n, array("i", [0]) * n
        for i in reversed(range(n)):
            if i in self.named or op[i] in b"CXAD": needed[i] = 1
            if needed[i]:
                for j in self.premises(i):
                    if j >= i: raise SystemExit(f"the inference {i} uses {j}, which does not stand before it")
                    needed[j] = 1
        self.typed = {self.p[i] for i in range(n) if op[i] in b"A"}     # a type definition takes its theorem as a formula P x
        exact = self.exact = self.typed | set(self.named)
        cited = self.cited = exact | {self.base(i) for i in exact}
        for i in range(n):
            if not needed[i]: continue
            self.hypotheses[i], self.conclusion[i] = self.conclude(i)
            if op[i] in b"ST": continue
            for j in self.premises(i):
                uses[self.base(j)] += 1
                if self.rule(j) in "ST": cited.add(self.base(j))
        for i in range(n):
            if not needed[i] or op[i] in b"ST": continue
            length[i] = 1 + sum(1 if j in cited else length[j] for j in map(self.base, self.premises(i)))
            if length[i] >= self.LONG or uses[i] > 1 and length[i] > 1 or op[i] in b"CXAD": cited.add(i)
        self.last = array("i", range(n))        # the last lemma that cites an inference; in one that is not cited, the lemma that it is part of
        for i in reversed(range(n)):
            if not needed[i] or op[i] in b"ST" and i not in exact: continue
            for j in self.premises(i):
                for k in j, self.base(j): self.last[k] = max(self.last[k], i if i in cited else self.last[i])
        for i, names in self.named.items():
            for name, hypotheses, formula in names:
                if (hypotheses, formula) != (self.hypotheses[i], self.conclusion[i]): raise SystemExit(f"HOL Light says something else in the theorem {name}")

    def items(self):
        """What the library consists of, in its order: (kind, ...) of primitive type NAME ARITY, primitive constant NAME,
        definition I, new type I, axiom I and lemma I."""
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

    def equation(self, i): return self.op[i] not in b"X" and i not in self.typed and self.t.sides(self.conclusion[i]) is not None

    def statement(self, i):
        """(its type variables, its variables, its hypotheses, its conclusion) of inference i, each in a fixed order"""
        if i not in self.statements:
            if len(self.statements) == 10000: self.statements.clear()
            t, formulas = self.t, [*sorted(self.t.sets[self.hypotheses[i]]), self.conclusion[i]]
            together = lambda column: frozenset().union(*(t.sets[column[n]] for n in formulas))
            types = t.parameters(t.type[self.p[i]]) if self.op[i] in b"C" else t.by_name(together(t.tyfree))
            self.statements[i] = types, sorted(together(t.free)), formulas[:-1], formulas[-1]
        return self.statements[i]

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
        t, o = self.t, self.rule(i)
        if o in "RBU": terms, sorts = [self.conclusion[i]], []
        elif o in "ST" or i in self.cited and not top:
            j, of_type, of_term = self.instance(i)
            types, variables, _, _ = self.statement(j)
            terms, sorts = list(map(of_term, variables)), list(map(of_type, types))
        else:
            parts = [self.used(j, False) for j in self.premises(i)]
            found, types = (frozenset().union(*column) for column in zip(*parts))
            return (found - {self.p[i]}, types | t.sets[t.tyfree[self.p[i]]]) if o == "F" else (found, types)
        return (frozenset().union(*(t.sets[t.free[n]] for n in terms)),
                frozenset().union(*(t.sets[t.tyfree[n]] for n in terms), *(t.sets[t.type_vars[y]] for y in sorts)))


class Scope:
    """Where a step stands: the number of the scope, how many entries it has, the number of its last variable, the place of
    each hypothesis, the variables that are called otherwise here, and the function that puts them into a term."""

    def __init__(self, number, size, last, assumed, renamed, change):
        self.number, self.size, self.last, self.assumed, self.renamed, self.change = number, size, last, assumed, renamed, change


def quoted(name):
    """a name as a string of the record"""
    return '"' + name.replace("\\", "\\\\").replace('"', '\\"') + '"'


class Record:
    """Writes the record, in parts of SIZE lemmas."""

    def __init__(self, library, out, size):
        self.library, self.t, self.out, self.lines, self.count = library, library.t, out, 0, 0
        self.number, self.extra = {}, {}        # the theorem of an inference, and the type variables that only its proof has
        self.exact = {}                         # the theorem that says no more than an inference with a name, or for a type
        self.part()
        lemmas = 0
        for kind, what, *more in library.items():
            if kind == "lemma" and lemmas == size:
                for numbers in self.number, self.exact:
                    for i in [i for i in numbers if library.last[i] < what]: del numbers[i]
                self.line("g", " ".join(map(str, sorted({*self.number.values(), *self.exact.values()}))))
                self.part()
                lemmas = 0
            lemmas += kind == "lemma"
            getattr(self, kind.replace(" ", "_"))(what, *more)
        self.line("z", self.lines)

    def part(self):
        self.types, self.terms, self.next, self.new = {}, {}, 1, []
        self.variables, self.same, self.changes = {}, {}, {(): lambda n: n}

    def line(self, *fields):
        if self.new:
            text, self.new = "|".join(["t", str(self.next - len(self.new)), ";".join(self.new)]), []
            self.line(text)
        self.out.write("|".join(map(str, fields)) + "\n")
        self.lines += 1

    # ---- types and terms

    def entry(self, tag, *fields):
        """an entry in a line of its own"""
        self.line(tag, self.next, *fields)
        self.next += 1
        return self.next - 1

    def item(self, text):
        self.new.append(text)
        self.next += 1
        return self.next - 1

    def type(self, y):
        k = self.types.get(y)
        if k is None:
            args, name = self.t.type_args[y], quoted(self.t.type_name[y])
            k = self.types[y] = self.entry("a", name) if args is None else self.entry("b", self.all_types(args), name)
            if args is None: self.variables["type", y] = len(self.variables) + 1
        return k

    def all_types(self, types): return " ".join([str(self.type(y)) for y in types])

    def term(self, n):
        k = self.terms.get(n)
        if k is None:
            t = self.t
            kind, a, b = t.kind[n], t.a[n], t.b[n]
            if kind == APPLICATION: k = self.item(f"e,{self.term(a)} {self.term(b)}")
            elif kind == ABSTRACTION: k = self.item(f"f,{self.type(a)} {self.term(b)}")
            elif kind == BOUND: k = self.item(f"i,{a} {self.type(b)}")
            else: k = self.entry("v" if kind == VARIABLE else "c", self.type(b), quoted(t.names[a]))
            if kind == VARIABLE: self.variables["term", n] = len(self.variables) + 1
            self.terms[n] = k
        return k

    def variable(self, v):
        """its number among the variables"""
        self.term(v)
        return self.variables["term", v]

    def conclusion(self, n, equation):
        if not equation: return str(self.term(n))
        left, right = self.t.sides(n)
        return f"{self.type(self.t.type[left])} {self.term(left)} {self.term(right)}"

    def names(self, variables): return ";".join([self.typed(v) for v in variables])

    def typed(self, v): return f"{self.term(v)} {self.type(self.t.type[v])}"

    # ---- proofs: a list of steps, each with the scope in which it stands and with what it shows

    def infer(self, letter, parts, scope, n, equation):
        self.steps.append([letter, *map(str, parts), str(scope.number), self.conclusion(scope.change(n), equation)])
        return len(self.steps)

    def assumption(self, h, scope): return self.infer("U", [scope.assumed[h]], scope, h, False)

    def inside(self, scope, *what):
        """the number of the scope with one entry more"""
        return self.scopes.setdefault(",".join([what[0], str(scope.number), what[1]]), self.outer + len(self.scopes) + 1)

    def opening(self, v, scope):
        """The scope with one variable more. Its number has to be greater than those of the others, so this can be a further
        variable that is called the same."""
        same = self.same.setdefault(v, [v])
        w = next((w for w in same if self.variable(w) > scope.last), None)
        if w is None: same.append(w := self.t.another(v))
        renamed = {x: y for x, y in {**scope.renamed, v: w}.items() if x != y}
        change = self.changes.setdefault(tuple(sorted(renamed.items())), self.t.changed(renamed, False))
        return Scope(self.inside(scope, "x", self.typed(w)), scope.size + 1, self.variable(w), scope.assumed, renamed, change)

    def assuming(self, h, scope):
        number, size = self.inside(scope, "h", str(self.term(scope.change(h)))), scope.size + 1
        return Scope(number, size, scope.last, {**scope.assumed, h: size}, scope.renamed, scope.change)

    def outermost(self, types, variables, hypotheses):
        """the scope of a theorem"""
        self.scopes, self.steps, self.outer = {}, [], 1 if types or variables or hypotheses else 0
        self.all_types(types)
        last = max([self.variables["type", y] for y in types] + [self.variable(v) for v in variables], default=0)
        place = len(types) + len(variables)
        return Scope(self.outer, place + len(hypotheses), last, {h: place + k for k, h in enumerate(hypotheses, 1)}, {}, self.changes[()])

    def cite(self, i, scope):
        """(whether it is an equation, the step) for a lemma at its values here"""
        library = self.library
        j, of_type, of_term = library.instance(i)
        types, variables, hypotheses, _ = library.statement(j)
        values = [self.type(y) for y in [*map(of_type, types), *[self.t.bool] * len(self.extra.get(j, ()))]]
        values += [self.term(scope.change(of_term(v))) for v in variables]
        parents = [self.assumption(of_term(h), scope) for h in hypotheses]
        equation = library.equation(j)
        return equation, self.infer("J" if equation else "I", [self.number[j], " ".join(map(str, values)), " ".join(map(str, parents))], scope, library.conclusion[i], equation)

    def step(self, i, scope, equation, top=False):
        """The number of a step that shows what inference i says, as an equation or as a formula."""
        library, said = self.library, self.library.conclusion
        letter, p, q, got = library.rule(i), library.p[i], library.q[i], True
        if letter == "U": got, step = False, self.assumption(said[i], scope)
        elif letter in "RB": step = self.infer(letter, [], scope, said[i], True)
        elif letter in "ST" or i in library.cited and not top: got, step = self.cite(i, scope)
        elif letter == "F":
            inner = self.opening(p, scope)
            step = self.infer("F", [inner.last, self.step(q, inner, True)], scope, said[i], True)
        else:
            if letter == "Z": parents = [self.step(p, self.assuming(said[q], scope), False), self.step(q, self.assuming(said[p], scope), False)]
            else: parents = [self.step(p, scope, True), self.step(q, scope, letter != "P")]
            got = letter != "P"
            step = self.infer(letter, [" ".join(map(str, parents))], scope, said[i], got)
        return step if got == equation else self.infer("Q" if equation else "M", [step], scope, said[i], equation)

    def proof(self, i, equation, types, variables, hypotheses, others):
        """The scopes, the steps and the last step of a proof of inference i. It can have other variables than the statement:
        each type has a value for such a variable."""
        n, scope, around = self.library.conclusion[i], self.outermost(types, variables, hypotheses), []
        for v in sorted(others):
            inner = self.opening(v, scope)
            around.append((scope, inner.last, self.type(self.t.type[v])))
            scope = inner
        step = self.step(i, scope, equation and not around, True)
        for scope, variable, sort in reversed(around): step = self.infer("N", [variable, sort, step], scope, n, False)
        if around and equation: self.infer("Q", [step], scope, n, True)
        return self.written()

    def written(self):
        *steps, last = self.steps
        return ";".join(self.scopes), ";".join([",".join(s) for s in steps]), ",".join(last[:-2])

    # ---- the items of the library

    def theorem(self): self.count += 1; return self.count

    def called(self, i, n):
        for name, *_ in self.library.named.get(i, ()): self.line("n", n, quoted(name))

    def primitive_type(self, name, arity): self.line("y", arity, quoted(name))

    def primitive_constant(self, name): self.line("k", self.type(self.library.general[name]), quoted(name))

    def definition(self, i):
        name, body = self.library.more[i], self.library.p[i]
        self.number[i] = self.theorem()
        self.line("d", self.number[i], f"{self.type(self.t.type[body])} {self.term(body)}", quoted(name))
        self.called(i, self.number[i])
        if i not in self.library.typed: return
        types, _, _, n = self.library.statement(i)
        scope, values = self.outermost(types, [], []), self.all_types(types)
        self.infer("M", [self.infer("J", [self.number[i], values, ""], scope, n, True)], scope, n, False)
        fields = [values, "", "", self.conclusion(n, False)]
        self.number[i] = self.exact[i] = self.theorem()
        self.line("p", self.number[i], *fields, *self.written())

    def new_type(self, i):
        names = self.library.more[i]
        # who reads the record by its lines cuts them at each |, and here are three names on one line
        if any("|" in name for name in names): raise SystemExit(f"these names cannot be written: {' '.join(names)}")
        self.number[i], self.number[i + 1] = self.theorem(), self.theorem()
        self.line("w", self.number[i], self.exact[self.library.p[i]], *map(quoted, names))
        for j in i, i + 1: self.called(j, self.number[j])

    def axiom(self, i):
        self.number[i], n = self.theorem(), self.library.conclusion[i]
        self.exact[i] = self.number[i]
        self.line("x", self.number[i], self.all_types(self.library.statement(i)[0]), self.term(n))
        self.called(i, self.number[i])

    def lemma(self, i):
        """The proof can have type variables that the statement does not have. Any type is good for them where it is cited,
        and a theorem that has to say no more than its inference is one without them."""
        types, variables, hypotheses, n = self.library.statement(i)
        used, used_types = self.library.used(i)
        equation, extra = self.library.equation(i), self.t.by_name(used_types.difference(types))
        says = lambda types: [self.all_types(types), self.names(variables), " ".join([str(self.term(h)) for h in hypotheses]), self.conclusion(n, equation)]
        proof = self.proof(i, equation, types + extra, variables, hypotheses, used.difference(variables))
        fields, number = says(types + extra), self.theorem()
        self.line("p", number, *fields, *proof)
        self.number[i], self.extra[i] = number, extra
        if i not in self.library.exact: return
        if extra:
            values = [self.type(y) for y in types + [self.t.bool] * len(extra)] + [self.term(v) for v in variables]
            scope = self.outermost(types, variables, hypotheses)
            parents = [self.assumption(h, scope) for h in hypotheses]
            self.infer("J" if equation else "I", [number, " ".join(map(str, values)), " ".join(map(str, parents))], scope, n, equation)
            fields, number = says(types), self.theorem()
            self.line("p", number, *fields, *self.written())
        self.exact[i] = number
        self.called(i, number)


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4): sys.exit("arguments: INFERENCES RECORD [SIZE]")
    with open(sys.argv[1], encoding="utf-8") as lines, open(sys.argv[2], "w", encoding="utf-8") as out:
        Record(Library(lines), out, int(sys.argv[3]) if len(sys.argv) == 4 else 100000)
