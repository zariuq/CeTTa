"""Reads an MM0 library whose proofs are written as text, the .mmu files of Metamath Zero, and says what each declaration
and each step of a proof means for the calculus.

An expression is a variable, a string, or (TERM ARGUMENT ...). Bound variables are arguments, too, and an argument that may
depend on a bound one is a function of it for the calculus, which writes the bound variable at the function only. So
al {x: nat} (p: wff x) is ("al" (x. BODY)), and a variable p that may depend on x is applied to it.

  a term          a constructor with its regular arguments
  a definition    also an equation; its dummy variables are bound in its body, and it mentions what comes before it
  an axiom        an inference: its unknowns are the regular variables and the bound ones that its conclusion mentions
  or a theorem    outside of a binder; a hypothesis with other bound variables holds for all their values

What a file says with `input` and `output`, a text that belongs to it, is not read."""
import re
import sys

from session import Refused

TOKEN = re.compile(r"--[^\n]*|[()]|[^\s()]+")
sys.setrecursionlimit(100000)


def forms(text):
    stack = [[]]
    for token in TOKEN.findall(text):
        if token.startswith("--"): continue
        if token == "(": stack.append([])
        elif token != ")": stack[-1].append(token)
        elif len(stack) == 1: raise Refused("a parenthesis is closed that is not open")
        else: stack[-2].append(tuple(stack.pop()))
    if len(stack) != 1: raise Refused("a parenthesis is not closed")
    return stack[0]


class Binder:
    """A variable of a declaration: a bound one, or a regular one with the bound ones that it may depend on."""
    def __init__(self, form):
        self.name, self.sort, self.bound = form[0], form[1], len(form) == 2
        self.depends = () if self.bound else form[2]


class Declaration:
    def __init__(self, kind, name, binders):
        self.kind, self.name, self.binders = kind, name, [Binder(b) for b in binders]
        for i, b in enumerate(self.binders):
            if b.name == "_": b.name = f"a'{i}"          # a variable that nothing mentions
        self.variable = {b.name: b for b in self.binders}
        self.hypotheses, self.dummies, self.proof, self.body = [], [], None, None
        if len(self.variable) != len(self.binders): raise Refused(f"{name} has two variables of one name")


def substitute(e, values):
    if isinstance(e, str): return values.get(e, e)
    return (e[0], *(substitute(a, values) for a in e[1:]))


class Library:
    """The declarations in their order. What one of them mentions comes before it."""

    def __init__(self, text):
        self.sorts, self.terms, self.statements, self.all = [], {}, {}, []
        for form in forms(text):
            if form[0] == "local": form = form[1:]
            if form[0] not in ("input", "output"): self.declare(*form)

    def declare(self, kind, name, *rest):
        if kind == "sort":
            if name in self.sorts: raise Refused(f"the sort {name} is declared already")
            self.sorts.append(name)
            return
        d = Declaration(kind, name, rest[0])
        if name in self.terms or name in self.statements: raise Refused(f"{name} is declared already")
        if kind in ("term", "def"):
            d.sort, free = rest[1]
            if free: raise Refused(f"{name} has a bound variable outside of a binder")
            if kind == "def":
                d.dummies, d.body = [Binder(b) for b in rest[2]], rest[3]
                d.unknowns = self.unknowns(d, ())
                d.left = (name, *(b.name for b in d.binders))
                if free := self.free(d.body, d): raise Refused(f"the definition of {name} has the free variable {sorted(free)[0]}")
            self.terms[name] = d
        elif kind in ("axiom", "theorem"):
            d.hypotheses = [(f"h{i}", h) for i, h in enumerate(rest[1])] if kind == "axiom" else list(rest[1])
            d.conclusion = rest[2]
            if kind == "theorem": d.dummies, d.proof = [Binder(b) for b in rest[3]], rest[4]
            free = self.free(d.conclusion, d)
            d.unknowns = self.unknowns(d, free)
            # for each hypothesis the bound variables for which it holds always
            d.names = [[b.name for b in d.binders if b.bound and b.name in self.free(h, d)] for _, h in d.hypotheses]
            d.general = any(d.names)
            self.statements[name] = d
        else: raise Refused(f"a declaration {kind}")
        d.place = len(self.all)
        self.all.append(d)

    def unknowns(self, d, free): return [b for b in d.binders if not b.bound or b.name in free]

    def term(self, e):
        if e[0] not in self.terms: raise Refused(f"{e[0]} is no term that is declared before")
        t = self.terms[e[0]]
        if len(t.binders) != len(e) - 1: raise Refused(f"{len(e) - 1} arguments of {e[0]}")
        return t

    def sort(self, e, d):
        """the sort of an expression of D"""
        if not isinstance(e, str): return sort(self.term(e).sort)
        for b in [*d.binders, *d.dummies]:
            if e == b.name: return sort(b.sort)
        raise Refused(f"{e} is no variable of {d.name}")

    def free(self, e, d):
        """The bound variables that E, an expression of D, mentions outside of their binders."""
        if isinstance(e, str): return set(d.variable[e].depends) if e in d.variable and not d.variable[e].bound else {e}
        t, out = self.term(e), set()
        value = {b.name: a for b, a in zip(t.binders, e[1:])}
        for b, a in zip(t.binders, e[1:]):
            if not b.bound: out |= self.free(a, d) - {value[x] for x in b.depends}
        return out


def sort(name):
    """The sort of this name. A term can have the same name."""
    return f'("sort {name}")'


def sort_of(d, b):
    """The sort of a variable of D, a function of the bound variables that it may depend on."""
    whole = sort(b.sort)
    for x in reversed(b.depends): whole = f"(Arrow {sort(d.variable[x].sort)} {whole})"
    return whole


def constructor(name, binders, result, d):
    """The declaration of a constant of D's sorts, a function of BINDERS: each a variable of D with its own ones."""
    whole = f"(result {sort(result)})"
    for b in reversed(binders): whole = f"(Pi {sort_of(d, b)} ({b.name}. {whole}))"
    return f'(telescope "{name}" {whole})'


class Writer:
    """Writes the expressions of declaration D. UNKNOWN gives the text of each of its regular variables."""

    def __init__(self, library, d, unknown):
        self.library, self.d, self.unknown = library, d, unknown
        self.bound = {b.name for b in [*d.binders, *d.dummies] if b.bound}

    def expression(self, e, env):
        """ENV gives the text for each bound variable."""
        if isinstance(e, str):
            b = self.d.variable.get(e)
            if b is None or b.bound:
                if e not in env: raise Refused(f"the variable {e} is not in scope")
                return env[e]
            if any(x not in env for x in b.depends): raise Refused(f"the variable {e} is not in scope")
            return self.unknown(b, [env[x] for x in b.depends])
        t = self.library.term(e)
        value = {b.name: a for b, a in zip(t.binders, e[1:])}
        parts = [self.function(a, [value[x] for x in b.depends], env) for b, a in zip(t.binders, e[1:]) if not b.bound]
        return "(" + " ".join([f'"{t.name}"', *parts]) + ")"

    def function(self, e, xs, env):
        """E as a function of the bound variables XS. A binder has the name of its variable and its depth, with a sign
        between them that no name of MM0 has."""
        if not xs: return self.expression(e, env)
        self.variables(xs)
        names = [f"{x}'{len(env) + i}" for i, x in enumerate(xs)]
        text = self.expression(e, {**env, **dict(zip(xs, names))})
        for name in reversed(names): text = f"({name}. {text})"
        return text

    def variables(self, xs):
        if any(x not in self.bound for x in xs): raise Refused(f"something else stands in the place of a bound variable in {self.d.name}")


def schema(b, arguments): return f"(@apply ${b.name} {' '.join(arguments)})" if arguments else f"${b.name}"


def program(library, page):
    """(the text of the page's program with the declarations of the library, the place of each inference in it). An axiom or
    a theorem is an inference of the program if one of its hypotheses holds for all values of a variable. The others are
    lines of the session."""
    terms, equations, inferences = [f'(result-sort "sort {s}" "Sort")' for s in library.sorts], [], []
    for d in library.all:
        writer = Writer(library, d, schema)
        if d.kind in ("term", "def"):
            terms.append(constructor(d.name, [b for b in d.binders if not b.bound], d.sort, d))
            if d.body: equations.append(f'(equation "{d.name}" (at {sort(d.sort)} {writer.expression(d.left, {})} = {writer.expression(d.body, {})}))')
        elif d.general:
            env, premises = {b.name: f"${b.name}" for b in d.unknowns if b.bound}, []
            for (_, h), names in zip(d.hypotheses, d.names):
                premise = f'(theorem {library.sort(h, d)} {writer.expression(h, {**env, **{x: f"${x}'" for x in names}})})'
                for x in reversed(names): premise = f"(fresh (${x}' {sort(d.variable[x].sort)}) {premise})"
                premises.append(premise)
            unknowns = " ".join(f"(${b.name} {sort_of(d, b)})" for b in d.unknowns)
            conclusion = f"(theorem {library.sort(d.conclusion, d)} {writer.expression(d.conclusion, env)})"
            inferences.append((d.name, f"(infer {d.name} ({unknowns}) {' '.join(premises)} --- {conclusion})"))
    lines = page.splitlines()
    if [line.split()[1] for line in lines if line.startswith(("(infer ", "(mode "))] != ["theorem", "Conversion"]: raise Refused("this program is not MM0's logic")
    cut = lines.index("(object-signature)")
    text = [*lines[:cut], *terms, *equations, *lines[cut:], "(family theorem theorem)", *(line for _, line in inferences)]
    return "\n".join(text) + "\n", {name: i for i, (name, _) in enumerate(inferences, 1)}
