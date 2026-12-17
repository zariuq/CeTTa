"""Independent reader for the small unquoted CNF comparison fragment.

Accept only first-order literals separated by |, without includes,
implicit term conversions, annotations, or defined functors. Number
variables in order of occurrence, starting anew for each input clause.
"""
import re

TOKEN = re.compile(r"%[^\n]*|\s+|!=|[.,()|=~]|[a-zA-Z][a-zA-Z_0-9]*")


def tokens(source):
    start = 0
    while start < len(source):
        m = TOKEN.match(source, start)
        if not m:
            raise ValueError(f"unsupported symbol at {start}")
        s = m.group()
        if not s.isspace() and not s.startswith("%"):
            yield s
        start = m.end()
    yield ""


def inputs(source):
    stream = tokens(source)
    token = next(stream)
    ops, tests, clauses = {}, {}, []

    def advance():
        nonlocal token
        if not token:
            raise ValueError("unexpected end")
        old, token = token, next(stream)
        return old

    def need(s):
        if advance() != s:
            raise ValueError(f"expected {s}")

    def tree():
        name = advance()
        if not name[0].isalpha():
            raise ValueError("term expected")
        args = []
        if token == "(":
            advance()
            args.append(tree())
            while token == ",":
                advance()
                args.append(tree())
            need(")")
        return name, args

    def node(t, env, predicate=False):
        name, args = t
        if name[0].isupper():
            if args or predicate:
                raise ValueError("variable in head position")
            return ["idx", str(len(env) - 1 - env[name])]
        symbol = "cnf." + name
        declared = tests if predicate else ops
        if declared.setdefault(symbol, len(args)) != len(args):
            raise ValueError("inconsistent arity")
        return [symbol, *(node(child, env) for child in args)] if args else symbol

    while token:
        need("cnf")
        need("(")
        name = advance()
        if not name[0].islower():
            raise ValueError("simple clause name required")
        need(",")
        if advance() not in ("axiom", "negated_conjecture", "hypothesis", "lemma",
                             "plain", "assumption", "definition"):
            raise ValueError("unsupported role")
        need(",")
        outer = token == "("
        if outer:
            advance()
        raw, env = [], {}
        while True:
            neg = token == "~"
            if neg:
                advance()
            left = tree()
            right = None
            if token in ("=", "!="):
                neg ^= advance() == "!="
                right = tree()
            raw.append(("Neg" if neg else "Pos", left, right))
            for root in (left, right):
                stack = [root] if root else []
                while stack:
                    name, args = stack.pop()
                    if name[0].isupper():
                        env.setdefault(name, len(env))
                    stack.extend(reversed(args))
            if token != "|":
                break
            advance()
        if outer:
            need(")")
        need(")")
        need(".")
        lits = []
        for sign, left, right in raw:
            lit = ["eq", node(left, env), node(right, env)] if right else node(left, env, True)
            lits.append([sign, lit])
        for _ in env:
            lits = ["lam", lits]
        clauses.append(["Contextual", str(len(env)), lits])

    def decls(d):
        return [[name, str(arity)] for name, arity in d.items()]

    return ["Inputs", ["Signature", decls(ops), decls(tests)], clauses]
