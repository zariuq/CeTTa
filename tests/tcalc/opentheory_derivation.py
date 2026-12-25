"""Construct untrusted OpenTheory proof proposals for the generated judgments."""

from functools import wraps
import json
import re

from guest_derivations import forms


class Terms:
    """One local table for syntax, declarations and proof sequents."""

    def __init__(self, syntax):
        self.syntax = syntax
        self.entries = {}
        self.addresses = {}
        self.empty = self.add('app "arguments"')

    def add(self, text):
        return self.entries.setdefault(text, len(self.entries) + 1)

    def app(self, op, *args):
        return self.add(f'app "{op}"' + "".join(f" {i}" for i in args))

    def operand(self, i):
        if i in self.addresses:
            return self.addresses[i]
        tag, *args = self.syntax[i]
        if tag in ("bound", "name"):
            index = self.add(f"{tag} {args[0]}")
        elif tag == "free":
            # The article's identifiers inhabit the declared String
            # carrier. They are data even if the root omits the name.
            index = self.add(json.dumps(args[0], ensure_ascii=False))
        else:
            head = self.add(json.dumps(tag))
            fields = list(map(self.operand, args))
            if tag == "Lambda":
                fields[1] = self.add(f"lam {fields[1]}")
            index = self.app("@tuple", head, *fields)
        self.addresses[i] = index
        return index

    def arguments(self, xs):
        return self.app("arguments", *map(self.operand, xs))

    def render(self):
        return "(terms " + " ".join(t if t[0] == '"' else f"({t})" for t in self.entries) + ")"

    def check_root(self, checked, expected):
        """Re-index the returned, checked table without spelling any tree out."""
        [(tag, verdict, (layout, terms, conclusion))] = forms(checked)
        assert (tag, verdict, layout) == ("judgment-proof", "checked", "shared")
        positions = [0]
        for item in terms[1:]:
            if isinstance(item, str):
                text = item
            elif item[0] == "app":
                text = "app " + item[1] + "".join(" " + str(positions[int(i)]) for i in item[2:])
            elif item[0] == "lam":
                text = "lam " + str(positions[int(item[1])])
            else:
                text = " ".join(item)
            positions.append(self.entries[text])
        _, mode, args, output, context = conclusion
        assert (int(mode), positions[int(args)], positions[int(output)], context) == (
            *expected,
            self.empty,
            ("context",),
        )


def share(f):
    """Reuse an auxiliary derivation only in its original local context."""

    @wraps(f)
    def call(self, *args):
        key = f, self.context, *args
        if key not in self.saved:
            self.saved[key] = f(self, *args)
        return self.saved[key]

    return call


class Derivation:
    """A proposal is a labelled DAG. All nodes are checked by read-judgment."""

    def __init__(self, schema, g, signature, grants):
        self.g, self.terms = g, Terms(g)
        self.modes, self.families, self.rules = schema
        self.saved = {}
        self.proof = []
        self.samples = {}
        self.context = (("basis", (signature, grants)),)
        self.book = signature, grants
        self.context_text = {(): "(context)"}

    def ref(self, i):
        return self.terms.operand(i)

    def scope(self):
        if self.context not in self.context_text:
            h, b = [], []
            for index, (mode, args) in enumerate(self.context):
                signature = self.terms.arguments(args)
                h.append(
                    f"(hypothesis {self.families[mode]} {self.modes[mode]} {signature} {self.terms.empty})"
                )
                if index:
                    name = self.ref(self.g("name", index - 1))
                    sort = self.terms.add('"Expr"')
                    b.append(f"(binding {name} {sort})")
            self.context_text[self.context] = "(context " + " ".join(h + b) + ")"
        return self.context_text[self.context]

    def sequent(self, mode, args):
        return f"(sequent {self.modes[mode]} {self.terms.arguments(args)} {self.terms.empty} {self.scope()})"

    @share
    def assume(self, index):
        mode, args = self.context[index]
        self.proof.append(f"(assumption {self.sequent(mode, args)} {index + 1})")
        return len(self.proof)

    def prove(self, label, args, *parents, instance=None):
        site, mode = self.rules[label]
        if instance:
            suffix = "".join(f' ("{var}" {self.ref(x)})' for var, x in instance.items())
            site = f"(instance {site}{suffix})"
        fresh = int(label in ("ImageAbs", "Abstraction"))
        names = max(0, len(self.context) - 1)
        links = "".join(f" {i}" for i in parents)
        self.proof.append(
            f"(inference {self.sequent(mode, args)} {site} (fresh {names} {fresh}) "
            f"(parents{links}) (reads) (members))"
        )
        if parents:
            self.samples.setdefault(label, len(self.proof) - 1)
        return len(self.proof)

    @share
    def locate(self, sig, key, decl):
        g = self.g
        _, d, left, right = g[sig]
        constructor, *rest = g[key]
        goal = sig, key, decl
        if constructor == "Here":
            assert d == decl
            return self.prove("Present", goal)
        if constructor == "Left":
            return self.prove("Earlier", goal, self.locate(left, rest[0], decl))
        return self.prove("Later", goal, self.locate(right, rest[0], decl))

    @share
    def registered(self, key, decl):
        return self.prove("Registered", (key, decl), self.assume(0), self.locate(self.book[0], key, decl))

    @share
    def supplied(self, fact):
        path = self.grant_paths[fact]
        proof = self.prove("SingleFact", (self.g("Single", fact), fact))
        for site, root in reversed(path):
            proof = self.prove(site, (root, fact), proof)
        return self.prove("Supplied", (fact,), self.assume(0), proof)

    def establish(self, fact, proof, rule="Theorem"):
        g = self.g
        return g("Single", fact), self.prove("Finish", (g("Single", fact),), self.prove(rule, (fact,), proof))

    def combine(self, items):
        if len(items) == 1:
            return items[0]
        mid = len(items) // 2
        a, pa = self.combine(items[:mid])
        b, pb = self.combine(items[mid:])
        pair = self.g("Both", a, b)
        return pair, self.prove("Conjoin", (pair,), pa, pb)

    def complete(self, verified):
        results, parent = self.combine(verified)
        self.context = ()
        root = *self.book, results
        self.prove("Check", root, parent)
        self.expected = self.modes["check"], self.terms.arguments(root)

    def render(self):
        return "(read-judgment (derivation " + self.terms.render() + "\n" + "\n".join(self.proof) + "))"

    @share
    def type(self, t):
        g = self.g
        op, *args = g[t]
        if op == "Fun":
            return self.prove("TypeFun", (t,), *map(self.type, args))
        if op == "TyOp":
            k, ts = args
            ns = self.schemes[k]
            premise = self.prove("ImportedOp", (k, ns), self.registered(k, g("Operator", ns)))
            return self.prove("TypeOp", (t,), premise, self.types(ts, ns))
        return self.prove({"TVar": "TypeVar", "Bool": "TypeBool", "Ind": "TypeInd"}[op], (t,))

    @share
    def types(self, ts, ns):
        g = self.g
        if ts == g("NoTypes"):
            return self.prove("TypesNil", (ts, ns))
        _, A, xs = g[ts]
        return self.prove("TypesNext", (ts, ns), self.type(A), self.types(xs, g[ns][2]))

    @share
    def arguments(self, ns, ts):
        g = self.g
        if ns == g("NoVars"):
            return self.prove("ArgumentsNil", (ns, ts))
        return self.prove("ArgumentsNext", (ns, ts), self.arguments(g[ns][2], g[ts][2]))

    def instance(self, generic, target):
        g = self.g
        replacements = {}
        pending = [(generic, target)]
        while pending:
            a, b = pending.pop()
            if a == b:
                continue
            tag, *parts = g[a]
            if tag == "TVar":
                if replacements.setdefault(parts[0], b) != b:
                    raise ValueError("inconsistent scheme instance")
            elif tag in ("Fun", "TyOp", "MoreTypes"):
                assert g[b][0] == tag
                pending.extend(zip(parts, g[b][1:], strict=True))
            else:
                raise ValueError(f"unmatched scheme components {g[a]}, {g[b]}")
        return g.chain("NoTypeMap", "MapType", list(replacements.items()))

    @share
    def type_image(self, s, t):
        g = self.g
        op, *args = g[t]
        if s == g("NoTypeMap"):
            return t, self.prove("TypeIdentity", (s, t, t))
        if op == "TVar":
            _, n, value, rest = g[s]
            if n == args[0]:
                return value, self.prove("TypeHit", (s, t, value))
            b, child = self.type_image(rest, t)
            return b, self.prove("TypeMiss", (s, t, b), child)
        if op in ("Bool", "Ind"):
            return t, self.prove("Image" + op, (s, t, t))
        if op == "TyOp":
            types, child = self.type_images(s, args[1])
            b = g("TyOp", args[0], types)
            return b, self.prove("ImageOp", (s, t, b), child)
        left, p = self.type_image(s, args[0])
        right, q = self.type_image(s, args[1])
        b = g("Fun", left, right)
        return b, self.prove("ImageFun", (s, t, b), p, q)

    @share
    def type_images(self, s, ts):
        g = self.g
        if ts == g("NoTypes"):
            return ts, self.prove("ImageTypesNil", (s, ts, ts))
        _, a, tail = g[ts]
        b, p = self.type_image(s, a)
        rest, q = self.type_images(s, tail)
        target = g("MoreTypes", b, rest)
        return target, self.prove("ImageTypesNext", (s, ts, target), p, q)

    @share
    def typed(self, t):
        g = self.g
        op, *args = g[t]
        if op == "name":
            i = args[0] + 1
            return self.context[i][1][1], self.assume(i)
        if op == "Lambda":
            a, body = args
            z = g("name", len(self.context) - 1)
            p = self.type(a)
            self.context += (("typing", (z, a)),)
            b, q = self.typed(g.change(body, z))
            self.context = self.context[:-1]
            T = g("Fun", a, b)
            return T, self.prove("Abstraction", (t, T), p, q)
        if op == "Apply":
            fun, p = self.typed(args[0])
            T = g[fun][2]
            _, q = self.typed(args[1])
            return T, self.prove("Application", (t, T), p, q)
        if op == "Var":
            T = args[1]
            return T, self.prove("Variable", (t, T), self.type(T))
        if op == "Const":
            k, T = args
            scheme = self.schemes[k]
            p = self.prove("ImportedConst", (k, scheme), self.registered(k, g("Scheme", scheme)))
            s = self.instance(scheme, T)
            actual, q = self.type_image(s, scheme)
            assert actual == T
            return T, self.prove("UseConst", (t, T), p, self.type(T), q)
        [a] = args
        if op == "Equal":
            T = g("Fun", a, g("Fun", a, g.bool))
            return T, self.prove("Equality", (t, T), self.type(a))
        assert op == "Select"
        T = g("Fun", g("Fun", a, g.bool), a)
        return T, self.prove("Selection", (t, T), self.type(a))

    @share
    def propositions(self, H):
        g = self.g
        if H == g.empty:
            return self.prove("PropositionsNil", (H,))
        _, p, hs = g[H]
        return self.prove("PropositionsNext", (H,), self.typed(p)[1], self.propositions(hs))

    @share
    def member(self, t, H):
        _, p, hs = self.g[H]
        if t == p:
            return self.prove("MemberFirst", (t, H))
        return self.prove("MemberNext", (t, H), self.member(t, hs))

    @share
    def insert(self, t, H):
        g = self.g
        if H == g.empty or t < g[H][1]:
            result = g("Add", t, H)
            return result, self.prove("InsertFirst", (t, H, result))
        _, p, hs = g[H]
        if p == t:
            return H, self.prove("InsertKnown", (t, H, H), self.member(t, H))
        tail, proof = self.insert(t, hs)
        result = g("Add", p, tail)
        return result, self.prove("InsertNext", (t, H, result), proof)

    @share
    def union(self, G, H):
        g = self.g
        if G == g.empty:
            return H, self.prove("UnionNil", (G, H, H))
        _, p, gs = g[G]
        tail, left = self.union(gs, H)
        result, right = self.insert(p, tail)
        return result, self.prove("UnionNext", (G, H, result), left, right)

    @share
    def remove(self, p, H):
        g = self.g
        if H == g.empty:
            return H, self.prove("RemoveNil", (p, H, H))
        _, q, hs = g[H]
        tail, proof = self.remove(p, hs)
        if p == q:
            return tail, self.prove("RemoveHere", (p, H, tail), proof)
        result = g("Add", q, tail)
        return result, self.prove("RemoveNext", (p, H, result), proof)

    @share
    def away(self, x, t):
        g = self.g
        op, *args = g[t]
        if op == "Apply":
            return self.prove("AwayApp", (x, t), *(self.away(x, u) for u in args))
        if op == "Lambda":
            return self.prove("AwayAbs", (x, t), self.away(x, g.change(args[1], g("Equal", g.bool))))
        return self.prove("Away" + ("Eq" if op == "Equal" else op), (x, t))

    @share
    def absent(self, x, H):
        g = self.g
        if H == g.empty:
            return self.prove("AbsentNil", (x, H))
        _, p, hs = g[H]
        return self.prove("AbsentNext", (x, H), self.away(x, p), self.absent(x, hs))

    @share
    def type_map(self, s):
        g = self.g
        if s == g("NoTypeMap"):
            return self.prove("ReplaceTypesNil", (s,))
        _, _, A, tail = g[s]
        return self.prove("ReplaceTypesNext", (s,), self.type(A), self.type_map(tail))

    @share
    def term_map(self, d):
        g = self.g
        if d == g("NoTermMap"):
            return self.prove("ReplaceTermsNil", (d,))
        _, _, t, tail = g[d]
        return self.prove("ReplaceTermsNext", (d,), self.typed(t)[1], self.term_map(tail))

    @share
    def value(self, d, x):
        g = self.g
        if d == g("NoTermMap"):
            return x, self.prove("ValueNil", (d, x, x))
        _, var, t, tail = g[d]
        if x == var:
            return t, self.prove("ValueHit", (d, x, t))
        result, child = self.value(tail, x)
        return result, self.prove("ValueMiss", (d, x, result), child)

    @share
    def image(self, s, d, t):
        g = self.g
        op, *parts = g[t]
        if op == "name":
            return t, self.assume(parts[0] + 1)
        if op == "Apply":
            f, p = self.image(s, d, parts[0])
            x, q = self.image(s, d, parts[1])
            v = g("Apply", f, x)
            return v, self.prove("ImageApp", (s, d, t, v), p, q)
        if op == "Lambda":
            a, p = self.type_image(s, parts[0])
            z = g("name", len(self.context) - 1)
            self.context += (("image", (s, d, z, z)),)
            b, q = self.image(s, d, g.change(parts[1], z))
            self.context = self.context[:-1]
            v = g("Lambda", a, g.change(b, z, closing=True))
            return v, self.prove("ImageAbs", (s, d, t, v), p, q)
        a, p = self.type_image(s, parts[-1])
        v = g(op, *parts[:-1], a)
        if op == "Var":
            v, q = self.value(d, v)
            return v, self.prove("ImageVar", (s, d, t, v), p, q)
        return v, self.prove("Image" + ("Eq" if op == "Equal" else op), (s, d, t, v), p)

    @share
    def images(self, s, d, H):
        g = self.g
        if H == g.empty:
            return H, self.prove("ImagesNil", (s, d, H, H))
        _, p, hs = g[H]
        q, term = self.image(s, d, p)
        gs, rest = self.images(s, d, hs)
        result, insert = self.insert(q, gs)
        return result, self.prove("ImagesNext", (s, d, H, result), term, rest, insert)

    @share
    def type_variables(self, t):
        g = self.g
        op, *args = g[t]
        if op == "TVar":
            return frozenset(args)
        if op in ("Bool", "Ind", "NoTypes"):
            return frozenset()
        if op in ("Var", "Const", "TyOp"):
            return self.type_variables(args[1])
        if op == "Lambda":
            args[1] = g.change(args[1], g("Equal", g.bool))
        return frozenset().union(*(self.type_variables(x) for x in args))

    @share
    def occurs(self, n, t):
        g = self.g
        op, *parts = g[t]
        if op == "TVar":
            return self.prove("OccursVar", (n, t))
        if op == "TyOp":
            return self.prove("OccursOp", (n, t), self.occurs(n, parts[1]))
        if op in ("Fun", "MoreTypes", "Apply", "Lambda"):
            if op == "Lambda":
                parts[1] = g.change(parts[1], g("Equal", g.bool))
            i = 0 if n in self.type_variables(parts[0]) else 1
            labels = {
                "Fun": ("Domain", "Range"),
                "MoreTypes": ("Head", "Tail"),
                "Apply": ("Operator", "Operand"),
                "Lambda": ("Binder", "Body"),
            }
            return self.prove("Occurs" + labels[op][i], (n, t), self.occurs(n, parts[i]))
        labels = {"Const": "Constant", "Var": "Variable", "Equal": "Equality", "Select": "Selection"}
        return self.prove("Occurs" + labels[op], (n, t), self.occurs(n, parts[-1]))

    @share
    def listed(self, n, ns, absent=False):
        g = self.g
        if ns == g("NoVars"):
            assert absent
            return self.prove("NotHere", (n, ns))
        _, m, rest = g[ns]
        if not absent and n == m:
            return self.prove("VarHere", (n, ns))
        return self.prove("NotLater" if absent else "VarLater", (n, ns), self.listed(n, rest, absent))

    @share
    def covers(self, ns, t, term):
        g = self.g
        rule = "CoversTerm" if term else "CoversType"
        if ns == g("NoVars"):
            return self.prove(rule + "Nil", (ns, t))
        _, n, rest = g[ns]
        first = [self.listed(n, rest, True)] if term else []
        return self.prove(rule + "Next", (ns, t), *first, self.occurs(n, t), self.covers(rest, t, term))

    @share
    def within(self, t, ns):
        g = self.g
        op, *args = g[t]
        if op == "TVar":
            return self.prove("WithinVar", (t, ns), self.listed(args[0], ns))
        if op == "TyOp":
            return self.prove("WithinOp", (t, ns), self.within(args[1], ns))
        if op == "Lambda":
            opened = g.change(args[1], g("Equal", g.bool))
            return self.prove("ClosedLambda", (t, ns), self.within(args[0], ns), self.within(opened, ns))
        if op == "Const":
            return self.prove("ClosedConst", (t, ns), self.within(args[1], ns))
        label = (
            "Closed" + op
            if op in ("Apply", "Equal", "Select")
            else "Within" + {"NoTypes": "Nil", "MoreTypes": "Next"}.get(op, op)
        )
        return self.prove(label, (t, ns), *(self.within(a, ns) for a in args))

    def theorem(self, event, prior, claims):
        g = self.g
        label = event.kind
        H, t = event.claim
        args = event.arguments
        parents = [prior[i] for i in event.parents()]
        instance = None
        declarations = []
        if label in ("Export", "Import"):
            [proof] = parents
        else:
            if label == "Axiom":
                parents = [self.supplied(g("Authorized", H, t)), self.propositions(H), self.typed(t)[1]]
            elif label in ("Refl", "Assume", "Beta"):
                parents = [self.typed(args[0])[1]]
            elif label in ("App", "EqMp", "Deduct"):
                (P, x), (Q, y) = map(claims.__getitem__, args)
                if label == "Deduct":
                    P, left = self.remove(y, P)
                    Q, right = self.remove(x, Q)
                    parents.extend((left, right))
                U, proof = self.union(P, Q)
                assert U == H
                parents.append(proof)
            elif label == "Abs":
                v, index = args
                _, n, A = g[v]
                _, lhs, right = g[t]
                left = g[lhs][2]
                parents = [
                    self.type(A),
                    prior[index],
                    self.absent(v, H),
                    self.away(v, left),
                    self.away(v, right),
                ]
                instance = {"n": n}
            elif label == "Subst":
                i, s, d = args
                G, original = claims[i]
                result, premise = self.image(s, d, original)
                hyps, context = self.images(s, d, G)
                if (hyps, result) != event.claim:
                    raise ValueError(f"source substitution {event.address} differs from its proposed image")
                parents.extend((self.type_map(s), self.term_map(d), premise, context))
            elif label == "Define":
                k, body, A = args
                ns = g.variables(sorted(self.type_variables(body)))
                proof = self.prove(
                    "Define",
                    args,
                    self.registered(k, g("Definition", body)),
                    self.typed(body)[1],
                    self.within(body, ns),
                    self.covers(ns, A, False),
                )
                declarations.append(self.establish(g("Defines", *args), proof, "Constant"))
                label = "DefinitionRule"
                parents = [proof]
            elif label in ("AbsRep", "RepAbs"):
                i, k, a, r, ns = args
                _, pred, witness = g[claims[i][1]]
                A = g.sorts[witness]
                data = k, ns, pred, a, r, A
                if label == "AbsRep":
                    proof = self.prove(
                        "DefineType",
                        data,
                        self.registered(k, g("TypeDefinition", ns, pred, a, r)),
                        self.registered(a, g("Abstraction", k)),
                        self.registered(r, g("Representation", k)),
                        prior[i],
                        self.typed(witness)[1],
                        self.within(pred, ns),
                        self.covers(ns, pred, True),
                    )
                    self.type_proofs[data] = proof
                    declarations.append(self.establish(g("DefinesType", *data), proof, "Operator"))
                types = [g("TVar", n) for n in g.sequence(ns, "MoreVars")]
                ts = g.chain("NoTypes", "MoreTypes", types)
                parents = [self.type_proofs[data], self.arguments(ns, ts)]
            else:
                raise ValueError(f"unknown OpenTheory operation {label}")
            proof = self.prove(label, event.claim, *parents, instance=instance)
        return proof, declarations


def signature(g, entries):
    if not entries:
        return g("NoNames")
    head = entries.get(g("Here"), g("Vacant"))
    children = {"Left": {}, "Right": {}}
    for key, entry in entries.items():
        side, *rest = g[key]
        if side != "Here":
            children[side][rest[0]] = entry
    return g("At", head, signature(g, children["Left"]), signature(g, children["Right"]))


def premises(g, grants):
    paths = {}

    def combine(items):
        if not items:
            return g("Nothing")
        if len(items) == 1:
            return g("Single", items[0])
        mid = len(items) // 2
        return g("Both", combine(items[:mid]), combine(items[mid:]))

    tree = combine(list(dict.fromkeys(grants)))

    def visit(t, path):
        label, *args = g[t]
        if label == "Both":
            visit(args[0], (*path, ("FactLeft", t)))
            visit(args[1], (*path, ("FactRight", t)))
        elif label == "Single":
            paths[args[0]] = path

    visit(tree, ())
    return tree, paths


def schema(program):
    modes = {name.strip('"'): i for i, name in enumerate(re.findall(r"^\(mode (\S+) ", program, re.M))}
    fams = {name.strip('"'): i for i, name in enumerate(re.findall(r"^\(family (\S+) ", program, re.M))}
    rules = {
        name: (i, mode.strip('"'))
        for i, (name, mode) in enumerate(re.findall(r"^\(infer (\S+).* --- \(([^ )]+)", program, re.M))
    }
    if len(rules) != program.count("(infer "):
        raise ValueError("unrecognized inference schema")
    return modes, fams, rules
