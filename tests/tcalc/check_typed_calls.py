#!/usr/bin/env python3
"""Replay typed comparison certificates over the original LeanKernel calls."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from tempfile import NamedTemporaryFile

from guest_derivations import (
    ComputationError,
    Free,
    compile_source,
    computed,
    execute,
    fold_table,
    forms,
    invoke,
    proof_statement,
    render,
    sort_text,
    write_shared,
)
from lean_declarations import HOST, MODE, PASSED, RES, count, number, sequence, truth, unquote


EXPR = ("Expr",)
RESULT = "Res", EXPR
REDUCTION = "Res", ("Pair", EXPR, EXPR)
YES = ("yes",)


@dataclass(frozen=True)
class Claim:
    sort: object
    term: tuple
    value: tuple
    witness: int


class Evidence:
    """Combine candidate fragments by their full structural keys."""

    def __init__(self):
        self.terms = []
        self.slots = {}

    def add(self, node):
        if isinstance(node, tuple) and node[0] == "app":
            node = "app", sys.intern(node[1]), *node[2:]
        if node not in self.slots:
            self.terms.append(node)
            self.slots[node] = len(self.terms)
        return self.slots[node]

    def app(self, head, *args):
        return self.add(("app", json.dumps(head), *args))

    def obj(self, item):
        # A diagonal cites the same proof twice. Visit each object
        # once while its owning term is alive, then discard the map.
        seen = {}

        def visit(value):
            key = id(value)
            if key not in seen:
                if isinstance(value, Free):
                    name = self.app("Free", self.add(json.dumps(value.sort)))
                    slot = self.app(",", name, self.add(json.dumps(value.label)))
                else:
                    op, *args = value
                    slot = self.app(",", self.add(json.dumps(op)), *map(visit, args))
                seen[key] = slot
            return seen[key]

        return visit(item)

    def type(self, sort):
        return self.obj(sort) if isinstance(sort, tuple) else self.add(json.dumps(sort))

    def import_witness(self, payload):
        """One pass over an untrusted topological table, without expansion."""
        kind, (table, *nodes), root = payload
        assert (kind, table) == ("shared", "terms")
        return fold_table(nodes, root, self.add)

    def imported(self, text):
        [(head, sort, term, arrow, result, witness)] = forms(text)
        assert (head, arrow) == ("prove", "~>")
        ty = unquote(sort) if isinstance(sort, tuple) else json.loads(sort)
        return Claim(ty, unquote(term), unquote(result), self.import_witness(witness))

    def premise(self, claim):
        return self.app(
            "step", self.type(claim.sort), self.obj(claim.term), self.obj(claim.value), claim.witness
        )

    def conclusion(self, rule, sort, value, term, *premises):
        here = self.app(",", self.app("at"))
        children = self.app("premises", *map(self.premise, premises))
        edge = self.app("rewrite", self.add(json.dumps(rule)), here, self.obj(value), children)
        return Claim(sort, term, value, self.app("witness", edge))

    def leaf(self, call):
        head, k, f, gamma, *fields = call.term
        if head == "chk.stepJ":
            d, n, x = fields
            result, ty, pair = call.value
            assert call.sort == REDUCTION and result == "res.ok" and ty == REDUCTION[1]
            assert pair[:3] == ("pr.mk", EXPR, EXPR)
            y, t = pair[3:]
            tag, p = "CheckedStep", ("ev.step", f, d, n)
        else:
            assert head == "chk.checkRes" and call.sort == RES and call.value == PASSED
            x, y, t = fields
            tag, p = "CheckedType", ("ev.check", f)
        return self.conclusion(tag, "Yes", YES, ("compare", k, gamma, x, y, t, p), call)

    def reverse(self, claim):
        _, k, gamma, x, y, t, p = claim.term
        return self.conclusion("Symmetry", "Yes", YES, ("compare", k, gamma, y, x, t, ("ev.symm", p)), claim)

    def join(self, left, right):
        _, k, gamma, x, mid, t, p = left.term
        _, k2, gamma2, other, y, u, q = right.term
        if (k, gamma, mid, t) != (k2, gamma2, other, u):
            raise ValueError("the typed cut does not match")
        return self.conclusion(
            "Transitivity", "Yes", YES, ("compare", k, gamma, x, y, t, ("ev.trans", mid, p, q)), left, right
        )

    def chain(self, claims):
        if not claims:
            raise ValueError("a typed comparison needs evidence")
        if len(claims) == 1:
            return claims[0]
        half = len(claims) // 2
        return self.join(self.chain(claims[:half]), self.chain(claims[half:]))

    def submit(self, binary, program, path, claim, budget, *, change=None, release=False, shared_goal=False):
        target = claim.term if change is None else change
        if shared_goal:
            # Evidence may itself be an operand. Keep repeated citations
            # shared in the claim as well as in its proof.
            goal = self.app(
                "prove", self.type(claim.sort), self.obj(target), self.app("~>"),
                self.obj(claim.value), claim.witness,
            )
        # At a declaration boundary no later proof can cite this table.
        # Free the construction index before writing the final receipt.
        if release:
            self.slots.clear()
        # Stream the graph to the interpreter. Read back the exact
        # submitted command only after the checker has released its copy.
        with NamedTemporaryFile(mode="w+", encoding="utf-8", dir=path.parent, suffix=".tcalc") as source:
            source.write(program + "\n")
            start = source.tell()
            if shared_goal:
                source.write("(check-proof ")
                write_shared(source, self.terms, goal)
            else:
                source.write(f"(prove {sort_text(claim.sort)} {render(target)} ~> {render(claim.value)} ")
                write_shared(source, self.terms, claim.witness)
            source.write(")\n")
            if release:
                self.terms.clear()
            source.seek(0)
            [reply] = invoke(binary, budget, path.name, stdin=source)
            source.seek(start)
            receipt = source.read()
        expected = "checked" if change is None else "invalid-witness"
        if not reply.startswith(f"(proof {expected} "):
            path.with_suffix(".unverified").write_text(receipt)
            observed = forms(reply)[0]
            raise ComputationError(
                "replay", observed[1], f"{path.name}: expected {expected}, received {reply}", receipt
            )
        path.write_text(receipt)
        print(path.name, path.stat().st_size, "bytes", reply, flush=True)
        return receipt


def call(binary, program, graph, sort, term, budget):
    value, proof = computed(binary, program, sort, render(term), budget)
    return Claim(sort, term, unquote(forms(value)[0]), graph.import_witness(forms(proof)[0]))


def controls(binary, program, work, budget):
    k = ("kx", *MODE, ("env.host",), ("eqns.nil",), ("ops.nil",), count(0), ("safety.safe",))
    gamma = ("lds.nil",)
    a = "e.sort", ("lv.zero",)
    t = "e.sort", ("lv.succ", ("lv.zero",))
    b = "e.bvar", count(0)
    redex = "e.app", ("e.lam", t, b), a
    f, g = number(5), number(9)
    graph = Evidence()
    step = graph.leaf(
        call(
            binary,
            program,
            graph,
            REDUCTION,
            ("chk.stepJ", k, f, gamma, truth(True), truth(False), redex),
            budget,
        )
    )
    direct = graph.leaf(call(binary, program, graph, RES, ("chk.checkRes", k, f, gamma, a, a, t), budget))
    le = call(binary, program, graph, "Bool", ("num.le", f, g), budget)

    def lift(x, label, expected):
        task = "task.synth", gamma, x, x
        original = call(binary, program, graph, RESULT, ("chk.run", k, f, task), budget)
        assert original.value == expected
        return graph.conclusion(label, RESULT, expected, ("settled", k, f, g, task), le, original)

    success = lift(a, "SettledValue", ("res.ok", EXPR, t))
    refusal = lift(b, "SettledRefusal", ("res.no", EXPR))
    graph.submit(binary, program, work / "refusal.receipt", refusal, budget)
    graph.submit(
        binary,
        program,
        work / "decreasing.refused",
        refusal,
        budget,
        change=("settled", k, g, f, refusal.term[-1]),
    )
    typed = graph.conclusion(
        "SynthesizedType", "Yes", YES, ("compare", k, gamma, a, a, t, ("ev.synth", f, g)), success
    )
    chain = graph.chain([step, direct, typed, graph.reverse(step)])
    graph.submit(binary, program, work / "typed.receipt", chain, budget)
    graph.submit(
        binary,
        program,
        work / "other-type.refused",
        chain,
        budget,
        change=(*chain.term[:5], a, chain.term[6]),
    )
    exhausted = ("settled", k, number(0), g, success.term[-1])
    zero = call(binary, program, graph, "Bool", ("num.le", number(0), g), budget)
    timed = call(binary, program, graph, RESULT, ("chk.run", k, number(0), success.term[-1]), budget)
    assert timed.value == ("res.out", EXPR)
    borrowed = graph.conclusion("SettledRefusal", RESULT, ("res.no", EXPR), exhausted, zero, timed)
    graph.submit(binary, program, work / "exhaustion.refused", borrowed, budget, change=exhausted)

    # Exercise congruence and conversion even on examples where a direct
    # comparison would already suffice. The lambda body is an open term.
    u = "lv.succ", t[1]
    sort = "e.sort", u
    local = "lds.cons", ("ld.c", t), gamma

    def checked(ctx, term, ty):
        source = "chk.checkRes", k, g, ctx, term, term, ty
        return graph.leaf(call(binary, program, graph, RES, source, budget))

    domain = checked(gamma, t, sort)
    body = checked(local, b, t)
    pi = "e.pi", t, t
    lam = redex[1]

    def reflexive(rule, term, ty, ev, *premises):
        goal = "compare", k, gamma, term, term, ty, ev
        clause = graph.conclusion(rule, "Yes", YES, goal, *premises)
        graph.submit(binary, program, work / f"{rule}.receipt", clause, budget)
        graph.submit(binary, program, work / f"{rule}.refused", clause, budget, change=(*goal[:5], a, ev))
        return clause

    abstract = reflexive("Abstraction", lam, pi, ("ev.lam", u, domain.term[6], body.term[6]), domain, body)
    inside = checked(local, t, sort)
    reflexive(
        "Product",
        pi,
        ("e.sort", ("lv.imax", u, u)),
        ("ev.pi", u, u, domain.term[6], inside.term[6]),
        domain,
        inside,
    )
    inst = call(binary, program, graph, "Expr", ("e.inst", t, a, count(0)), budget)
    instance = call(binary, program, graph, "Expr", ("e.inst", b, a, count(0)), budget)
    beta = "compare", k, gamma, redex, a, t, ("ev.beta", t, body.term[6], direct.term[6])
    split = graph.conclusion("Beta", "Yes", YES, beta, body, direct, instance, inst)
    graph.submit(binary, program, work / "Beta.receipt", split, budget)
    swapped = graph.conclusion("Beta", "Yes", YES, beta, body, direct, inst, instance)
    graph.submit(binary, program, work / "Beta.refused", swapped, budget, change=beta)
    app = reflexive(
        "Application", redex, t, ("ev.app", t, t, abstract.term[6], direct.term[6]), abstract, direct, inst
    )
    reflexive("Conversion", redex, t, ("ev.cast", t, u, domain.term[6], app.term[6]), domain, app)

    # Sharing the entire claim also shares the evidence in its type
    # comparison. Expanding it as a tree would make 2^80 copies.
    repeated = app
    for _ in range(80):
        repeated = graph.join(repeated, repeated)
    packed = graph.submit(binary, program, work / "Shared.receipt", repeated, budget, shared_goal=True)
    evidence = proof_statement(packed)[2][-1]
    for _ in range(80):
        assert evidence[0] == '"ev.trans"' and evidence[2] is evidence[3]
        evidence = evidence[2]
    assert evidence[0] == '"ev.app"'
    graph.submit(
        binary, program, work / "Shared.refused", repeated, budget,
        change=(*repeated.term[:5], a, repeated.term[6]), shared_goal=True,
    )

    # Two distinct variables are equal at a proposition. Changing the
    # type to a universe invalidates that same proof of irrelevance.
    h, gvar, prop = (("e.bvar", count(i)) for i in range(3))
    ctx = sequence("lds", [("ld.c", gvar), ("ld.c", h), ("ld.c", a)])
    prop_type, lhs, rhs = checked(ctx, prop, a), checked(ctx, h, prop), checked(ctx, gvar, prop)
    irrel = ("ev.irrel", prop_type.term[6], lhs.term[6], rhs.term[6])
    claim = "compare", k, ctx, h, gvar, prop, irrel
    irrelevant = graph.conclusion("ByIrrelevance", "Yes", YES, claim, prop_type, lhs, rhs)
    graph.submit(binary, program, work / "Irrelevance.receipt", irrelevant, budget)
    graph.submit(binary, program, work / "Irrelevance.refused", irrelevant, budget, change=(*claim[:5], t, irrel))

    # An explicitly supplied law at one universe parameter. The first
    # slot is unsafe and the second is usable in the safe environment.
    c = "nm.o", ("nm.nil",)
    us = sequence("lvs", [("lv.param", count(0))])
    zero = sequence("lvs", [("lv.zero",)])
    item = "e.const", c, us
    df = "eqn.mk", count(1), item, item, ("e.sort", ("lv.succ", us[1]))
    laws = sequence("eqns", [(*df, truth(True)), (*df, truth(False))])
    state = program + f'\n(relation-table "eqns-for" (sorts "Name" "Eqns") (tuple {render(c)} {render(laws)}))\n'
    ki = ("kx", *MODE, *HOST, count(0), ("safety.safe",))
    value = "e.const", c, zero
    equation = "compare", ki, gamma, value, value, t, ("ev.eqn", c, zero, count(1))
    citation = call(binary, state, graph, "Yes", equation, budget)
    assert citation.value == YES
    graph.submit(binary, state, work / "Law.receipt", citation, budget)
    for name, request in (
        ("wrong-level", (*equation[:-1], ("ev.eqn", c, us, count(1)))),
        ("out-of-range", (*equation[:-1], ("ev.eqn", c, zero, count(2)))),
        ("unsafe-selected", (*equation[:-1], ("ev.eqn", c, zero, count(0)))),
        ("foreign-setting", ("compare", k, *equation[2:])),
    ):
        graph.submit(binary, state, work / f"{name}.refused", citation, budget, change=request)


def replay_comparison(binary, program, path, expected, budget):
    """A stored certificate has to prove this comparison in the current theory."""
    text = path.read_text()
    [(tag, sort, expression, arrow, result, witness)] = forms(text, statement=True)
    if (tag, sort, arrow, result) != ("prove", '"Yes"', "~>", ('"yes"',)):
        raise ValueError(f"{path.name} is not a comparison")
    if witness[0] != "shared" or unquote(expression)[:-1] != expected:
        raise ValueError(f"{path.name} has different operands, context or type")
    [reply] = execute(binary, program, text, budget)
    if not reply.startswith("(proof checked "):
        raise ValueError(f"{path.name} was not rechecked: {reply}")
    print(path.name, "replayed", reply, flush=True)


def arithmetic(binary, program, environment, candidates, work, budget, families, names=None):
    """Check all the requested operations in one immutable, arithmetic-free prelude."""
    from lean_literal_claims import decode
    from lean_typed_derivation import TypedDerivation, exploratory, operation

    families.report(work)
    source = environment.read_text()
    base = [line for line in source.splitlines() if not line.startswith("(relation-table")]
    target = iter(program.splitlines())
    for line in base:
        if line and line not in target:
            raise ValueError(f"the original declaration changed: {line[:80]}")
    tables = [line for line in source.splitlines() if line.startswith("(relation-table")]
    program += "\n" + "\n".join(tables) + "\n"
    (work / "arithmetic.tcalc").write_text(program)
    [keys] = [forms(line)[0][3:] for line in tables if line.startswith('(relation-table "lean-name"')]
    known = {unquote(name)[0]: unquote(value)[2] for tag, name, value in keys if tag == "tuple"}
    if ("nm.nil",) in known.values():
        raise ValueError("the empty name code belongs to Name.anonymous")

    def expression(value):
        return decode(value, known, names)

    nat, zero, succ = (expression(["const", name]) for name in (["Nat"], ["Nat", "zero"], ["Nat", "succ"]))
    graph = Evidence()
    decl = call(binary, program, graph, ("Opt", ("ConstInfo",)), ("env.lookup", HOST[0], nat[1]), budget)
    graph.submit(binary, program, work / "nat-declaration.receipt", decl, budget)
    constructors = sequence("names", [nat[1], zero[1], succ[1]])
    canonical = call(binary, program, graph, "Bool", ("ci.isNat", decl.value[2], constructors), budget)
    if canonical.value != truth(True):
        raise ValueError("the active Nat does not have the declared primitive shape")
    graph.submit(binary, program, work / "nat-shape.receipt", canonical, budget)

    k = ("kx", *MODE, *HOST, count(0), ("safety.safe",))
    f = number(32)
    candidates.mkdir(parents=True, exist_ok=True)
    for label, claim in families.checks.items():
        graph = Evidence()
        context = sequence("lds", [("ld.c", expression(ty)) for ty in claim["context"]])
        left, right, ty = (expression(claim[field]) for field in ("left", "right", "type"))
        path = work / f"arith-{label}.receipt"
        expected = ("compare", k, context, left, right, ty)
        if left == right:
            source_call = "chk.checkRes", k, f, context, left, right, ty
            proof = graph.leaf(call(binary, program, graph, RES, source_call, budget))
            assert proof.term[:-1] == expected
            graph.submit(binary, program, path, proof, budget)
            continue
        if path.exists():
            replay_comparison(binary, program, path, expected, budget)
            continue

        def segment(start, stop, side):
            part = []
            seen = set()
            while start != stop:
                if start in seen:
                    raise ValueError(f"{label} {side} revisited a term without reaching the other side")
                seen.add(start)
                # Compare the arguments as soon as the same operation has
                # appeared at both heads. Fully unfolding it can hide the join.
                if operation(start) and operation(start) == operation(stop):
                    run = TypedDerivation(binary, program, HOST[2], count(0), 32, 2400000)
                    assert k == run.k
                    run.graph = graph
                    try:
                        connection = run.cast(run.application(context, start, stop), ty)
                    except ComputationError as reason:
                        if not exploratory(reason):
                            raise
                    else:
                        print(label, "congruence", len(run.leaves), "calls", flush=True)
                        return stop, [*part, connection]
                task = "chk.stepJ", k, f, context, truth(True), truth(side == "right"), start
                file = candidates / f"arith-{label}-{side}-{len(part)}.receipt"
                if file.exists():
                    # Loaded fragments are untrusted proposals. Their single
                    # combined submission checks every original premise.
                    result = graph.imported(file.read_text())
                    if result.term != task or result.sort != REDUCTION:
                        raise ValueError(f"{file.name} belongs to a different step or scope")
                else:
                    value, proof = computed(
                        binary, program, REDUCTION, render(task), budget, search_budget=2400000
                    )
                    if value == render(("res.no", REDUCTION[1])):
                        break
                    if value == render(("res.out", REDUCTION[1])):
                        raise ComputationError(
                            "certificate", "res.out", f"{label} {side} typed step needs more fuel"
                        )
                    text = f"(prove {sort_text(REDUCTION)} {render(task)} ~> {value} {proof})"
                    file.write_text(text + "\n")
                    result = graph.imported(text)
                edge = graph.leaf(result)
                assert edge.term[5] == ty
                part.append(edge)
                start = edge.term[4]
                print(label, side, len(part), len(graph.terms), "shared operands and citations", flush=True)
            return start, part

        middle, first = segment(left, right, "step")
        endpoint, second = segment(right, middle, "right")
        if endpoint != middle:
            raise ValueError(f"{label}: the typed runs have not reached a common term")
        combined = graph.chain([*first, *(graph.reverse(edge) for edge in reversed(second))])
        assert combined.term[:-1] == expected
        graph.submit(binary, program, path, combined, budget)

    # The operation list changes only after every premise has checked.
    actions = [("op." + op["constant"][1],) for op in families.operations]
    active = (*k[:5], sequence("ops", actions), *k[6:])
    for op in families.operations:
        symbol = op["constant"][1]
        operator = expression(["const", op["constant"]])
        ty = expression(["const", op["result"]])
        examples = [(2, 2, op["sample"])]
        if symbol == "add":
            examples.append((21, 34, ["nat", 55]))
        if symbol == "mul":
            examples += [(2, 21, ["nat", 42]), (3, 4, ["nat", 12])]
        for m, n, result in examples:
            left = "e.app", ("e.app", operator, ("e.nat", number(m))), ("e.nat", number(n))
            if result[0] == "nat":
                other = ["nat", result[1] + 1]
            else:
                other = ["const", ["Bool", "false" if result[1] == ["Bool", "true"] else "true"]]
            checks = [(result, 16, PASSED), (other, 96, ("res.no", ("Unit",)))]
            if symbol == "add":
                checks.append((other, 16, ("res.no" if m == 2 else "res.out", ("Unit",))))
            for expected, fuel, value in checks:
                request = "chk.checkRes", active, number(fuel), ("lds.nil",), left, expression(expected), ty
                graph = Evidence()
                check = call(binary, program, graph, RES, request, budget)
                event = json.dumps("OP-RESULT-" + symbol.upper())
                assert check.value == value and event in graph.slots
                verdict = "equal" if expected == result else "different"
                label = f"{symbol}-{m}-{n}-{verdict}-at-{fuel}"
                proof = graph.leaf(check) if value == PASSED else check
                graph.submit(binary, program, work / f"{label}.receipt", proof, budget)
                if value == PASSED:
                    # Reuse of the proof without the corresponding arithmetic is refused.
                    changed = ("compare", k, *proof.term[2:])
                    graph.submit(binary, program, work / f"{label}.refused", proof, budget, change=changed)
    families.report(work, active=True)
    return active[5]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("module", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--budget", type=int, default=4000000000)
    parser.add_argument("--arithmetic", type=Path, help="a checked LeanKernel environment")
    parser.add_argument("--operation", action="append", help="requested natural operation, default add")
    parser.add_argument("--candidates", type=Path, help="reuse or save individual typed step proposals")
    options = parser.parse_args()
    if options.operation and not options.arithmetic:
        parser.error("--operation requires --arithmetic")
    binary, source, work = (
        options.cetta.resolve(strict=True),
        options.module.resolve(strict=True),
        options.work.resolve(),
    )
    work.mkdir(parents=True, exist_ok=True)
    program = compile_source(binary, source, work)
    controls(binary, program, work, options.budget)
    if options.arithmetic:
        from lean_literal_claims import LiteralFamilies

        arithmetic(
            binary,
            program,
            options.arithmetic,
            options.candidates or work / "steps",
            work,
            options.budget,
            LiteralFamilies(source, options.operation),
        )


if __name__ == "__main__":
    main()
