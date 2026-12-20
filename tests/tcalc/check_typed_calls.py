#!/usr/bin/env python3
"""Replay typed comparison certificates over the original LeanKernel calls."""

import argparse
import json
from pathlib import Path

from guest_derivations import (
    ComputationError, SharedTerms, compile_source, computed, execute, forms, proof_statement,
    render, sort_text,
)
from lean_declarations import HOST, MODE, PASSED, RES, count, number, sequence, truth, unquote
from lean_typed_derivation import (
    Claim, Evidence, EXPR, REDUCTION, RESULT, YES, TypedDerivation, assemble_typed, exploratory,
    operation, same_proposition,
)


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
    # The nearest declaration is kept exactly, even for an open term.
    outer = "lds.cons", ("ld.c", t), ("lds.cons", ("ld.c", a), gamma)
    extended = graph.under(outer, body)
    graph.submit(binary, program, work / "OuterContext.receipt", extended, budget)
    changed = "lds.cons", ("ld.c", a), local
    wrong = (*extended.term[:2], changed, *extended.term[3:])
    graph.submit(binary, program, work / "OuterContext.refused", extended, budget, change=wrong)
    closed = graph.under(local, domain)
    graph.submit(binary, program, work / "OuterClosed.receipt", closed, budget)

    # A conversion may have a universe only after reducing its own type.
    # Check both beta steps and reject bypassing the second conversion.
    types = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
    # The same variable and type can expose different local values.
    first, second = [sequence("lds", [("ld.l", t, v)]) for v in (a, redex)]
    left, right = (types.step(g, b, False) for g in (first, second))
    assert left.term[4] == a and right.term[4] == redex
    assert types.step(first, b, False) == left
    deeper = sequence("lds", [("ld.l", t, a), ("ld.c", t)])
    transported = types.step(deeper, b, False)
    assert transported.term[-1] == ("ev.outer", first, left.term[-1])
    types.graph.submit(binary, program, work / "LocalExtended.receipt", transported, budget)
    nearer = sequence("lds", [("ld.c", t), ("ld.l", t, a)])
    types.graph.submit(
        binary, program, work / "LocalExtended.refused", transported, budget,
        change=(*transported.term[:2], nearer, *transported.term[3:]),
    )
    types.graph.submit(binary, program, work / "LocalValue.receipt", left, budget)
    types.graph.submit(binary, program, work / "LocalRedex.receipt", right, budget)
    changed = (*left.term[:2], second, *left.term[3:])
    types.graph.submit(
        binary, program, work / "LocalValue.refused", left, budget, change=changed
    )

    # The local value is the domain of an identity. Its substitution
    # changes both the body and the dependent type of that body.
    identity = "e.lam", b, b
    immediate = "e.let", t, a, identity
    indirect = "e.let", t, redex, identity
    bindings = types.equal(gamma, immediate, indirect)
    contracted = types.step(gamma, immediate, False)
    assert bindings.term[6][0] == "ev.let" and contracted.term[6][0] == "ev.zeta"
    assert bindings.term[5] == contracted.term[5] == ("e.pi", a, a)
    assert contracted.term[4] == ("e.lam", a, b)
    for label, proof in (("Let", bindings), ("Zeta", contracted)):
        types.graph.submit(binary, program, work / f"{label}.receipt", proof, budget)
        other = (*proof.term[:3], indirect, *proof.term[4:])
        types.graph.submit(binary, program, work / f"{label}.refused", proof, budget, change=other)
        disabled = ("kx", truth(False), *types.k[2:])
        request = ("compare", disabled, *proof.term[2:])
        types.graph.submit(
            binary, program, work / f"{label}-disabled.refused", proof, budget, change=request
        )
    raw = (*contracted.term[:5], contracted.term[6][1], contracted.term[6])
    types.graph.submit(
        binary, program, work / "Zeta-open-type.refused", contracted, budget, change=raw
    )

    # When the head is a variable, head reduction cannot decide the
    # comparison. Both changed inputs must still admit congruence.
    scope = "lds.cons", ("ld.c", ("e.pi", t, ("e.pi", t, t))), gamma
    lhs = "e.app", ("e.app", b, redex), a
    rhs = "e.app", ("e.app", b, a), redex
    agreement = types.equal(scope, lhs, rhs)
    assert agreement.term[3:6] == (lhs, rhs, t)
    types.graph.submit(binary, program, work / "OpenApplication.receipt", agreement, budget)
    types.graph.submit(
        binary, program, work / "OpenApplication.refused", agreement, budget,
        change=(*agreement.term[:2], gamma, *agreement.term[3:]),
    )

    # Identity and the constant Prop agree at Prop. Asking first for
    # their equality at an arbitrary type would create a false subgoal.
    apply_at_prop = "e.lam", ("e.pi", t, t), ("e.app", b, a)
    left = "e.app", apply_at_prop, ("e.lam", t, b)
    right = "e.app", apply_at_prop, ("e.lam", t, a)
    at_input = types.equal(gamma, left, right)
    universal = "task.synth", local, b, a
    assert all(term[-1] != universal for _, term in types.leaves)
    types.graph.submit(binary, program, work / "ArgumentScope.receipt", at_input, budget)
    wrong = (*at_input.term[:3], left[2], right[2], ("e.pi", t, t), at_input.term[6])
    types.graph.submit(
        binary, program, work / "ArgumentScope.refused", at_input, budget, change=wrong
    )

    # The body type mentions its parameter. Changing the argument
    # requires transport back to the type instantiated on the left.
    moved = types.specialize(gamma, identity, types.beta(gamma, redex))
    assert moved.term[3:6] == (("e.lam", redex, b), ("e.lam", a, b), ("e.pi", redex, redex))
    types.graph.submit(binary, program, work / "DependentArgument.receipt", moved, budget)
    wrong = (*moved.term[:5], ("e.pi", a, a), moved.term[6])
    types.graph.submit(
        binary, program, work / "DependentArgument.refused", moved, budget, change=wrong
    )

    # An outer search currently occupies a domain needed by a nested
    # product. Repeating the same attempt stays pending. Releasing that
    # domain must wake the enclosing comparison through its inner product.
    waiting = TypedDerivation(binary, program, HOST[2], count(0), 1, budget)
    obstacle = gamma, a, a
    nested = "e.pi", ("e.pi", a, a), t
    goal = gamma, nested, nested
    waiting.active.add(obstacle)
    for _ in range(3):
        try:
            waiting.equal(*goal)
        except ComputationError as reason:
            assert (reason.stage, reason.verdict) == ("typed-proposal", "pending")
        else:
            raise AssertionError("an occupied nested domain supplied its own proof")
    assert obstacle in waiting.suspended["active", goal][0]["active"]
    waiting.active.remove(obstacle)
    ready = waiting.equal(*goal)
    waiting.graph.submit(binary, program, work / "Resumed.receipt", ready, budget)
    waiting.graph.submit(
        binary, program, work / "Resumed.refused", ready, budget,
        change=(*ready.term[:5], a, ready.term[6]),
    )

    # A head comparison can depend on that same unavailable subproof.
    # Its reduction must wake too, including when a repeated child was
    # already suspended rather than queried again.
    heads = TypedDerivation(binary, program, HOST[2], count(0), 1, budget)
    kind = "e.sort", ("lv.imax", ("lv.imax", t[1], t[1]), u)
    call_site = gamma, ("e.app", ("e.lam", kind, b), nested), False
    heads.active.add(obstacle)
    for _ in range(3):
        try:
            heads.step(*call_site)
        except ComputationError as reason:
            assert (reason.stage, reason.verdict) == ("typed-proposal", "pending")
        else:
            raise AssertionError("a redex consumed an unavailable proof")
    assert obstacle in heads.suspended["stepping", call_site][0]["active"]
    heads.active.remove(obstacle)
    ready = heads.step(*call_site)
    assert ready.term[4] == nested
    heads.graph.submit(binary, program, work / "ResumedHead.receipt", ready, budget)
    heads.graph.submit(
        binary, program, work / "ResumedHead.refused", ready, budget,
        change=(*ready.term[:4], a, *ready.term[5:]),
    )

    beta_type = types.beta(gamma, ("e.app", ("e.lam", t, t), a))
    beta_sort = types.beta(gamma, ("e.app", ("e.lam", t, sort), a))
    aliased = types.convert(types.graph.reverse(beta_type), types.graph.reverse(beta_sort))
    original = types.equal(gamma, a, a)
    nested = types.convert(original, aliased)
    types.graph.submit(binary, program, work / "Universe.receipt", nested, budget)
    shortcut = types.compare(
        "Conversion", gamma, a, a, beta_type.term[3],
        ("ev.cast", t, u, aliased.term[6], original.term[6]), aliased, original,
    )
    types.graph.submit(
        binary, program, work / "Universe.refused", shortcut, budget, change=shortcut.term
    )
    # Only the right side exposes a binder after reduction. Literal
    # comparison of the exposed domains would miss both equalities.
    for label, left, hidden in (
        ("Product", ("e.pi", a, a), ("e.pi", b, ("e.bvar", count(1)))),
        ("Lambda", ("e.lam", a, b), ("e.lam", b, b)),
    ):
        right = "e.app", ("e.lam", t, hidden), redex
        alias = types.common_reduct(gamma, left, right)
        types.graph.submit(binary, program, work / f"{label}AfterBeta.receipt", alias, budget)
        other = (*alias.term[:4], b, *alias.term[5:])
        types.graph.submit(
            binary, program, work / f"{label}AfterBeta.refused", alias, budget, change=other
        )

    # Standalone type inference compares argument domains syntactically.
    # An application whose argument needs beta conversion still checks.
    ident = "e.lam", a, b
    arrow = "e.pi", a, a
    ctx = "lds.cons", ("ld.c", redex), gamma
    subject = "e.app", ident, b
    for label, operation_name, category, context, expression, expected in (
        ("Inferred", "chk.infer", ("Opt", EXPR), gamma, ident, ("opt.some", EXPR, arrow)),
        ("UniverseOf", "chk.inferSort", ("Res", ("Level",)), gamma, a, ("res.ok", ("Level",), t[1])),
        ("NeedsConversion", "chk.infer", ("Opt", EXPR), ctx, subject, ("opt.none", EXPR)),
    ):
        answer = types.ask(category, operation_name, types.k, g, context, expression)
        assert answer.value == expected
        types.graph.submit(binary, program, work / f"{label}.receipt", answer, budget)
    converted = types.cast(types.equal(ctx, subject, subject), a)
    types.graph.submit(binary, program, work / "AfterConversion.receipt", converted, budget)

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

    # Each cut cites its predecessor twice. Retain the same terms even
    # when the chain exceeds the host language's usual recursion depth.
    depth = 1280
    repeated = app
    for _ in range(depth):
        repeated = graph.join(repeated, repeated)
    packed = graph.submit(binary, program, work / "Shared.receipt", repeated, budget, shared_goal=True)
    evidence = proof_statement(packed)[2][-1]
    for _ in range(depth):
        assert evidence[0] == '"ev.trans"' and evidence[2] is evidence[3]
        evidence = evidence[2]
    assert evidence[0] == '"ev.app"'
    graph.submit(
        binary, program, work / "Shared.refused", repeated, budget,
        change=(*repeated.term[:5], a, repeated.term[6]), shared_goal=True,
    )

    # Reuse a proof from a different table, twice. The surrounding
    # inference rechecks the nested derivation, even at this depth.
    host_app = types.application(gamma, redex, redex)
    for _ in range(depth):
        host_app = types.graph.join(host_app, host_app)
    host_app = types.graph.join(host_app, types.beta(gamma, redex))
    proposal = types.graph.submit(
        binary, program, work / "HostShared.receipt", host_app, budget, shared_goal=True
    )
    reuse = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
    cut = reuse.cite(program, proposal)
    assert reuse.equal(gamma, redex, a) is cut
    reverse = reuse.equal(gamma, a, redex)
    assert reverse.term[6] == ("ev.symm", cut.term[6])
    assert reuse.step(gamma, redex, False) is cut
    raised = reuse.step(local, redex, False)
    assert raised.term[6] == ("ev.outer", gamma, cut.term[6])
    via = reuse.graph.join(cut, reverse)
    replayed = reuse.graph.submit(
        binary, program, work / "Cited.receipt", via, budget
    )
    assert len(SharedTerms(replayed)) - len(SharedTerms(proposal)) < 20
    later = program + '\n(relation-table "quot-init" (sorts "Bool") (tuple ("bool.t")))\n'
    for action in (
        lambda: reuse.cite(later, proposal),
        lambda: graph.obj(cut.term[-1]),
        lambda: reuse.cite(program, packed),
    ):
        try:
            action()
        except ValueError:
            pass
        else:
            raise AssertionError("a comparison crossed its theory, table or setting")
    broken = proposal.replace('"Application"', '"Conversion"', 1)
    assert broken != proposal
    invalid = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
    cited = invalid.cite(program, broken)
    forged = invalid.graph.join(cited, invalid.equal(gamma, a, redex))
    invalid.graph.submit(
        binary, program, work / "Cited.refused", forged, budget, change=forged.term
    )

    # A previous proposal never supplies an answer on its own. The
    # receiving checker replays it, and searches again on a miss.
    from tempfile import TemporaryDirectory
    import zlib

    with TemporaryDirectory(dir=work) as temp:
        path = Path(temp)
        saved = path / "first.calls"
        query = "num.le", f, g
        initial = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
        with initial.saved_calls(saved, saved):
            assert initial.ask("Bool", *query).value == truth(True)
        resumed = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
        with resumed.saved_calls(path / "second.calls", saved):
            assert resumed.ask("Bool", *query).value == truth(True)
            assert resumed.ask("Bool", "num.le", g, f).value == truth(False)
            assert resumed.resumed == 1
        changed = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
        with changed.saved_calls(saved, saved):
            db = changed.calls[0]
            [raw] = db.execute("SELECT proposal FROM calls").fetchone()
            text = zlib.decompress(raw)
            wrong = text.replace(b'"bool.t"', b'"bool.f"', 1)
            assert text != wrong
            db.execute("UPDATE calls SET proposal = ?", (zlib.compress(wrong),))
            assert changed.ask("Bool", *query).value == truth(True)
            assert changed.resumed == 0
        fresh = TypedDerivation(binary, later, HOST[2], count(0), 16, budget)
        with fresh.saved_calls(path / "third.calls", saved):
            assert fresh.ask("Bool", *query).value == truth(True)
            assert fresh.resumed == 0

        # Drafts retain references until the complete proof is ready.
        # Discarded branches need no proof bytes. A selected call must
        # keep its exact fragment, and replay checks the fragment itself.
        draft = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
        journal = path / "draft.calls"
        with draft.saved_calls(journal, saved, draft=True):
            claim = draft.ask("Bool", *query)
            assert draft.resumed == 1
            db = draft.calls[0]
            witness = draft.graph.assemble(claim.witness, db)
            proposed = Claim(claim.sort, claim.term, claim.value, witness)
            draft.graph.submit(binary, program, work / "Assembled.receipt", proposed, budget)
            db.execute("UPDATE calls SET proposal = ?", (zlib.compress(wrong),))
            try:
                draft.graph.assemble(claim.witness, db)
            except ValueError as error:
                assert "changed during assembly" in str(error)
            else:
                raise AssertionError("an earlier reference silently changed its proof")

            # The edited request is not used by this proof. Both
            # occurrences of the comparison have to be restored.
            cited = draft.cite(program, proposal)
            joined = draft.graph.join(cited, draft.graph.reverse(cited))
            draft.graph.store_draft(joined, db, program)

        resumed_file = path / "draft.proposal"
        try:
            assemble_typed(resumed_file, later)
        except ValueError as error:
            assert "no complete draft" in str(error)
        else:
            raise AssertionError("a draft was restored under a different theory")
        assemble_typed(resumed_file, program)
        restored = resumed_file.read_text()
        assert same_proposition(restored, replayed)
        [reply] = execute(binary, program, restored, budget)
        assert reply.startswith("(proof checked "), reply
        (work / "Restored.receipt").write_text(restored)

        edited = TypedDerivation(binary, program, HOST[2], count(0), 16, budget)
        with edited.saved_calls(path / "other.calls", journal, draft=True):
            claim = edited.ask("Bool", *query)
            assert edited.resumed == 1 and claim.value == truth(False)
            witness = edited.graph.assemble(claim.witness, edited.calls[0])
            invalid = Claim(claim.sort, claim.term, claim.value, witness)
            edited.graph.submit(
                binary, program, work / "Assembled.refused", invalid, budget, change=claim.term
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

    # The same identity can unfold at its constant or use an equation at
    # its whole application. The argument here is bound at the call site.
    from lean_declarations import Environment

    signature, identity = ("e.pi", t, t), ("e.lam", t, b)
    constant = "e.const", c, ("lvs.nil",)
    use = "e.app", constant, b
    law = "eqn.mk", count(0), ("e.lam", t, use), identity, signature, truth(False)
    env = Environment()
    env.install(("ci.defnInfo", c, count(0), signature, identity, ("safety.safe",)))
    unsafe = (*law[:-1], truth(True))
    for label, equations in (("Unfold", []), ("Equation", [unsafe, law])):
        env.equations[c] = equations
        theory = program + "\n" + env.tables({"keys": []})
        run = TypedDerivation(binary, theory, HOST[2], count(0), 16, budget)
        path = run.spine_step(local, use)
        expected = "compare", run.k, local, use, ("e.app", identity, b), t
        assert path and path.term[:6] == expected
        direct = run.graph.leaf(
            run.ask(REDUCTION, "chk.stepJ", run.k, number(16), local, truth(True), truth(False), use)
        )
        assert direct.term[:6] == expected
        run.graph.submit(binary, theory, work / f"{label}.receipt", path, budget)
        run.graph.submit(binary, theory, work / f"{label}Direct.receipt", direct, budget)
        shifted = (*path.term[:4], ("e.app", identity, a), *path.term[5:])
        run.graph.submit(binary, theory, work / f"{label}.refused", path, budget, change=shifted)

    # Two distinct proofs with the same endpoints. The direct step unfolds
    # the function. Reducing the argument first enables the stated equation.
    at_prop = "e.app", constant, a
    subject = "e.app", constant, redex
    case = "eqn.mk", count(0), at_prop, a, t, truth(False)
    env.equations[c] = [case]
    theory = program + "\n" + env.tables({"keys": []})
    run = TypedDerivation(binary, theory, HOST[2], count(0), 16, budget)
    direct = run.graph.leaf(
        run.ask(REDUCTION, "chk.stepJ", run.k, number(16), local, truth(True), truth(False), subject)
    )
    major = run.spine_step(local, subject)
    assert direct.term[4] == ("e.app", identity, redex) and major.term[4] == at_prop
    left = run.graph.chain([direct, run.beta(local, direct.term[4]), run.beta(local, redex)])
    right = run.graph.join(major, run.spine_step(local, at_prop))
    assert left.term[:6] == right.term[:6] == ("compare", run.k, local, subject, a, t)
    assert left.term[6] != right.term[6]
    for label, proof in (("FunctionFirst", left), ("ArgumentFirst", right)):
        run.graph.submit(binary, theory, work / f"{label}.receipt", proof, budget)
    changed = (*right.term[:4], t, *right.term[5:])
    run.graph.submit(binary, theory, work / "ArgumentFirst.refused", right, budget, change=changed)


def check_equal_sums(run, add, nat, work, budget):
    """The two sums agree even though neither pair of arguments does."""
    ctx = ("lds.nil",)
    zero, one, two = (("e.nat", number(i)) for i in range(3))
    left = "e.app", ("e.app", add, one), one
    right = "e.app", ("e.app", add, two), zero
    proof = run.equal(ctx, left, right)
    assert proof.term[3:6] == (left, right, nat)
    unequal = "task.synth", ctx, one, two
    assert all(term[-1] != unequal for _, term in run.leaves)
    run.graph.submit(run.binary, run.program, work / "same-sum.receipt", proof, budget)
    changed = "e.app", ("e.app", add, two), one
    run.graph.submit(
        run.binary, run.program, work / "same-sum.refused", proof, budget,
        change=(*proof.term[:4], changed, *proof.term[5:]),
    )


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

        # A step can synthesize a convertible type, particularly after a
        # dependent beta reduction. Keep its explicit conversion in this graph.
        run = TypedDerivation(binary, program, HOST[2], count(0), 32, 2400000)
        assert k == run.k
        run.graph = graph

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
                edge = run.cast(graph.leaf(result), ty)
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
    typed = TypedDerivation(binary, program, active[5], count(0), 16, 500_000)
    assert typed.k == active
    two = "e.nat", number(2)
    hidden = "e.app", ("e.lam", nat, ("e.bvar", count(0))), two
    for op in families.operations:
        symbol = op["constant"][1]
        operator = expression(["const", op["constant"]])
        ty = expression(["const", op["result"]])
        # The operation acts only after the argument has become a literal.
        application = "e.app", ("e.app", operator, hidden), two
        exposed = typed.step(("lds.nil",), application, False)
        assert exposed.term[4] == ("e.app", ("e.app", operator, two), two)
        result = typed.step(("lds.nil",), exposed.term[4], False)
        assert result.term[4:6] == (expression(op["sample"]), ty)
        proof = typed.graph.join(exposed, result)
        typed.graph.submit(binary, program, work / f"{symbol}-input.receipt", proof, budget)
        typed.graph.submit(
            binary, program, work / f"{symbol}-input.refused", proof, budget,
            change=("compare", k, *proof.term[2:]),
        )
        examples = [(2, 2, op["sample"])]
        if symbol == "add":
            check_equal_sums(typed, operator, ty, work, budget)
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
