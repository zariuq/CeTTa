"""Propose explicit derivations of Lean's typed declaration judgment.

All operations and all intermediate types are checked by the authored
CheckedCalls theory. A proposal only becomes usable after root replay.
"""

import json

from check_typed_calls import Claim, Evidence, REDUCTION, RESULT, YES
from guest_derivations import ComputationError, compile_source, execute, forms, proof_statement, proposals, render
from lean_declarations import (
    HOST, MODE, RETURN, WRONG, count, elements, number, readback, sequence, submitted, truth, typed_operands, unquote,
)


EMPTY = ("lds.nil",)
ZERO = ("lv.zero",)


def pending(message):
    return ComputationError("typed-proposal", "pending", message)


def exploratory(error):
    return error.stage == "typed-proposal" or (error.stage == "proposal" and error.verdict == "incomplete")


def declared_head(term):
    while term[0] == "e.app":
        term = term[1]
    return term


def operation(term):
    arity = 0
    while term[0] == "e.app":
        term = term[1]
        arity += 1
    # The same symbol at different universe instances suggests a cut.
    # The function premise still compares both complete instances.
    if arity and term[0] == "e.const":
        return term[:2], arity
    if arity and term[0] == "e.proj":
        return term[:3], arity
    return None


class TypedDerivation:
    """One immutable declaration environment, with typed cuts and shared leaves."""

    def __init__(self, binary, program, operations, universes, fuel, search_budget):
        self.binary = binary
        self.program = program
        self.k = ("kx", *MODE, *HOST[:2], operations, universes, ("safety.safe",))
        self.search_budget = search_budget
        self.fuel = fuel
        # A chain of reductions is separate from the depth allowed for
        # each of its leaves. Follow Check.runChain's initial allowance.
        self.chain = (fuel - 1) ** 2 + 2 if fuel else 0
        self.graph = Evidence()
        self.leaves = {}
        self.exhausted = {}
        self.comparisons = {}
        self.projected = {}
        self.active = set()
        self.laws = None

    def ask(self, sort, *term):
        key = sort, term
        if key in self.exhausted:
            raise ComputationError("proposal", "incomplete", self.exhausted[key])
        if key not in self.leaves:
            try:
                choices = list(
                    proposals(
                        self.binary, self.program, sort, render(term), self.search_budget,
                        strict=True, add=self.graph.add,
                    )
                )
            except ComputationError as reason:
                # The program and work allowance are fixed for this run.
                # Other derivations remain available at this same goal.
                if reason.stage == "proposal" and reason.verdict == "incomplete":
                    self.exhausted[key] = str(reason)
                raise
            if len(choices) != 1:
                raise pending(f"{term[0]} proposed {len(choices)} answers")
            value, slot = choices[0]
            self.leaves[key] = Claim(sort, term, unquote(forms(value)[0]), slot)
        return self.leaves[key]

    def compare(self, label, ctx, x, y, ty, evidence, *premises):
        return self.graph.conclusion(
            label, "Yes", YES, ("compare", self.k, ctx, x, y, ty, evidence), *premises
        )

    def synthesis(self, ctx, x, y):
        f = number(self.fuel)
        task = ("task.synth", ctx, x, y)
        result = self.ask(RESULT, "chk.run", self.k, f, task)
        if result.value[0] != "res.ok":
            raise pending("synthesis returned " + result.value[0])
        le = self.ask("Bool", "num.le", f, f)
        known = self.graph.conclusion(
            "SettledValue", RESULT, result.value, ("settled", self.k, f, f, task), le, result
        )
        return self.compare("SynthesizedType", ctx, x, y, result.value[2], ("ev.synth", f, f), known)

    def cast(self, claim, ty):
        _, _, ctx, x, y, source, ev = claim.term
        if source == ty:
            return claim
        conversion = self.equal(ctx, source, ty)
        _, _, _, _, _, sort, p = conversion.term
        if sort[0] != "e.sort":
            raise pending("type conversion needs a universe")
        return self.compare(
            "Conversion", ctx, x, y, ty, ("ev.cast", source, sort[1], p, ev), conversion, claim
        )

    def step(self, ctx, x, numeral):
        head = declared_head(x)
        if head[0] == "e.lam" and x[0] == "e.app":
            try:
                return self.beta_spine(ctx, x)
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
        if head[0] == "e.proj":
            try:
                projected = self.under_projection(ctx, x)
                if projected:
                    return projected
            except ComputationError as reason:
                if not exploratory(reason):
                    raise
        try:
            result = self.ask(
                REDUCTION, "chk.stepJ", self.k, number(self.fuel), ctx, truth(True), truth(numeral), x
            )
            if result.value[0] == "res.ok":
                return self.graph.leaf(result)
            if result.value[0] == "res.no":
                return None
            raise pending("the typed head step exhausted its recursion fuel")
        except ComputationError as error:
            if not exploratory(error):
                raise
            if x[0] == "e.proj":
                child = self.step(ctx, x[3], False)
                if child:
                    return self.project(ctx, x[1], x[2], child)
            if x[0] != "e.app":
                raise
            law = self.rewrite(ctx, x)
            if law:
                return law
            # A large application can re-use a checked step in its function
            # or argument. Both other sides and the result type are required.
            f, a = x[1:]
            if f[0] == "e.lam":
                return self.beta(ctx, x)
            fn = self.step(ctx, f, False)
            if fn:
                return self.apply(ctx, fn, self.equal(ctx, a, a))
            arg = self.step(ctx, a, numeral)
            if arg:
                return self.apply(ctx, self.equal(ctx, f, f), arg)
            raise

    def equations(self, name):
        if self.laws is None:
            self.laws = {}
            for line in self.program.splitlines():
                if not line.startswith('(relation-table "eqns-for"'):
                    continue
                for tag, key, value in forms(line)[0][3:]:
                    assert tag == "tuple"
                    self.laws[unquote(key)] = tuple(elements("eqns", unquote(value)))
        return self.laws.get(name, ())

    def rewrite(self, ctx, x):
        """Use a declared equation, with a proof for each supplied argument.

        Matching only proposes arguments. A selected equation must be safe
        and present at its named slot. Application, beta and conversion
        recover the *original* term even for non-linear patterns.
        """
        head = declared_head(x)
        if head[0] != "e.const":
            return None
        name = head[1]
        for index, law in enumerate(self.equations(name)):
            shape = "Opt", ("Pair", ("Levels",), ("Exprs",))
            match = self.ask(shape, "eqn.match", law, x)
            if match.value[0] != "opt.some":
                continue
            levels, args = match.value[2][3:]
            lhs, rhs, ty = (self.ask("Expr", "e.instL", levels, v).value for v in law[2:5])
            citation = "ev.eqn", name, levels, count(index)
            proof = self.ask("Yes", "compare", self.k, ctx, lhs, rhs, ty, citation)
            if proof.value != YES:
                continue
            for arg in elements("es", args):
                proof = self.apply(ctx, proof, self.equal(ctx, arg, arg))
                if proof.term[3][1][0] == "e.lam":
                    beta = self.cast(self.beta(ctx, proof.term[3]), proof.term[5])
                    proof = self.graph.join(self.graph.reverse(beta), proof)
            if proof.term[3] != x:
                left = self.cast(self.equal(ctx, x, proof.term[3]), proof.term[5])
                proof = self.graph.join(left, proof)
            return proof
        return None

    def under_projection(self, ctx, x):
        """Project an entire scrutinee path once, then apply any arguments."""
        args = []
        while x[0] == "e.app":
            args.append(x[2])
            x = x[1]
        _, name, index, item = x
        info = self.ask(("Opt", ("StructRec",)), "chk.structRec", self.k[3], name)
        if info.value[0] != "opt.some":
            return None
        constructor = info.value[2][5]
        path, seen = [], set()
        for _ in range(self.chain):
            if declared_head(item)[:2] == ("e.const", constructor) or item in seen:
                break
            seen.add(item)
            edge = self.step(ctx, item, False)
            if not edge:
                break
            path.append(edge)
            item = edge.term[4]
        if path:
            ty = path[0].term[5]
            proof = self.project(ctx, name, index, self.graph.chain([self.cast(e, ty) for e in path]))
            self.projected.setdefault((ctx, proof.term[4]), proof)
        else:
            proof = self.projection_beta(ctx, x)
        if proof:
            for a in reversed(args):
                proof = self.apply(ctx, proof, self.equal(ctx, a, a))
        return proof

    def project(self, ctx, name, index, subject):
        _, _, _, x, y, ty, ev = subject.term
        f = number(self.fuel)
        field = self.ask(RESULT, "chk.projAt", self.k, f, ctx, name, index, x, ty)
        if field.value[0] != "res.ok":
            raise pending("projection returned " + field.value[0])
        return self.compare(
            "Projection", ctx, ("e.proj", name, index, x), ("e.proj", name, index, y),
            field.value[2], ("ev.proj", ty, f, ev), subject, field
        )

    def projection_beta(self, ctx, x):
        """Check the field address and independently type both endpoints."""
        _, name, index, subject = x
        info = self.ask(("Opt", ("StructRec",)), "chk.structRec", self.k[3], name)
        if info.value[0] != "opt.some":
            return None
        record = info.value[2]
        nparams, constructor, nfields = record[2], record[5], record[8]
        spine = self.ask(("Pair", ("Expr",), ("Exprs",)), "e.spine", subject, ("es.nil",))
        head, args = spine.value[3:]
        if head[:2] != ("e.const", constructor):
            return None
        valid = self.ask("Bool", "nat.lt", index, nfields)
        arity = self.ask("Nat", "nat.add", nparams, nfields)
        length = self.ask("Nat", "es.len", args)
        if valid.value != truth(True) or arity.value != length.value:
            raise pending("the requested constructor field is out of range")
        slot = self.ask("Nat", "nat.add", nparams, index)
        found = self.ask(("Opt", ("Expr",)), "es.get", args, slot.value)
        if found.value[0] != "opt.some":
            raise pending("missing field in a fully applied constructor")
        y = found.value[2]
        # A previous congruence already types its endpoint. Cite that
        # exact path in reverse and forward to recover the diagonal.
        arrival = self.projected.get((ctx, x))
        if arrival is None:
            left = self.project(ctx, name, index, self.equal(ctx, subject, subject))
        else:
            left = self.graph.join(self.graph.reverse(arrival), arrival)
        ty = left.term[5]
        right = self.cast(self.equal(ctx, y, y), ty)
        return self.compare(
            "ProjectionBeta", ctx, x, y, ty, ("ev.field", left.term[6], right.term[6]),
            info, spine, valid, arity, length, slot, found, left, right
        )

    def projection(self, ctx, x, y):
        return self.project(ctx, x[1], x[2], self.equal(ctx, x[3], y[3]))

    def beta_spine(self, ctx, x):
        """Check the innermost application once, then reuse the trailing arguments."""
        args = []
        while x[1][0] == "e.app":
            args.append(x[2])
            x = x[1]
        proof = self.beta(ctx, x)
        for arg in reversed(args):
            proof = self.apply(ctx, proof, self.equal(ctx, arg, arg))
        return proof

    def beta(self, ctx, subject):
        _, (_, domain, body), arg = subject
        local = "lds.cons", ("ld.c", domain), ctx
        first = self.equal(local, body, body)
        second = self.cast(self.equal(ctx, arg, arg), domain)
        ty = first.term[5]
        result = self.ask("Expr", "e.inst", body, arg, count(0))
        target = self.ask("Expr", "e.inst", ty, arg, count(0))
        evidence = "ev.beta", ty, first.term[6], second.term[6]
        return self.compare(
            "Beta", ctx, subject, result.value, target.value, evidence, first, second, result, target
        )

    def diagonal(self, ctx, x, y):
        # A typed reduction is already enough to type its source.
        assert x == y
        edge = self.step(ctx, x, False)
        if not edge:
            raise pending("no typed reduction available for the source")
        return self.graph.join(edge, self.graph.reverse(edge))

    def application(self, ctx, x, y):
        fn = self.equal(ctx, x[1], y[1])
        return self.apply(ctx, fn, self.equal(ctx, x[2], y[2]))

    def apply(self, ctx, fn, arg):
        assert fn.term[1:3] == arg.term[1:3] == (self.k, ctx)
        x = "e.app", fn.term[3], arg.term[3]
        y = "e.app", fn.term[4], arg.term[4]
        ty = fn.term[5]
        for _ in range(self.chain):
            if ty[0] == "e.pi":
                break
            move = self.step(ctx, ty, False)
            if not move:
                break
            ty = move.term[4]
            fn = self.cast(fn, ty)
        if ty[0] != "e.pi":
            raise pending("application needs a product")
        _, domain, body = ty
        arg = self.cast(arg, domain)
        inst = self.ask("Expr", "e.inst", body, x[2], count(0))
        ev = ("ev.app", domain, body, fn.term[6], arg.term[6])
        return self.compare("Application", ctx, x, y, inst.value, ev, fn, arg, inst)

    def binder(self, ctx, x, y):
        domain = self.equal(ctx, x[1], y[1])
        ty = domain.term[5]
        if ty[0] != "e.sort":
            raise pending("binder domain needs a universe")
        extended = "lds.cons", ("ld.c", x[1]), ctx
        body = self.equal(extended, x[2], y[2])
        if x[0] == "e.lam":
            ev = ("ev.lam", ty[1], domain.term[6], body.term[6])
            return self.compare("Abstraction", ctx, x, y, ("e.pi", x[1], body.term[5]), ev, domain, body)
        if body.term[5][0] != "e.sort":
            raise pending("product body needs a universe")
        v = body.term[5][1]
        sort = "e.sort", ("lv.imax", ty[1], v)
        ev = ("ev.pi", ty[1], v, domain.term[6], body.term[6])
        return self.compare("Product", ctx, x, y, sort, ev, domain, body)

    def irrelevance(self, ctx, x, y):
        """Both inhabitants and their shared proposition must be checked."""
        left = self.equal(ctx, x, x)
        ty = left.term[5]
        prop = self.cast(self.equal(ctx, ty, ty), ("e.sort", ZERO))
        right = self.cast(self.equal(ctx, y, y), ty)
        return self.compare(
            "ByIrrelevance", ctx, x, y, ty, ("ev.irrel", prop.term[6], left.term[6], right.term[6]),
            prop, left, right
        )

    def common_reduct(self, ctx, x, y):
        # Preserve early applications on each path. The other side may
        # recover a matching head only after many reductions. A shared
        # head suggests congruence and every argument still needs a proof.
        paths = [[], []]
        seen = [{x: 0}, {y: 0}]
        current = [x, y]
        applications = [{operation(x): x}, {operation(y): y}]
        stopped = [False, False]
        incomplete = []

        def finish(a, b, bridge=None):
            left = paths[0][: seen[0][a]]
            right = paths[1][: seen[1][b]]
            proof = left + ([bridge] if bridge else []) + [self.graph.reverse(e) for e in reversed(right)]
            ty = (bridge or proof[0]).term[5]
            return self.graph.chain([self.cast(e, ty) for e in proof])

        for _ in range(self.chain):
            for i in range(2):
                if stopped[i]:
                    continue
                try:
                    edge = self.step(ctx, current[i], bool(i))
                except ComputationError as reason:
                    if not exploratory(reason):
                        raise
                    # The other side can still reach this endpoint.
                    stopped[i] = True
                    incomplete.append(reason)
                    continue
                if not edge or edge.term[4] in seen[i]:
                    stopped[i] = True
                    continue
                paths[i].append(edge)
                current[i] = edge.term[4]
                seen[i][current[i]] = len(paths[i])
                if current[i] in seen[1 - i]:
                    return finish(current[i], current[i])
                head = operation(current[i])
                if head and head not in applications[i]:
                    applications[i][head] = current[i]
                    if head in applications[1 - i]:
                        a, b = (s[head] for s in applications)
                        try:
                            return finish(a, b, self.application(ctx, a, b))
                        except ComputationError as reason:
                            if not exploratory(reason):
                                raise
            if all(stopped):
                break
        if (x, y) != tuple(current) and declared_head(current[0]) == declared_head(current[1]):
            return finish(*current, self.equal(ctx, *current))
        if incomplete:
            raise incomplete[0]
        raise pending(
            f"no common reduct after {len(paths[0])} left and {len(paths[1])} right steps for {x[0]}, {y[0]}"
        )

    def equal(self, ctx, x, y):
        key = ctx, x, y
        if key in self.comparisons:
            return self.comparisons[key]
        if key in self.active:
            raise pending("cycle while proposing a typed comparison")
        self.active.add(key)
        try:
            plans = []
            if x[0] == y[0] == "e.app" and (
                declared_head(x) == declared_head(y) or (operation(x) and operation(x) == operation(y))
            ):
                plans.append(self.application)
            elif x[0] == "e.proj" and x[:3] == y[:3]:
                plans.append(self.projection)
            elif x[0] == y[0] and x[0] in ("e.pi", "e.lam"):
                plans.append(self.binder)
            if x == y:
                # A cut at a term former lets all occurrences reuse the
                # same proof of each child, independently of call depth.
                plans.extend((self.synthesis, self.diagonal))
            else:
                plans.extend((self.common_reduct, self.synthesis))
                if x[0] != "e.sort" and y[0] != "e.sort":
                    plans.append(self.irrelevance)
            reasons = []
            child = None
            for plan in plans:
                try:
                    proof = plan(ctx, x, y)
                except ComputationError as reason:
                    if not exploratory(reason):
                        raise
                    reasons.append(f"{plan.__name__} {reason}")
                    if child is None:
                        child = getattr(reason, "comparison", None)
                    continue
                assert proof.term[1:5] == (self.k, ctx, x, y)
                self.comparisons[key] = proof
                return proof
            error = pending(" | ".join(dict.fromkeys(reasons))[:300])
            # Keep one concrete unresolved subgoal from this failed path.
            # Alternative plans that later succeed leave no failure record.
            error.comparison = child or {
                "context": render(ctx),
                "left": render(x),
                "right": render(y),
                "attempts": reasons,
            }
            raise error
        finally:
            self.active.remove(key)

    def declaration(self, declaration):
        kind, name, universes, ty, value, *safety = declaration
        if (kind, safety) not in [("d.thm", []), ("d.defn", [("safety.safe",)])]:
            raise pending(f"no typed publication rule for {kind} with safety {safety}")
        assert universes == self.k[6]
        header = [
            self.ask("Bool", "decl.fresh", self.k[3], name),
            self.ask("Bool", "name.quot", name),
            self.ask("Bool", "e.levelWF", universes, ty),
            self.ask("Bool", "e.levelWF", universes, value),
        ]
        if [entry.value for entry in header] != list(map(truth, [True, False, True, True])):
            raise pending("freshness, reserved name or universe check failed")
        left = self.equal(EMPTY, ty, ty)
        if kind == "d.thm":
            left = self.cast(left, ("e.sort", ZERO))
        if left.term[5][0] != "e.sort":
            raise pending("the declaration type needs a universe")
        right = self.cast(self.equal(EMPTY, value, value), ty)
        request = ("judge.safe", *self.k[1:6], left.term[5][1], left.term[6], right.term[6], declaration)
        label = "Theorem" if kind == "d.thm" else "Definition"
        return self.graph.conclusion(label, "Yes", YES, request, *header, left, right)


def typed_receipt(binary, program, declaration, operations, fuel, search_budget, path):
    run = TypedDerivation(binary, program, operations, declaration[2], fuel, search_budget)
    try:
        root = run.declaration(declaration)
    except ComputationError as error:
        if hasattr(error, "comparison"):
            detail = {"setting": render(run.k), "fuel": fuel, "allowance": search_budget, **error.comparison}
            path.with_suffix(".subgoal.json").write_text(json.dumps(detail, indent=2) + "\n")
        raise
    print(
        path.name, len(run.leaves), "answered calls,", len(run.exhausted), "unfinished calls,",
        len(run.graph.terms), "proposal terms before selecting the root", flush=True,
    )
    return run.graph.submit(binary, program, path, root, 4_000_000_000, release=True, shared_goal=True)


def replay_typed(binary, program, declaration, operations, proposal):
    """Check a supplied proof at the exact current setting and declaration."""
    text = proposal.read_text()
    inputs, subject = typed_operands(proof_statement(text))
    if inputs != ("judge.safe", *MODE, *HOST[:2], operations) or subject != declaration:
        raise ValueError(f"{proposal.name} has different declaration operands")
    [verdict] = execute(binary, program, text, 4_000_000_000)
    if not verdict.startswith("(proof checked "):
        raise ComputationError("replay", forms(verdict)[0][1], verdict[:160], text)
    print(proposal.name, "replayed", verdict, flush=True)
    return text


def verify_projection(binary, program, name, constructor, location):
    """The two projections of a stock pair have different types."""
    levels = sequence("lvs", [ZERO, ("lv.succ", ZERO)])
    prop, universe = ("e.sort", ZERO), ("e.sort", ("lv.succ", ZERO))
    pair = "e.app", ("e.app", ("e.const", name, levels), prop), universe
    gamma = "lds.cons", ("ld.c", pair), EMPTY
    x = "e.bvar", count(0)
    run = TypedDerivation(binary, program, HOST[2], count(0), 32, 1_900_000)
    subject = run.equal(gamma, x, x)
    left = run.project(gamma, name, count(0), subject)
    right = run.project(gamma, name, count(1), subject)
    assert (left.term[5], right.term[5]) == (prop, universe)
    run.graph.submit(binary, program, location / "projection.receipt", left, 30_000_000)
    run.graph.submit(
        binary, program, location / "projection.refused", left, 30_000_000, change=right.term
    )

    # A constructor field sits beyond the parameters. Both projected
    # values are in scope, so a substitution of one for the other tests
    # the address and conversion evidence, independently of formation.
    gamma = "lds.cons", ("ld.c", prop), EMPTY
    maker = "e.const", constructor, levels
    for argument in [prop, universe, x, prop]:
        maker = "e.app", maker, argument
    for i, answer in enumerate([x, prop]):
        got = run.projection_beta(gamma, ("e.proj", name, count(i), maker))
        assert got.term[4] == answer
        run.graph.submit(binary, program, location / f"field{i}.receipt", got, 30_000_000)
        run.graph.submit(
            binary, program, location / f"field{i}.refused", got, 30_000_000,
            change=(*got.term[:4], x if i else prop, *got.term[5:]),
        )

    # A beta step hidden under the projector needs congruence before
    # the field can be read. The free value remains under the same binder.
    alias = "e.app", ("e.lam", pair, x), maker
    subject = "e.proj", name, count(0), alias
    result = run.equal(gamma, subject, x)
    run.graph.submit(binary, program, location / "projection-beta.receipt", result, 30_000_000)
    other = "e.proj", name, count(1), alias
    run.graph.submit(
        binary, program, location / "projection-beta.refused", result, 30_000_000,
        change=(*result.term[:3], other, *result.term[4:]),
    )


def verify_recursor(binary, program, nat, zero, successor, recursor, location):
    """Match the successor law in the stock Nat block and replay its instantiation."""
    levels = sequence("lvs", [])
    ty = "e.const", nat, levels
    z = "e.const", zero, levels
    arg = "e.app", ("e.const", successor, levels), z
    term = "e.const", recursor, sequence("lvs", [("lv.succ", ZERO)])
    for item in [("e.lam", ty, ty), z, ("e.lam", ty, ("e.lam", ty, ("e.bvar", count(1)))), arg]:
        term = "e.app", term, item
    run = TypedDerivation(binary, program, HOST[2], count(0), 32, 1_900_000)
    edge = run.rewrite(EMPTY, term)
    assert edge.term[3] == term and edge.term[4] != term
    run.graph.submit(binary, program, location / "rule.receipt", edge, 30_000_000)
    run.graph.submit(
        binary, program, location / "rule.refused", edge, 30_000_000,
        change=(*edge.term[:4], arg, *edge.term[5:]),
    )

    # Universe arguments can agree without sharing syntax.
    level = "lv.succ", ZERO
    motive = "e.lam", ty, ty

    def motive_at(u):
        return "e.app", ("e.const", recursor, sequence("lvs", [u])), motive

    x = motive_at(level)
    y = motive_at(("lv.max", ZERO, level))
    same = run.equal(EMPTY, x, y)
    assert same.term[6][0] == "ev.app"
    run.graph.submit(binary, program, location / "level-application.receipt", same, 30_000_000)
    bad = motive_at(("lv.succ", level))
    run.graph.submit(
        binary, program, location / "level-application.refused", same, 30_000_000,
        change=(*same.term[:4], bad, *same.term[5:]),
    )


def verify_declarations(binary, source, env, results, stock, work):
    """Derive a polymorphic definition and its theorem in source order."""
    location = work / "typed"
    location.mkdir(exist_ok=True)
    rules = compile_source(binary, source, location)

    def in_environment(path):
        original = path.read_text().splitlines()
        imported = iter(rules.splitlines())
        assert all(row in imported for row in original if row and not row.startswith("(relation-table"))
        return rules + "\n" + "\n".join(row for row in original if row.startswith("(relation-table"))

    pair = in_environment(work / "L07.Pair.after.tcalc")
    verify_projection(binary, pair, env.by_name[("L07", "Pair")], env.by_name[("L07", "Pair", "mk")], location)
    nat = in_environment(work / "Nat.after.tcalc")
    names = [env.by_name[("Nat", *suffix)] for suffix in [(), ("zero",), ("succ",), ("rec",)]]
    verify_recursor(binary, nat, *names, location)
    code = RETURN
    expected = ["L07.myId", "L07.myId_eq"]
    returned = []
    for item, _ in results:
        label = item["label"]
        if label not in expected:
            continue
        state = in_environment(work / f"{label}.environment.tcalc")
        (location / f"{label}.environment.tcalc").write_text(state)
        info = env.encode(item["record"])
        decl = submitted(info)
        run = TypedDerivation(binary, state, HOST[2], decl[2], 32, 1_900_000)
        root = run.declaration(decl)
        receipt = run.graph.submit(
            binary, state, location / f"{label}.receipt", root, 30_000_000, shared_goal=True
        )
        altered = (*decl[:3], WRONG, *decl[4:])
        run.graph.submit(
            binary,
            state,
            location / f"{label}.wrong-type",
            root,
            30_000_000,
            change=(*root.term[:-1], altered),
            shared_goal=True,
        )
        # A declaration consumes a fresh name. Repeating the same proof at
        # the already extended environment cannot reuse the freshness citation.
        pair = f"(tuple {render(decl[1])} "
        empty = pair + render(("opt.none", ("ConstInfo",))) + ")"
        filled = pair + render(("opt.some", ("ConstInfo",), info)) + ")"
        assert state.count(empty) == 1
        [answer] = execute(binary, state.replace(empty, filled), receipt, 30_000_000)
        assert answer.startswith("(proof invalid-witness "), (label, answer)
        try:
            replay_typed(binary, state, decl, HOST[2], location / f"{label}.wrong-type")
        except ValueError as error:
            assert "different declaration operands" in str(error)
        else:
            raise AssertionError("an altered typed proposal had the original operands")
        code += readback(env, item, receipt)
        returned.append(label)
    assert returned == expected
    observed = stock("returned-typed", code)
    assert all(f"RETURNED {n}" in observed for n in expected)
    print("Stock Lean rechecked both typed admissions and refused both changed types.")
