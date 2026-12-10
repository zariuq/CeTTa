#!/usr/bin/env python3
"""Small Prime programs for a differential test of two CeTTa binaries.

Every program has a recursive spine, one to three equations that call each
other with a depth counter from 1 to 200.  Each level wraps the deeper call
in nested control forms (case, switch, let, let*, chain, unify, function and
return, collapse, if, and equations that hide those forms), and performs side
actions that reach a binding through every route a caller can observe:

- the answer;
- a caller variable passed down and bound by the callee, directly, through
  an equation head, through another binding, or through a token;
- a Need cell the callee creates or forces, whose origin or value holds
  variables the callee binds afterwards;
- a state cell written or read by the callee;
- tokens, the space, saved environments, sealed terms and contexts.

Fresh variables (made by one activation) and caller variables are mixed in
every position.  The queries then observe the answer, the caller variables,
the cells, the state cell, the tokens and the space.

A program draws a profile.  "closed" uses no state cell and only Need cells
whose payloads hold no variable, so a call's bindings can be dropped at its
boundary and only the answer, the caller variables, tokens, the space and
saved environments can observe them; "cells" adds Need cells with variables
in their origins and values; "state" adds a state cell; "mixed" has every
action.  A closed program also takes an occasional action from the full
palette, so one call in a deep recursion meets an open payload or a state
cell while the others do not.

Each level uses the deeper answer at most once, and no state cell, cell or
argument holds it, so an answer grows at most quadratically with depth.  The
only recursion is the spine's, so every program terminates.

usage: prime_differential_programs.py --seed S --count N [--start I] [--out DIR]
"""

import argparse
import os
import random

DEPTHS = (1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 25, 32, 40, 50, 64,
          80, 100, 128, 160, 200)
CONSTRUCTORS = ("Pair", "Box", "S", "T")
CONSTANTS = ("0", "1", "2", "5", "7", "a", "b", "ok")
PROFILES = ("closed", "closed", "closed", "cells", "state", "mixed")

# Helper equations, emitted only when a program refers to them.  Several hide
# an effect or a binding behind an equation, where no syntactic check of the
# caller's body can see it.
HELPERS = {
    "mk-pair": "(= (mk-pair) (Pair $y $y))",
    "mk-box": "(= (mk-box) (Box $y))",
    "one": "(= (one 1) ok)",
    "pair-one": "(= (pair-one (Pair 1 $z)) $z)",
    "force-it": "(= (force-it $c) (force $c))",
    "force-twice": "(= (force-twice $c) (let $u (force $c) (force $c)))",
    "stash": "(= (stash $x) (change-state! &st0 (Box $x)))",
    "peek": "(= (peek) (get-state &st0))",
    "tok": "(= (tok) &tk0)",
    "tok-bind": "(= (tok-bind $x) (let (TBox $k) &tk0 (unify $k $x ok no)))",
    "bind-older": "(= (bind-older $o $x) (unify $o $x ok no))",
    "hold": "(= (hold $x) (add-atom &self (Held $x)))",
    "held": "(= (held) (match &self (Held $h) $h))",
    "held-bind": "(= (held-bind $x) (collapse (match &self (Held $h) (unify $h $x ok no))))",
    "cell-of": "(= (cell-of $x) (delay (Pair $x $q)))",
    "unbox": "(= (unbox (Box $x)) $x)",
    "save": "(= (save $o $x) (collapse-bind (unify $o $x token Empty)))",
    "ctx-of": "(= (ctx-of $x) (ctx:bind ctx:empty k (Box $x)))",
}


class Program:
    """The parts of one program, rendered in order."""

    def __init__(self):
        self.preamble = []
        self.helpers = []
        self.helper_names = set()
        self.wrappers = []
        self.spines = []
        self.queries = []

    def need(self, name):
        if name not in self.helper_names:
            self.helper_names.add(name)
            self.helpers.append(HELPERS[name])

    def render(self):
        lines = []
        lines.extend(self.preamble)
        lines.extend(self.helpers)
        lines.extend(self.wrappers)
        lines.extend(self.spines)
        lines.extend(self.queries)
        return "\n".join(lines) + "\n"


class Body:
    """Mints variable names for one equation body."""

    def __init__(self):
        self.count = 0

    def var(self, stem):
        self.count += 1
        return "$%s%d" % (stem, self.count)


class Generator:
    def __init__(self, rng):
        self.rng = rng
        self.profile = rng.choice(PROFILES)
        self.state = self.profile in ("state", "mixed")
        self.open_cells = self.profile in ("cells", "mixed")
        self.max_depth = max(DEPTHS)

    def pick(self, items):
        return self.rng.choice(items)

    def chance(self, p):
        return self.rng.random() < p

    def allowed(self, tags, boundary=0.0):
        """Whether an action with these tags fits the profile; a closed
        program admits one now and then (boundary)."""
        if "shallow" in tags and self.max_depth > 8:
            return False
        ok = (("state" not in tags or self.state) and
              ("open" not in tags or self.open_cells))
        return ok or self.chance(boundary)

    def choose(self, palette, boundary=0.0):
        """palette: (tags, thunk) pairs; draws until one fits."""
        while True:
            tags, thunk = self.pick(palette)
            if self.allowed(tags, boundary):
                return thunk()

    # ---- terms ----------------------------------------------------------

    def const(self):
        return self.pick(CONSTANTS)

    def atomic(self, body, ctx):
        r = self.rng.random()
        if r < 0.4:
            return self.const()
        if r < 0.7:
            return body.var("f")
        return ctx["older"]

    def small_term(self, body, ctx):
        """A term with no deeper answer in it: constants, the caller
        variable, fresh variables, a constructor of those."""
        r = self.rng.random()
        if r < 0.25:
            return self.const()
        if r < 0.45:
            return ctx["older"]
        if r < 0.7:
            return body.var("f")
        con = self.pick(CONSTRUCTORS)
        return "(%s %s %s)" % (con, self.atomic(body, ctx),
                               self.atomic(body, ctx))

    # ---- side actions ---------------------------------------------------

    def side(self, prog, body, ctx):
        """An action whose answer is usually ignored, chosen to bind or
        write through one route."""
        older, cell = ctx["older"], ctx["cell"]
        f = lambda: body.var("f")  # noqa: E731
        k = self.const

        def need(name, text):
            prog.need(name)
            return text

        def case_cell():
            a, b, e = body.var("a"), body.var("b"), body.var("e")
            return "(case (force %s) (((Pair %s %s) (unify %s %s ok no)) (%s no)))" % (
                cell, a, b, a, k(), e)

        def state_box():
            v = body.var("s")
            return "(let %s (get-state &st0) (unify %s (Box %s) ok no))" % (v, v, k())

        def token_read():
            v = body.var("t")
            return "(let (TBox %s) &tk0 (unify %s %s ok no))" % (v, v, k())

        def local_cell():
            v = body.var("d")
            return "(let %s (delay (Pair %s %s)) (unify %s (Pair %s 3) ok no))" % (
                v, older, f(), older, k())

        def saved():
            s, g, u = body.var("s"), f(), body.var("u")
            prog.need("save")
            return "(chain (save %s (Box %s)) %s (let %s (unify %s %s ok no) %s))" % (
                older, g, s, u, g, k(), s)

        def sealed():
            p, g = body.var("p"), f()
            return "(let %s (sealed (%s) (Pair %s %s)) (unify %s %s %s no))" % (
                p, older, older, g, g, k(), p)

        def context():
            z = body.var("z")
            prog.need("ctx-of")
            return "(let (Box %s) (ctx:get (ctx-of %s) k) (unify %s %s ok no))" % (
                z, self.pick((older, f())), z, k())

        palette = (
            ((), lambda: "(unify %s %s ok no)" % (older, k())),
            ((), lambda: "(unify %s (Pair %s %s) ok no)" % (older, f(), k())),
            ((), lambda: "(unify %s %s ok no)" % (f(), k())),
            ((), lambda: "(unify %s %s ok no)" % (older, self.small_term(body, ctx))),
            ((), lambda: need("one", "(one %s)" % self.pick((older, f())))),
            ((), lambda: need("tok-bind", "(tok-bind %s)" % k())),
            ((), token_read),
            ((), lambda: need("bind-older", "(bind-older %s %s)" % (
                older, self.pick((k(), "(Box %s)" % f()))))),
            ((), lambda: need("hold", "(hold %s)" % self.pick((older, f())))),
            ((), lambda: need("held-bind", "(held-bind %s)" % k())),
            ((), lambda: "(bind! &tk1 (Box %s))" % self.pick((older, f()))),
            ((), lambda: need("pair-one", "(pair-one (Pair %s %s))" % (
                self.pick((older, f(), "1")), f()))),
            ((), lambda: need("unbox", "(unbox (Box %s))" % self.small_term(body, ctx))),
            (("open",), saved),
            ((), sealed),
            ((), lambda: "(force %s)" % cell),
            ((), case_cell),
            ((), lambda: need("force-it", "(force-it %s)" % cell)),
            ((), lambda: need("force-twice", "(force-twice %s)" % cell)),
            (("open",), lambda: "(unify (force %s) (Pair %s %s) ok no)" % (cell, k(), f())),
            (("open",), local_cell),
            (("open",), context),
            (("state",), lambda: "(change-state! &st0 %s)" % self.small_term(body, ctx)),
            (("state",), lambda: "(change-state! &st0 (Box %s))" % f()),
            (("state",), lambda: "(get-state &st0)"),
            (("state",), lambda: need("stash", "(stash %s)" % self.pick((older, f())))),
            (("state",), lambda: need("peek", "(peek)")),
            (("state",), state_box),
        )
        return self.choose(palette, boundary=0.04)

    # ---- the answer built at one level ------------------------------------

    def answer(self, prog, body, ctx, hole_var):
        """An answer that holds the deeper answer (hole_var) once, beside
        observations of the caller variable, a fresh variable, the cell,
        the state cell or the token."""
        parts = [hole_var]

        def tok():
            prog.need("tok")
            return "(tok)"

        palette = (
            ((), lambda: ctx["older"]),
            ((), lambda: ctx["older"]),
            ((), lambda: body.var("f")),
            ((), lambda: "(force %s)" % ctx["cell"]),
            ((), lambda: "&tk0"),
            ((), lambda: "&tk1"),
            ((), self.const),
            ((), tok),
            ((), lambda: "$n"),
            (("state",), lambda: "(get-state &st0)"),
        )
        for _ in range(self.rng.randrange(3)):
            parts.append(self.choose(palette))
        self.rng.shuffle(parts)
        return "(%s %s)" % (self.pick(CONSTRUCTORS), " ".join(parts))

    def pattern(self, body):
        """A pattern for the deeper answer and the variable that holds it."""
        v = body.var("p")
        if self.rng.randrange(6) < 3:
            return v, v
        # Every generated answer is a constructor application; a pattern
        # for it may fail, and the forms below add a fallback branch.
        w = body.var("q")
        return "(%s %s %s)" % (self.pick(CONSTRUCTORS), v, w), v

    # ---- contexts around the deeper call ------------------------------------

    def context(self, prog, body, ctx, hole, depth):
        """Wrap hole (an expression with one deeper call) in control forms;
        the result evaluates hole once per answer of its context."""
        if depth <= 0:
            return hole
        ans = lambda v: self.answer(prog, body, ctx, v)  # noqa: E731

        def case_form(head):
            pat, v = self.pattern(body)
            other = body.var("o")
            return "(%s %s ((%s %s) (%s %s)))" % (
                head, hole, pat, ans(v), other, ans(other))

        def let_form():
            v = body.var("p")
            return "(let %s %s %s)" % (v, hole, ans(v))

        def let_star():
            v, u = body.var("p"), body.var("u")
            return "(let* ((%s %s) (%s %s)) %s)" % (
                v, hole, u, self.side(prog, body, ctx), ans(v))

        def chain_form():
            v = body.var("p")
            return "(chain %s %s %s)" % (hole, v, ans(v))

        def unify_value():
            # unify does not evaluate its arguments: the deeper answer is
            # evaluated first, then unified with a pattern.
            v = body.var("v")
            pat, w = self.pattern(body)
            if self.chance(0.5):
                return "(let %s %s (unify %s %s %s %s))" % (
                    v, hole, v, pat, ans(w), ans(v))
            return "(let %s %s (unify %s %s %s %s))" % (
                v, hole, pat, v, ans(w), self.const())

        def unify_held():
            # The deeper call as an unevaluated argument of unify: bound to
            # a pattern variable, it is evaluated where the answer is.
            v = body.var("p")
            return "(unify %s %s %s no)" % (hole, v, ans(v))

        def side_before():
            u = body.var("u")
            return "(let %s %s %s)" % (u, self.side(prog, body, ctx), hole)

        def side_after():
            v, u = body.var("p"), body.var("u")
            return "(let %s %s (let %s %s %s))" % (
                v, hole, u, self.side(prog, body, ctx), ans(v))

        def function_form():
            v = body.var("p")
            return "(function (chain (eval %s) %s (return %s)))" % (hole, v, ans(v))

        def collapse_form():
            v = body.var("l")
            return "(let %s (collapse %s) (L %s))" % (v, hole, v)

        def if_form():
            # The same deeper call under two contexts; one branch runs.
            alt = self.context(prog, body, ctx, hole, depth - 1)
            return "(if (== $n %d) %s %s)" % (self.rng.randrange(4), alt, hole)

        def delay_force():
            v, c = body.var("p"), body.var("c")
            return "(let %s (delay %s) (let %s (force %s) %s))" % (
                c, hole, v, c, ans(v))

        def bind_after():
            # A variable of this level bound after the deeper call.
            v, g = body.var("p"), body.var("f")
            return "(let %s %s (unify %s %s %s %s))" % (
                v, hole, g, self.const(), ans(v), ans(v))

        def older_after():
            v = body.var("p")
            return "(let %s %s (unify %s %s %s %s))" % (
                v, hole, ctx["older"], self.small_term(body, ctx), ans(v), ans(v))

        def pair_after():
            v, w = body.var("p"), body.var("w")
            return "(chain %s %s (let %s (Pair %s %s) %s))" % (
                hole, v, w, body.var("f"), ctx["older"], ans(v))

        palette = (
            ((), lambda: case_form("case")),
            ((), lambda: case_form("case")),
            ((), lambda: case_form("switch")),
            ((), lambda: case_form("switch")),
            ((), let_form),
            ((), let_star),
            ((), chain_form),
            ((), unify_value),
            # Held, the deeper call is evaluated again by every enclosing
            # level that observes its answer: exponential in the depth.
            (("shallow",), unify_held),
            ((), side_before),
            ((), side_after),
            ((), function_form),
            ((), collapse_form),
            ((), if_form),
            ((), bind_after),
            ((), older_after),
            ((), pair_after),
            ((), lambda: self.value_wrapper(prog, ctx, hole, depth)),
            # The cell's origin and the wrapper's argument hold the deeper
            # call with its variables: an open payload.
            (("open",), delay_force),
            (("open",), lambda: self.argument_wrapper(prog, ctx, hole, depth)),
        )
        inner = self.choose(palette, boundary=0.04)
        return self.context(prog, body, ctx, inner, depth - 1)

    def new_wrapper(self, prog):
        """Reserve a wrapper equation's name: its body may make others."""
        slot = len(prog.wrappers)
        prog.wrappers.append(None)
        return slot, "wrap%d" % slot

    def argument_wrapper(self, prog, ctx, hole, depth):
        """A control form hidden in an equation, the deeper call its
        argument, with the cell and the caller variable."""
        slot, name = self.new_wrapper(prog)
        body = Body()
        wctx = {"older": "$wo", "cell": "$wc"}
        inner = self.context(prog, body, wctx, "$wa", max(1, depth - 1))
        prog.wrappers[slot] = "(= (%s $wa $wc $wo) %s)" % (name, inner)
        return "(%s %s %s %s)" % (name, hole, ctx["cell"], ctx["older"])

    def value_wrapper(self, prog, ctx, hole, depth):
        """A control form hidden in an equation that receives the deeper
        answer once it is evaluated."""
        slot, name = self.new_wrapper(prog)
        body = Body()
        wctx = {"older": "$wo", "cell": "$wc"}
        inner = self.context(prog, body, wctx, "$wa", max(1, depth - 1))
        prog.wrappers[slot] = "(= (%s $wa $wc $wo) %s)" % (name, inner)
        v = "$wv%d" % slot
        return "(let %s %s (%s %s %s %s))" % (
            v, hole, name, v, ctx["cell"], ctx["older"])

    def call_wrapper(self, prog, target, depth):
        """An equation that makes the deeper call itself inside control
        forms; the spine calls it with the next depth, cell and caller
        variable."""
        slot, name = self.new_wrapper(prog)
        body = Body()
        wctx = {"older": "$o", "cell": "$c"}
        hole = "(%s $n $c $o)" % target
        inner = self.context(prog, body, wctx, hole, depth)
        prog.wrappers[slot] = "(= (%s $n $c $o) %s)" % (name, inner)
        return name

    # ---- the spine ----------------------------------------------------------

    def next_cell(self, prog, body, ctx):
        older = ctx["older"]

        def need(name, text):
            prog.need(name)
            return text

        palette = (
            ((), lambda: ctx["cell"]),
            ((), lambda: ctx["cell"]),
            ((), lambda: ctx["cell"]),
            ((), lambda: "(delay %s)" % self.const()),
            ((), lambda: "(delay (Pair %s %s))" % (self.const(), self.const())),
            ((), lambda: need("one", "(delay (one 1))")),
            ((), lambda: "(resample %s)" % self.const()),
            (("open",), lambda: need("mk-pair", "(delay (mk-pair))")),
            (("open",), lambda: "(delay (Pair %s %s))" % (body.var("f"), older)),
            (("open",), lambda: need("one", "(delay (one %s))" % self.pick(
                (older, body.var("f"))))),
            (("open",), lambda: "(delay (force %s))" % ctx["cell"]),
            (("open",), lambda: need("cell-of", "(cell-of %s)" % self.pick(
                (older, body.var("f"))))),
            (("open",), lambda: "(resample (Pair %s %s))" % (older, body.var("f"))),
        )
        return self.choose(palette)

    def next_older(self, body, ctx):
        r = self.rng.randrange(7)
        if r < 3:
            return ctx["older"]
        if r < 5:
            return body.var("f")
        # A caller variable that grows by a constructor at every level makes
        # each answer that shows it quadratic in the depth.
        if r == 5 or self.max_depth > 40:
            return "(Box %s)" % body.var("f")
        return "(Pair %s %s)" % (ctx["older"], body.var("f"))

    def base(self, prog, body, ctx):
        older, cell = ctx["older"], ctx["cell"]

        def need(name, text):
            prog.need(name)
            return text

        palette = (
            ((), lambda: "0"),
            ((), lambda: "(Box %s)" % older),
            ((), lambda: "(force %s)" % cell),
            ((), lambda: need("mk-pair", "(mk-pair)")),
            ((), lambda: "(superpose (a (Box %s)))" % body.var("f")),
            ((), lambda: "(unify %s 1 (B %s) (N %s))" % (older, older, older)),
            ((), lambda: "&tk0"),
            ((), lambda: need("tok-bind", "(let $u (tok-bind 5) (Base $u %s))" % older)),
            ((), lambda: "(let $u %s (Base $u %s))" % (self.side(prog, body, ctx), older)),
            ((), lambda: "(Pair %s %s)" % (body.var("f"), body.var("f"))),
            ((), lambda: "(case (force %s) (((Pair $x $y) (unify $x 1 (Base $x $y) no)) ($z (Base $z))))" % cell),
            (("state",), lambda: "(get-state &st0)"),
        )
        return self.choose(palette)

    def spine(self, prog, index, count):
        body = Body()
        ctx = {"older": "$o", "cell": "$c"}
        target = "sp%d" % ((index + 1) % count)
        if self.chance(0.25):
            # The deeper call made by a helper equation, inside its own
            # control forms.
            target = self.call_wrapper(prog, target, self.rng.randrange(1, 4))
        hole = "(%s (- $n 1) %s %s)" % (
            target, self.next_cell(prog, body, ctx), self.next_older(body, ctx))
        step = self.context(prog, body, ctx, hole, self.rng.randrange(1, 5))
        base = self.base(prog, body, ctx)
        if self.chance(0.7):
            text = "(if (== $n 0) %s %s)" % (base, step)
        elif self.chance(0.5):
            text = "(case $n ((0 %s) ($m %s)))" % (base, step)
        else:
            text = "(if (> $n 0) %s %s)" % (step, base)
        return "(= (sp%d $n $c $o) %s)" % (index, text)

    # ---- queries ------------------------------------------------------------

    def first_cell(self, prog):
        def need(name, text):
            prog.need(name)
            return text

        palette = (
            ((), lambda: "1"),
            ((), lambda: "(Pair 1 2)"),
            ((), lambda: need("one", "(one 1)")),
            ((), lambda: "(+ 1 2)"),
            (("open",), lambda: need("mk-pair", "(mk-pair)")),
            (("open",), lambda: "(Pair $w 1)"),
            (("open",), lambda: need("one", "(one $x)")),
            (("open",), lambda: need("mk-box", "(mk-box)")),
            (("open",), lambda: "(Pair $x $x)"),
            (("open",), lambda: "(Box $x)"),
        )
        return self.choose(palette)

    def observation(self, prog):
        parts = ["$r", "$x"]
        for item in ("(force $c)", "(get-state &st0)", "&tk0", "$w"):
            if self.chance(0.6):
                parts.append(item)
        if "hold" in prog.helper_names and self.chance(0.6):
            prog.need("held")
            parts.append("(collapse (held))")
        if self.chance(0.3):
            parts.append("&tk1")
        return "(Obs %s)" % " ".join(parts)

    def query(self, prog, qindex, spines, depth):
        target = "sp%d" % self.rng.randrange(spines)
        cell = self.first_cell(prog)
        older = self.pick(("$x", "$x", "(Box $x)", "(Pair $x $w)"))
        call = "(%s %d $c %s)" % (target, depth, older)
        core = "(let $c (delay %s) (let $r %s %s))" % (
            cell, call, self.observation(prog))
        r = self.rng.randrange(4)
        if r == 0:
            return ["!%s" % core]
        if r == 1:
            # The query itself an equation body, so the outer call also
            # crosses a bind's boundary.
            name = "q%d" % qindex
            return ["(= (%s) %s)" % (name, core), "!(%s)" % name]
        if r == 2:
            return ["!(collapse %s)" % core]
        name = "q%d" % qindex
        return ["(= (%s $x) %s)" % (name, core),
                "!(let $r (%s $x) ($r $x))" % name]

    def program(self):
        prog = Program()
        prog.preamble.append("; profile %s" % self.profile)
        prog.preamble.append("!(bind! &st0 (new-state 0))")
        prog.preamble.append("!(bind! &tk0 (TBox %s))" % self.pick(("$tw", "3", "(Box $tw)")))
        prog.preamble.append("!(bind! &tk1 (Box 0))")
        depths = [self.pick(DEPTHS) for _ in range(self.pick((1, 2, 2, 3)))]
        self.max_depth = max(depths)
        count = self.pick((1, 1, 2, 3))
        for i in range(count):
            prog.spines.append(self.spine(prog, i, count))
        for q, depth in enumerate(depths):
            prog.queries.extend(self.query(prog, q, count, depth))
        return prog.render()


def generate(seed, index):
    """Program index of the corpus with this seed; independent of count."""
    rng = random.Random("%d:%d" % (seed, index))
    return Generator(rng).program()


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=10)
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--out", help="directory for prog-SEED-INDEX.metta files")
    args = ap.parse_args()
    for i in range(args.start, args.start + args.count):
        text = generate(args.seed, i)
        if args.out:
            os.makedirs(args.out, exist_ok=True)
            path = os.path.join(args.out, "prog-%d-%05d.metta" % (args.seed, i))
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        else:
            print("; program %d:%d" % (args.seed, i))
            print(text)


if __name__ == "__main__":
    main()
