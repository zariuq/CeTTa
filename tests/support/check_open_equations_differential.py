#!/usr/bin/env python3
"""The compiled open equation tier against canonical equation search.

Usage: check_open_equations_differential.py CETTA_BINARY [--programs N]

Each seeded program has a few relations whose first argument is an integer
budget: every call passes a smaller budget under a positive guard, so every
query terminates.  Derivations grow doubly exponentially in the budget, so
queries start at budget 2 or less; the fixed programs keep their open
queries small for the same reason.  Heads carry constructors, integers and repeated
variables; bodies use `if` over integer comparisons, `let` and `let*` with
structured patterns, `+ - * % min max`, `(empty)`, constructors and calls.
A third family's bodies use `case` over calls and values, whose arms are
data patterns, and `if` over conditions that are no comparison: `and`,
`or` and `not` over comparisons, truth values, and calls whose answers need
not be truth values; some of its heads have equations of two arities.
A fourth family's bodies collect: `collapse` of calls and of alternatives
into let binders and in tail position, `superpose` over literal
alternatives and over a collected list, `length` of a collection, nested.
A fifth family's bodies commit: `once` of calls, of alternatives, of calls
of a typed relation, which the host owns, and of bodies over them, into let
binders and in tail position, inside collections and around them.  A sixth
family, and a fixed program, run under the extended profile: `select` with
and without a bound, `collect` and `reify`, over the same bodies.
Queries leave variables open, share them between arguments, and set
occurs-check traps.  Each query is its own document.  The output of the
default route must equal the output under CETTA_OPEN_EQUATIONS_REFERENCE=1
(canonical equation search) as a bag of answers, exit status included; documents on
which canonical search does not terminate are checked against the outputs
of the PeTTa reference implementation.
"""
import os
import random
import subprocess
import sys
import tempfile

CONSTANTS = ["a", "b", "nil"]
UNARY = ["k1", "s"]
BINARY = ["k2", "pair"]
VARS = ["$x", "$y", "$z", "$w"]
TESTS = ["<", ">", "<=", ">=", "=="]


def render(term):
    if isinstance(term, tuple):
        return "(" + " ".join(render(part) for part in term) + ")"
    return str(term)


def gen_pattern(rng, depth, variables):
    """A head or let pattern: constructors, integers, variables."""
    roll = rng.random()
    if depth == 0 or roll < 0.45:
        if rng.random() < 0.65:
            return rng.choice(variables)
        return rng.choice(CONSTANTS + [rng.randint(-2, 3)])
    if roll < 0.75:
        return (rng.choice(UNARY), gen_pattern(rng, depth - 1, variables))
    return (rng.choice(BINARY), gen_pattern(rng, depth - 1, variables),
            gen_pattern(rng, depth - 1, variables))


def vars_of(term, out):
    if isinstance(term, tuple):
        for part in term[1:]:
            vars_of(part, out)
    elif isinstance(term, str) and term.startswith("$"):
        if term not in out:
            out.append(term)
    return out


def gen_int(rng, depth):
    """Integer arithmetic over the budget and literals."""
    if depth == 0 or rng.random() < 0.4:
        return rng.choice(["$n", "$n", rng.randint(-3, 5)])
    op = rng.choice(["+", "-", "*", "%", "min", "max"])
    left = gen_int(rng, depth - 1)
    if op == "%":
        right = rng.choice([2, 3, 5, -3])
    else:
        right = gen_int(rng, depth - 1)
    return (op, left, right)


class Relation:
    def __init__(self, name, arity):
        self.name = name
        self.arity = arity


def gen_value(rng, depth, bound):
    """A value: data over bound variables, with integer arithmetic."""
    roll = rng.random()
    if depth == 0 or roll < 0.35:
        if bound and rng.random() < 0.7:
            return rng.choice(bound)
        return rng.choice(CONSTANTS + [rng.randint(-2, 4)])
    if roll < 0.5:
        return gen_int(rng, 2)
    if roll < 0.75:
        return (rng.choice(UNARY), gen_value(rng, depth - 1, bound))
    return (rng.choice(BINARY), gen_value(rng, depth - 1, bound),
            gen_value(rng, depth - 1, bound))


def gen_call(rng, relations, bound):
    target = rng.choice(relations)
    args = [("-", "$n", 1)]
    for _ in range(target.arity - 1):
        args.append(gen_value(rng, 2, bound))
    return tuple([target.name] + args)


def gen_body(rng, depth, relations, bound, fresh, may_call):
    """A tail expression.  Calls occur only where `may_call` holds, which
    is inside a positive budget guard."""
    roll = rng.random()
    if depth == 0 or roll < 0.25:
        return gen_value(rng, 2, bound)
    if roll < 0.35:
        return ("empty",)
    if roll < 0.5:
        test = rng.choice(TESTS)
        return ("if", (test, gen_int(rng, 1), gen_int(rng, 1)),
                gen_body(rng, depth - 1, relations, bound, fresh, may_call),
                gen_body(rng, depth - 1, relations, bound, fresh, may_call))
    if roll < 0.72 and may_call:
        pattern = gen_pattern(rng, 2, bound + fresh)
        vars_of(pattern, bound)
        return ("let", pattern, gen_call(rng, relations, bound),
                gen_body(rng, depth - 1, relations, bound, fresh, may_call))
    if roll < 0.85:
        pairs = []
        for _ in range(rng.randint(1, 3)):
            if may_call and rng.random() < 0.6:
                value = gen_call(rng, relations, bound)
            else:
                value = gen_value(rng, 2, bound)
            pattern = gen_pattern(rng, 2, bound + fresh)
            pairs.append((pattern, value))
            vars_of(pattern, bound)
        return ("let*", tuple(pairs),
                gen_body(rng, depth - 1, relations, bound, fresh, may_call))
    if may_call:
        return gen_call(rng, relations, bound)
    return gen_value(rng, 2, bound)


def gen_program(rng, index):
    relations = [Relation(f"r{index}x{i}", rng.randint(1, 3))
                 for i in range(rng.randint(2, 4))]
    lines = []
    for relation in relations:
        for _ in range(rng.randint(1, 4)):
            params = [gen_pattern(rng, 2, VARS) for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            fresh = [v for v in ["$p", "$q", "$r"]]
            body = ("if", (">", "$n", 0),
                    gen_body(rng, 3, relations, list(bound), fresh, True),
                    gen_body(rng, 2, relations, list(bound), fresh, False))
            if rng.random() < 0.25:
                body = gen_body(rng, 2, relations, list(bound), fresh, False)
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(4, 7)):
        relation = rng.choice(relations)
        qvars = ["$A", "$B", "$C"]
        args = [rng.randint(0, 2)]
        for _ in range(relation.arity - 1):
            roll = rng.random()
            if roll < 0.4:
                args.append(rng.choice(qvars))
            elif roll < 0.55 and len(args) > 1:
                # An occurs-check trap: the argument contains a variable
                # that another argument is.
                args.append(("k1", rng.choice(qvars)))
            else:
                args.append(gen_pattern(rng, 2, qvars))
        queries.append("!" + render(tuple([relation.name] + args)))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


TRUTHS = ["True", "False"]


def gen_condition(rng, relations, bound, may_call):
    """An if condition that is no comparison.  Each answer that is not the
    truth value True takes the second branch."""
    def compare():
        return (rng.choice(TESTS), gen_int(rng, 1), gen_int(rng, 1))
    roll = rng.random()
    if roll < 0.3:
        return (rng.choice(["and", "or"]), compare(), compare())
    if roll < 0.4:
        return ("not", compare())
    if roll < 0.55 or not may_call:
        return rng.choice(TRUTHS + ["maybe"])
    return gen_call(rng, relations, bound)


def gen_control_body(rng, depth, relations, bound, fresh, may_call):
    """A tail expression over case, if with a computed condition, let and
    calls; calls occur only where `may_call` holds."""
    roll = rng.random()
    if depth == 0 or roll < 0.2:
        if rng.random() < 0.15:
            return rng.choice(TRUTHS)
        return gen_value(rng, 2, bound)
    if roll < 0.28:
        return ("empty",)
    if roll < 0.48:
        return ("if", gen_condition(rng, relations, bound, may_call),
                gen_control_body(rng, depth - 1, relations, list(bound),
                                 fresh, may_call),
                gen_control_body(rng, depth - 1, relations, list(bound),
                                 fresh, may_call))
    if roll < 0.74:
        if may_call and rng.random() < 0.6:
            key = gen_call(rng, relations, bound)
        else:
            key = gen_value(rng, 2, bound)
        arms = []
        for _ in range(rng.randint(1, 3)):
            local = list(bound)
            pattern = gen_pattern(rng, 2, local + fresh)
            vars_of(pattern, local)
            arms.append((pattern, gen_control_body(
                rng, depth - 1, relations, local, fresh, may_call)))
        return ("case", key, tuple(arms))
    if roll < 0.87 and may_call:
        local = list(bound)
        pattern = gen_pattern(rng, 2, local + fresh)
        vars_of(pattern, local)
        return ("let", pattern, gen_call(rng, relations, bound),
                gen_control_body(rng, depth - 1, relations, local, fresh,
                                 may_call))
    if may_call:
        return gen_call(rng, relations, bound)
    return gen_value(rng, 2, bound)


def gen_control_program(rng, index):
    relations = []
    for i in range(rng.randint(2, 3)):
        arity = rng.randint(1, 3)
        relations.append(Relation(f"c{index}x{i}", arity))
        if rng.random() < 0.5:
            relations.append(Relation(f"c{index}x{i}", arity + 1))
    lines = []
    for relation in relations:
        for _ in range(rng.randint(1, 3)):
            params = [gen_pattern(rng, 2, VARS)
                      for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            fresh = ["$p", "$q", "$r"]
            body = ("if", (">", "$n", 0),
                    gen_control_body(rng, 3, relations, list(bound), fresh,
                                     True),
                    gen_control_body(rng, 2, relations, list(bound), fresh,
                                     False))
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(4, 6)):
        relation = rng.choice(relations)
        args = [rng.randint(0, 2)]
        for _ in range(relation.arity - 1):
            if rng.random() < 0.4:
                args.append(rng.choice(["$A", "$B"]))
            else:
                args.append(gen_pattern(rng, 2, ["$A", "$B"]))
        queries.append("!" + render(tuple([relation.name] + args)))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


def gen_collection_body(rng, depth, relations, bound, fresh, may_call):
    """A tail expression over collections: collapse of a call or of
    alternatives, bound by a let or returned; superpose over literal
    alternatives and over a collected list; nested; with the control
    family's forms around them."""
    roll = rng.random()
    if depth == 0 or roll < 0.15:
        return gen_value(rng, 2, bound)
    if roll < 0.35:
        return ("superpose", tuple(
            gen_collection_body(rng, depth - 1, relations, list(bound),
                                fresh, may_call)
            for _ in range(rng.randint(1, 3))))
    if roll < 0.65:
        if may_call and rng.random() < 0.6:
            source = gen_call(rng, relations, bound)
        else:
            source = gen_collection_body(rng, depth - 1, relations,
                                         list(bound), fresh, may_call)
        var = f"$c{depth}"
        local = list(bound) + [var]
        use = rng.random()
        if use < 0.35:
            body = ("superpose", var)
        elif use < 0.6:
            body = ("length", var)
        else:
            body = gen_collection_body(rng, depth - 1, relations, local,
                                       fresh, may_call)
        return ("let", var, ("collapse", source), body)
    if roll < 0.8:
        return ("collapse", gen_collection_body(
            rng, depth - 1, relations, list(bound), fresh, may_call))
    return gen_control_body(rng, depth - 1, relations, list(bound), fresh,
                            may_call)


def gen_collection_program(rng, index):
    relations = [Relation(f"k{index}x{i}", rng.randint(1, 3))
                 for i in range(rng.randint(2, 3))]
    lines = []
    for relation in relations:
        for _ in range(rng.randint(1, 3)):
            params = [gen_pattern(rng, 2, VARS)
                      for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            fresh = ["$p", "$q", "$r"]
            body = ("if", (">", "$n", 0),
                    gen_collection_body(rng, 3, relations, list(bound),
                                        fresh, True),
                    gen_collection_body(rng, 2, relations, list(bound),
                                        fresh, False))
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(4, 6)):
        relation = rng.choice(relations)
        args = [rng.randint(0, 2)]
        for _ in range(relation.arity - 1):
            if rng.random() < 0.4:
                args.append(rng.choice(["$A", "$B"]))
            else:
                args.append(gen_pattern(rng, 2, ["$A", "$B"]))
        query = tuple([relation.name] + args)
        if rng.random() < 0.3:
            query = ("collapse", query)
        queries.append("!" + render(query))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


def gen_once_body(rng, depth, relations, host, bound, fresh, may_call):
    """A tail expression around `once`: once of a call, of a host goal, of
    alternatives or of a body over them, bound by a let or returned; host
    goals with several answers before and inside a once; collections of
    onces; with the control family's forms around them."""
    roll = rng.random()
    if depth == 0 or roll < 0.15:
        return gen_value(rng, 2, bound)
    if roll < 0.3:
        return ("superpose", tuple(
            gen_once_body(rng, depth - 1, relations, host, list(bound),
                          fresh, may_call)
            for _ in range(rng.randint(1, 3))))
    if roll < 0.7:
        pick = rng.random()
        if may_call and pick < 0.35:
            source = gen_call(rng, relations, bound)
        elif pick < 0.6:
            source = (host, gen_value(rng, 1, bound))
        else:
            source = gen_once_body(rng, depth - 1, relations, host,
                                   list(bound), fresh, may_call)
        if rng.random() < 0.5:
            var = f"$o{depth}"
            return ("let", var, ("once", source), gen_once_body(
                rng, depth - 1, relations, host, list(bound) + [var], fresh,
                may_call))
        return ("once", source)
    if roll < 0.8:
        return ("collapse", gen_once_body(
            rng, depth - 1, relations, host, list(bound), fresh, may_call))
    if roll < 0.9:
        var = f"$h{depth}"
        return ("let", var, (host, gen_value(rng, 1, bound)), gen_once_body(
            rng, depth - 1, relations, host, list(bound) + [var], fresh,
            may_call))
    return gen_control_body(rng, depth - 1, relations, list(bound), fresh,
                            may_call)


def gen_once_program(rng, index):
    relations = [Relation(f"n{index}x{i}", rng.randint(1, 3))
                 for i in range(rng.randint(2, 3))]
    host = f"h{index}"
    lines = [f"(: {host} (-> Atom Atom))"]
    for _ in range(rng.randint(2, 3)):
        lines.append(f"(= ({host} {render(gen_pattern(rng, 1, ['$v']))}) "
                     f"{render(gen_value(rng, 2, ['$v']))})")
    for relation in relations:
        for _ in range(rng.randint(1, 3)):
            params = [gen_pattern(rng, 2, VARS)
                      for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            fresh = ["$p", "$q", "$r"]
            body = ("if", (">", "$n", 0),
                    gen_once_body(rng, 3, relations, host, list(bound),
                                  fresh, True),
                    gen_once_body(rng, 2, relations, host, list(bound),
                                  fresh, False))
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(4, 6)):
        relation = rng.choice(relations)
        args = [rng.randint(0, 2)]
        for _ in range(relation.arity - 1):
            if rng.random() < 0.4:
                args.append(rng.choice(["$A", "$B"]))
            else:
                args.append(gen_pattern(rng, 2, ["$A", "$B"]))
        query = tuple([relation.name] + args)
        if rng.random() < 0.3:
            query = ("collapse", query)
        queries.append("!" + render(query))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


def gen_select_body(rng, depth, relations, host, bound, fresh, may_call):
    """A tail expression around the extended profile's collections:
    `select` of one answer and of k, `collect` and `reify`, over calls, host
    goals, alternatives and bodies over them; bound by a let or returned."""
    roll = rng.random()
    if depth == 0 or roll < 0.15:
        return gen_value(rng, 2, bound)
    if roll < 0.3:
        return ("superpose", tuple(
            gen_select_body(rng, depth - 1, relations, host, list(bound),
                            fresh, may_call)
            for _ in range(rng.randint(1, 3))))
    if roll < 0.8:
        pick = rng.random()
        if may_call and pick < 0.35:
            source = gen_call(rng, relations, bound)
        elif pick < 0.6:
            source = (host, gen_value(rng, 1, bound))
        else:
            source = gen_select_body(rng, depth - 1, relations, host,
                                     list(bound), fresh, may_call)
        form = rng.random()
        if form < 0.25:
            control = ("select", source)
        elif form < 0.6:
            control = ("select", rng.randint(0, 3), source)
        elif form < 0.8:
            control = ("collect", source)
        else:
            control = ("reify", source)
        if rng.random() < 0.5:
            var = f"$s{depth}"
            return ("let", var, control, gen_select_body(
                rng, depth - 1, relations, host, list(bound) + [var], fresh,
                may_call))
        return control
    if roll < 0.9:
        var = f"$h{depth}"
        return ("let", var, (host, gen_value(rng, 1, bound)),
                gen_select_body(rng, depth - 1, relations, host,
                                list(bound) + [var], fresh, may_call))
    return gen_control_body(rng, depth - 1, relations, list(bound), fresh,
                            may_call)


def gen_select_program(rng, index):
    relations = [Relation(f"x{index}s{i}", rng.randint(1, 3))
                 for i in range(rng.randint(2, 3))]
    host = f"hs{index}"
    lines = [f"(: {host} (-> Atom Atom))"]
    for _ in range(rng.randint(2, 3)):
        lines.append(f"(= ({host} {render(gen_pattern(rng, 1, ['$v']))}) "
                     f"{render(gen_value(rng, 2, ['$v']))})")
    for relation in relations:
        for _ in range(rng.randint(1, 3)):
            params = [gen_pattern(rng, 2, VARS)
                      for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            fresh = ["$p", "$q", "$r"]
            body = ("if", (">", "$n", 0),
                    gen_select_body(rng, 3, relations, host, list(bound),
                                    fresh, True),
                    gen_select_body(rng, 2, relations, host, list(bound),
                                    fresh, False))
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(4, 6)):
        relation = rng.choice(relations)
        args = [rng.randint(0, 2)]
        for _ in range(relation.arity - 1):
            if rng.random() < 0.4:
                args.append(rng.choice(["$A", "$B"]))
            else:
                args.append(gen_pattern(rng, 2, ["$A", "$B"]))
        query = tuple([relation.name] + args)
        if rng.random() < 0.3:
            query = ("collapse", query)
        queries.append("!" + render(query))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


def gen_productive_pattern(rng, variables, depth=1):
    roll = rng.random()
    if depth == 0 or roll < 0.6:
        return rng.choice(variables)
    if roll < 0.75:
        return ("s", gen_productive_pattern(rng, variables, depth - 1))
    if roll < 0.92:
        return ("k2", gen_productive_pattern(rng, variables, depth - 1),
                gen_productive_pattern(rng, variables, depth - 1))
    return rng.choice(["a", "b", "nil"])


def gen_productive_term(rng, bound, depth=2):
    roll = rng.random()
    if depth == 0 or roll < 0.4:
        return rng.choice(bound + ["a", "b"]) if bound else rng.choice(["a", "b"])
    if roll < 0.6:
        return ("s", gen_productive_term(rng, bound, depth - 1))
    return ("k2", gen_productive_term(rng, bound, depth - 1),
            gen_productive_term(rng, bound, depth - 1))


def gen_productive_program(rng, index):
    """Programs that answer: variable-heavy patterns, calls with fresh open
    arguments inside bodies, constructor results."""
    relations = [Relation(f"q{index}x{i}", rng.randint(2, 3))
                 for i in range(rng.randint(2, 3))]
    lines = []
    for relation in relations:
        for _ in range(rng.randint(1, 3)):
            params = [gen_productive_pattern(rng, VARS)
                      for _ in range(relation.arity - 1)]
            head = tuple([relation.name, "$n"] + params)
            bound = vars_of(head, [])
            base = ("empty",) if rng.random() < 0.15 else \
                gen_productive_term(rng, bound)
            pairs = []
            local = list(bound)
            for step in range(rng.randint(1, 2)):
                target = rng.choice(relations)
                args = [("-", "$n", 1)]
                for _ in range(target.arity - 1):
                    roll = rng.random()
                    if roll < 0.3:
                        args.append(rng.choice(["$p", "$q", "$r"]))
                    else:
                        args.append(gen_productive_term(rng, local, 1))
                pattern = gen_productive_pattern(
                    rng, ["$u", "$v", "$p", "$q"] + local, 1)
                pairs.append((pattern, tuple([target.name] + args)))
                vars_of(pattern, local)
                vars_of(tuple(["_"] + args), local)
            result = gen_productive_term(rng, local)
            recursive = ("let*", tuple(pairs), result)
            if rng.random() < 0.3:
                test = rng.choice(TESTS)
                recursive = ("if", (test, gen_int(rng, 1), gen_int(rng, 1)),
                             recursive, gen_productive_term(rng, local))
            body = ("if", (">", "$n", 0), recursive, base)
            lines.append(f"(= {render(head)} {render(body)})")
    queries = []
    for _ in range(rng.randint(3, 6)):
        relation = rng.choice(relations)
        args = [rng.randint(1, 2)]
        for _ in range(relation.arity - 1):
            roll = rng.random()
            if roll < 0.5:
                args.append(rng.choice(["$A", "$B"]))
            elif roll < 0.6:
                args.append(("s", rng.choice(["$A", "$B"])))
            else:
                args.append(gen_productive_term(rng, ["$A", "$B"], 1))
        queries.append("!" + render(tuple([relation.name] + args)))
    base = "\n".join(lines) + "\n"
    return [base + query + "\n" for query in queries]


CLASSICS = [
    # Peano numbers and budgeted append over open arguments.
    """(= (nat $n Z) Z)
(= (nat $n (S $m)) (if (> $n 0) (let $k (nat (- $n 1) $m) (S $k)) (empty)))
(= (ap $n nl $ys) $ys)
(= (ap $n (cns $h $t) $ys) (if (> $n 0) (let $r (ap (- $n 1) $t $ys) (cns $h $r)) (empty)))
(= (plus $n Z $y) $y)
(= (plus $n (S $x) $y) (if (> $n 0) (let $z (plus (- $n 1) $x $y) (S $z)) (empty)))
!(nat 5 $x)
!(ap 4 $x $y)
!(ap 5 (cns 1 (cns 2 nl)) (cns 3 $t))
!(ap 5 $x (cns 3 nl))
!(plus 4 $a $b)
!(plus 4 (S $a) (S (S Z)))
""",
    # A small type inferencer: answers keep type variables open.
    """(= (lkp $n (bnd $v $t $rest) $v) $t)
(= (lkp $n (bnd $w $t $rest) $v) (if (> $n 0) (lkp (- $n 1) $rest $v) (empty)))
(= (tyof $n $env (lit $k)) int)
(= (tyof $n $env (vr $v)) (lkp $n $env $v))
(= (tyof $n $env (lm $v $b)) (if (> $n 0) (let $t (tyof (- $n 1) (bnd $v $a $env) $b) (arr $a $t)) (empty)))
(= (tyof $n $env (ap $f $x)) (if (> $n 0) (let* (((arr $a $r) (tyof (- $n 1) $env $f)) ($a (tyof (- $n 1) $env $x))) $r) (empty)))
!(tyof 6 emp (lm x (lm y (ap (vr x) (vr y)))))
!(tyof 6 emp (lm f (lm x (ap (vr f) (ap (vr f) (vr x))))))
!(tyof 6 emp (lm x (ap (vr x) (vr x))))
!(tyof 6 (bnd k int emp) (ap (lm x (vr x)) (vr k)))
!(tyof 3 emp $e)
""",
    # Selection with open tails, counted by a budget; repeated variables.
    """(= (sel $n (cns $x $t)) (pr $x $t))
(= (sel $n (cns $y $t)) (if (> $n 0) (let (pr $x $r) (sel (- $n 1) $t) (pr $x (cns $y $r))) (empty)))
(= (same $x $x) yes)
(= (same $x (f $x)) loop)
!(sel 4 (cns 1 (cns 2 (cns 3 nl))))
!(sel 3 (cns $a (cns 2 $rest)))
!(same $u $u)
!(same $u (f $u))
!(same (g $u) $u)
!(same $u $v)
""",
    # Relational occurrences in heads: a callable subterm runs after the
    # structural match, in source order, its value unified with the query
    # subterm; a list whose head element is a term is data.
    """(= (identity $x) $x)
(= (twice $x) (pair $x $x))
(= (view (identity $x)) (pair $x $x))
(= (view2 (identity $x) (twice $y)) (triple $x $y $x))
(= (nested (box (identity $x)) $x) ok)
(= (lookup ((pair $n $t) $rest) $n) $t)
(= (lookup ((pair $m $t) $rest) $n) (lookup $rest $n))
(= (extend $env $k $v) ((pair $k $v) $env))
!(view (identity value))
!(view $q)
!(view2 value (pair a a))
!(view2 $u (pair $w b))
!(nested (box v) v)
!(nested $z v)
!(lookup ((pair a 1) ((pair b 2) nil)) b)
!(lookup ((pair a 1) ((pair b 2) nil)) $k)
!(lookup (extend (extend nil a 1) b 2) $k)
""",
    # An authority change between the answers of a suspended open call: a
    # translator rule for a relation outside the program is added and removed
    # while the call's remaining alternatives wait; they still run.
    """(= (lane one) ok)
(= (lane two) (empty))
(= (lane three) (empty))
(= (walk $n (one $p)) (let $_ (lane one) (if (== $n 0) (done $p) (walk (- $n 1) $next))))
(= (walk $n (two $p)) (let $_ (lane two) (if (== $n 0) never (walk (- $n 1) $next))))
(= (walk $n (three $p)) (let $_ (lane three) (if (== $n 0) never (walk (- $n 1) $next))))
(= (other x) y)
!(let $before (walk 2 $first) (let $_ (add-translator-rule! other) (let $during (walk 2 $second) (let $_ (remove-translator-rule! other) (walk 2 $third)))))
!(let $before (walk 1 $first) (let $_ (add-translator-rule! other) (pair $before (walk 1 $second))))
""",
    # Equations added or removed between the answers of an open call: calls
    # already entered keep their equations, later calls see the change.
    """(= (p a) 1)
(= (p b) 2)
(= (p c) 3)
(= (chain $n Z) Z)
(= (chain $n (S $m)) (if (> $n 0) (let $k (chain (- $n 1) $m) (S $k)) (empty)))
(= (grow) (let $_ (add-atom &self (= (chain $n (T $m)) (if (> $n 0) (let $k (chain (- $n 1) $m) (T $k)) (empty)))) done))
!(let $v (p $x) (if (== $v 1) (let $_ (add-atom &self (= (p d) 4)) (r $x $v)) (r $x $v)))
!(let $v (p $x) (if (== $v 1) (let $_ (add-atom &self (= (q z) 9)) (r $x $v)) (r $x $v)))
!(let $v (p $x) (if (== $v 2) (let $_ (remove-atom &self (= (p c) 3)) (r $x $v)) (r $x $v)))
!(let $v (chain 3 $x) (if (== $v (S Z)) (let $_ (grow) (pair $x $v)) (pair $x $v)))
""",
    # Destinations: a demanded constructor meets an equation's exposed
    # output before its body runs, bounding a recursive inverse search.
    """(= (plus Z $right) $right)
(= (plus (S $left) $right) (S (plus $left $right)))
!(let (plus $left (S Z)) (S (S (S (S Z)))) $left)
!(collapse (let (plus $left $right) (S (S Z)) ($left $right)))
!(let (S (S (S (S Z)))) (plus $left (S Z)) $left)
!(collapse (let (plus (S Z) Z) impossible present))
""",
    # Grounded arithmetic past the integer path, after earlier answers:
    # floats, bigints, int64 overflow, zero divisors and raised errors, and
    # `==` over symbols, structures and unbound variables.
    """(= (p a) 1)
(= (p b) (+ 1.5 2.5))
(= (p c) (+ 9223372036854775807 1))
(= (p d) (* 3 4611686018427387904))
(= (p e) (- 0.0 2.5))
(= (q a) 1)
(= (q b) (+ c 1))
(= (q c) (/ 7 0))
(= (q d) 7)
(= (t 1) one)
(= (t $x) (if (== $x foo) yes no))
(= (w 1) one)
(= (w $x) (if (== $x $x) same diff))
(= (u 1) one)
(= (u $x) (if (< $x 2.5) small big))
(= (s (pt 1 2)) one)
(= (s $x) (if (== $x (pt 1 2)) same diff))
!(p $x)
!(collapse (p $x))
!(q $x)
!(collapse (q $x))
!(t $q)
!(t foo)
!(w $q)
!(u $q)
!(u 7)
!(s $q)
!(s (pt 1 2))
""",
    # Builtin names: an equation for a machine-named builtin does not
    # replace the builtin, inside a compiled body or at the root.
    """(= (reverse $x) (mine $x))
(= (last $x) (mylast $x))
(= (usea $x) (let $r (reverse $x) (got $r)))
(= (usel $x) (let $r (last $x) (got $r)))
!(usea (1 2 3))
!(usel (1 2 3))
!(reverse (1 2 3))
""",
    # Program and authority changes between answers: pending alternatives
    # keep the equations their calls entered with; later calls enter the
    # current definitions, or leave the tier when those are outside it.
    """(= (p a) 1)
(= (p b) 2)
(= (q 1) one)
(= (q 2) two)
(= (callq $y) (q $y))
(= (outer $z) (let $v (q $z) (let $w (callq $u) ($z $v $u $w))))
!(let $v (p $x) (if (== $v 1) (let $_ (add-atom &self (= (p c) (superpose (3 4)))) (pair $x $v)) (pair $x $v)))
!(let $v (p $x) (if (== $v 1) (let $_ (remove-atom &self (= (p a) 1)) (let $_ (remove-atom &self (= (p b) 2)) (pair $x $v))) (pair $x $v)))
!(let $v (p $x) (if (== $v 1) (let $_ (add-atom &self (: p (-> Atom Number))) (pair $x $v)) (pair $x $v)))
!(let $r (outer $z) (let $_ (add-atom &self (= (q 3) (superpose (x y)))) $r))
""",
    # Long deterministic loops and searches: the region is collected
    # between steps, cells are compacted, and backtracking across
    # collections restores exactly.
    """(= (cnt $n $x) (if (> $n 0) (cnt (- $n 1) $x) (done $x)))
(= (acc $n $l) (if (> $n 0) (acc (- $n 1) (cons $n $l)) (len $l)))
(= (len ()) 0)
(= (len (cons $h $t)) (+ 1 (len $t)))
(= (digit) 0)
(= (digit) 1)
(= (digit) 2)
(= (digit) 3)
(= (digit) 4)
(= (digit) 5)
(= (digit) 6)
(= (digit) 7)
(= (digit) 8)
(= (digit) 9)
(= (sum3 $s) (let $a (digit) (let $b (digit) (let $c (digit) (if (== (+ $a (+ $b $c)) $s) (t $a $b $c) (empty))))))
(= (app Nil $l $l) done)
(= (app (Cons $h $t) $l (Cons $h $r)) (app $t $l $r))
(= (mk $n) (if (> $n 0) (Cons $n (mk (- $n 1))) Nil))
(= (splits $n) (let $l (mk $n) (let $d (app $x $y $l) (pair $x $y))))
(= (burn $n $k) (if (> $n 0) (burn (- $n 1) (+ $k 1)) $k))
(= (spread $x) (let $b (burn 30000 0) (sp $x $b)))
!(cnt 300000 $q)
!(acc 100000 ())
!(collapse (sum3 25))
!(collapse (splits 8))
!(collapse (let $d (digit) (spread $d)))
""",
    # Selection: a call whose other equations cannot match leaves no
    # alternative behind, while an equation selection cannot refute (a
    # repeated variable) stays one.
    """(= (rank (sen ($x (stv $f $c)) $e)) $c)
(= (rank (sen ($x (stv $f $c)) $x)) -1.0)
(= (rank ()) -99999.0)
(= (best $b ()) $b)
(= (best $b (cons $h $t)) (if (> (rank $h) (rank $b)) (best $h $t) (best $b $t)))
!(best () (cons (sen (a (stv 1.0 0.5)) (1)) (cons (sen (b (stv 1.0 0.9)) (2)) (cons (sen (c (stv 1.0 0.7)) (3)) ()))))
!(collapse (rank (sen (a (stv 1.0 0.5)) (1))))
!(rank ())
""",
    # Arithmetic in heads, guards and results.
    """(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))
(= (walk $n $x) (pr $n $x))
(= (walk $n $x) (if (> $n 0) (walk (- $n 1) (st (% (* $n 7) 5) $x)) (empty)))
(= (mm $n $k) (if (>= $n 0) (pr (min $n $k) (max $n $k)) (empty)))
!(fib 15)
!(walk 5 $z)
!(walk 3 (st $a $b))
!(mm 3 $k)
""",
    # Builtin data names in heads and bodies: `,` and `|` pairs, truth and
    # metatype names are constructors, so their relations run on the tier.
    """(= (swap (, $x $y)) (, $y $x))
(= (fst (, $x $y)) $x)
(= (pairs $n) (, $n Z))
(= (pairs $n) (if (> $n 0) (, $n (pairs (- $n 1))) (empty)))
(= (tag $x) (| $x (True $x)))
(= (proof $n (, $a $b)) (if (> $n 0) (, (proof (- $n 1) $a) (proof (- $n 1) $b)) (empty)))
(= (proof $n (Atom $a)) (Atom $a))
!(swap $p)
!(swap (, a $q))
!(swap (swap (, $u v)))
!(fst (, $a b))
!(pairs 3)
!(tag $t)
!(proof 3 (, (Atom a) (, $x (Atom c))))
!(proof 2 $w)
""",
    # Matches over spaces on the tier: atoms with variables are freshened per
    # match, a conjunction matches its patterns in turn, a template may call
    # a relation that matches again, a named space is read like `&self`, a
    # reference that names no space has no atoms, and atoms added by an answer
    # are invisible to the match that was already running.
    """!(bind! &kb2 (new-space))
!(add-atom &kb2 (p z 7))
!(add-atom &kb2 (p y $w))
(p a 1)
(p b 2)
(p $v 3)
(q 1 one)
(q 3 $t)
(= (look $k) (match &self (p $k $n) (found $k $n)))
(= (both $x) (match &self (, (p $x $n) (q $n $m)) (pair $x $m)))
(= (named $s $k) (match $s (p $k $n) (in $k $n)))
(= (chain $k) (match &self (p $k $n) (back $n)))
(= (back $n) (match &self (q $n $m) $m))
(= (same $k) (match &self (p $k $k) yes))
(= (grow $k) (match &self (p $k $n) (let $u (add-atom &self (p new 9)) $n)))
(= (nospace $k) (match 42 (p $k $n) $n))
!(look $k)
!(look a)
!(look c)
!(both $x)
!(chain $k)
!(named &kb2 $k)
!(named &self b)
!(same $k)
!(grow $k)
!(look new)
!(nospace $k)
""",
    # Host goals: operations outside the fragment run on the host and the
    # tier resumes once per answer.  A value read into a host goal is taken
    # as a value, never evaluated again; a deterministic host goal leaves
    # nothing behind it; a nondeterministic one resumes after backtracking.
    """(= (foo $x) (* $x 10))
(= (Rank $x) 1)
(= (pick $f $best $t)
   (if (== $t ())
       $best
       (let* (($h (car-atom $t)) ($r (cdr-atom $t)))
             (if (> ($f $h) 0) (pick $f $h $r) (pick $f $best $r)))))
(= (drive $n $l)
   (if (> $n 0) (let $p (pick Rank 0 $l) (drive (- $n 1) (cons-atom $p ()))) $l))
(= (loop $n $acc)
   (if (> $n 0) (loop (- $n 1) (let $l (length $acc) (append $acc ($l)))) $acc))
(= (count $n $s) (if (> $n 0) (count (- $n 1) (+ $s (size-atom (cons-atom $n ())))) $s))
(= (three $x) (let $y (superpose (1 2 3)) (pr $x $y)))
(= (nest $x) (let $y (superpose (1 2)) (let $z (superpose (a b)) (tr $x $y $z))))
(= (fo $x) (once (superpose (($x 1) ($x 2)))))
(= (co $x) (collapse (superpose ($x 1 $x))))
(= (tl $x) (let (w $y) (collapse (superpose ((w $x)))) $y))
(= (mk $h $a) ($h $a 2))
(= (g $a $b) (+ $a $b))
(= (firsts $l) (if (== $l ()) () (let* (($h (car-atom $l)) ($t (cdr-atom $l))) (cons-atom $h (firsts $t)))))
!(drive 3 (cons-atom 7 (cons-atom (cons-atom foo (4)) ())))
!(collapse (let $x (pick Rank 0 (cons-atom (cons-atom foo (1)) (cons-atom 5 ()))) $x))
!(let $r (loop 40 ()) (length $r))
!(count 3000 0)
!(three a)
!(nest q)
!(let ($a $b) (fo z) $b)
!(co k)
!(tl v)
!(mk 1 x)
!(mk 2.5 x)
!(mk g 3)
!(mk zz 3)
!(mk "s" 3)
!(firsts (1 2 3))
!(collapse (firsts (cons-atom (cons-atom foo (1)) ())))
!(pick Rank 0 ())
!(car-atom ())
""",
    # A type-pure operation whose result is an error is the host's: the
    # dialect decides what an error of that operation observes.
    """(= (hd $l) (car-atom $l))
(= (tl $l) (cdr-atom $l))
(= (walk $n $l) (if (> $n 0) (walk (- $n 1) $l) (hd $l)))
(= (walk2 $n $l) (if (> $n 0) (walk2 (- $n 1) $l) (tl $l)))
!(hd ())
!(collapse (hd ()))
!(walk 2 ())
!(walk 2 5)
!(walk2 2 ())
!(collapse (walk 2 ()))
!(walk 2 (a b))
!(walk2 2 (a b c))
""",
    # A host goal that changes the program: the calls its continuation
    # makes enter the current version, including a relation whose own
    # equations only relay to the host and a head the goal defines.
    """(= (rev $x) old)
(= (relay $x) (size-atom $x))
(= (mut) (let $b (rev 0) (let $_ (add-atom &self (= (rev $x) new)) (pair $b (rev 0)))))
(= (mut2 $n) (let $_ (add-atom &self (= (grown $n) yes)) (grown $n)))
(= (via $x) (let $s (relay $x) (+ $s 1)))
(= (via2 $n $x) (if (> $n 0) (via2 (- $n 1) $x) (via $x)))
!(mut)
!(mut2 4)
!(via (a b c))
!(via2 3 (a b))
!(relay (a))
""",
    # A dynamic call whose head is a call: the elements are evaluated in
    # order, then the head's value applies when it is callable (a lambda, a
    # partial application, a symbol with equations) and is data otherwise.
    # A ground add-atom is admitted as the machine admits it, a program
    # change included; a let binder only counting operations read takes its
    # producer's count, and a counted match yields its atoms' number.
    """(= (f $x) (fa $x))
(= (g $x) (gb $x))
(= (h $x) ((f $x) (g $x)))
(= (mkl $n) (|-> ($y) (+ $y $n)))
(= (appl $n $v) ((mkl $n) $v))
(= (numv $n) $n)
(= (appn $n) ((numv $n) x))
(= (sym) k)
(= (k $v) (kk $v))
(= (apps $v) ((sym) $v))
(= (sym2) nope)
(= (apps2 $v) ((sym2) $v))
(= (add2 $a $b) (+ $a $b))
(= (mkp) (add2 1))
(= (appp $v) ((mkp) $v))
(= (two $x) (superpose ((f $x) (g $x))))
(= (appnd $x) ((two $x) $x))
(= (ad $x) (let $_ (add-atom &self (item $x)) (collapse (match &self (item $y) $y))))
(= (adm $x) (let $_ (add-atom &self (= (gen $x) made)) (gen $x)))
(= (atoms) (match &self (item $y) $y))
(= (cnt) (let $items (collapse (match &self (item $y) $y)) (length $items)))
(= (cnt2) (let* (($a (collapse (superpose (1 2 3)))) ($b (size-atom $a))) ($b (length $a))))
(= (nocnt) (let $items (collapse (superpose (1 2))) (pair (length $items) $items)))
!(h 1)
!(appl 2 5)
!(appn 7)
!(apps 3)
!(apps2 3)
!(appp 4)
!(appnd q)
!(ad 1)
!(adm 5)
!(length (collapse (atoms)))
!(let $_ (add-atom &self (item 1)) (length (collapse (atoms))))
!(cnt)
!(cnt2)
!(nocnt)
""",
    # A ground add-atom's result as a relation's answer, which a collection
    # keeps after the call's cursor has closed.
    """(= (admit-new $space $x)
   (let $st (s $x)
        (if (== () (collapse (once (match $space $st True))))
            (add-atom $space $st)
            (empty))))
(= (fresh-items $n)
   (collapse (let* (($v (superpose (a b c a b)))
                    ($r (admit-new &seen ($n $v))))
                   ($v $r))))
!(fresh-items 1)
!(let $_ (fresh-items 1) (fresh-items 1))
""",
    # Applications whose head is a variable: its value decides whether the
    # application is a relation's call, a builtin's, a lambda's, or data.
    """(= (sq $x) (* $x $x))
(= (pick a) 1)
(= (pick b) 2)
(= (two $x) (superpose ((f $x) (g $x))))
(= (ap $f $x) ($f $x))
(= (ap2 $f $x $y) ($f $x $y))
(= (tup $a $b) ($a $b))
(= (nest $f $x) ($f (sq $x)))
(= (best $f $l) (if (> ($f (car-atom $l)) 0) yes no))
!(ap sq 5)
!(ap pick a)
!(ap pick c)
!(ap Sentence 3)
!(ap2 + 2 3)
!(ap two q)
!(tup 1 2)
!(tup Foo bar)
!(nest sq 3)
!(best sq (2 3))
!(ap (|-> ($y) (+ $y 1)) 4)
!(let $r (ap $u 7) ok)
!(collapse (ap pick $z))
""",
    # A once commits to its body's first answer: its body's remaining
    # alternatives go, and so do the remaining answers of host goals the
    # body made, here calls of a typed relation, which the host owns.  A
    # body with no answer fails the once; bindings its answer made remain.
    """(: hgen (-> Atom Atom))
(= (hgen $x) (h1 $x))
(= (hgen $x) (h2 $x))
(= (hgen $x) (h3 $x))
(= (gen $x) (g1 $x))
(= (gen $x) (g2 $x))
(= (gen $x) (g3 $x))
(= (first-gen $x) (once (gen $x)))
(= (escape) (let $r (once (let $v (superpose (1 2 3)) (pair $v $w))) (seen $r $w)))
(= (first-host $x) (once (hgen $x)))
(= (host-then-tier $x) (once (let $a (hgen $x) (let $b (gen $a) (pair $a $b)))))
(= (all-firsts) (collapse (let $y (superpose (a b c)) (once (gen $y)))))
(= (all-host-firsts) (collapse (let $y (superpose (a b)) (once (let $h (hgen $y) (tag $h))))))
(= (none) (once (let $x (gen zz) (if (== $x nope) $x (empty)))))
(= (none-host $x) (once (let $h (hgen $x) (if (== $h nope) $h (empty)))))
(= (nested $x) (once (let $a (once (gen $x)) (let $b (hgen $a) (both $a $b)))))
(= (outer $x) (let $o (superpose (1 2)) (once (let $h (hgen $x) (pair $o $h)))))
(= (pick-second $x) (once (let $h (hgen $x) (if (== $h (h2 $x)) $h (empty)))))
(= (two-hosts $x) (once (let* (($h (hgen $x)) ($k (hgen $h))) (if (== $k (h2 (h3 $x))) (got $h $k) (empty)))))
(= (after-once $x) (let $f (once (hgen $x)) (let $g (gen $f) (res $f $g))))
(= (count-once) (length (collapse (let $y (superpose (1 2 3 4)) (once (hgen $y))))))
!(first-gen a)
!(escape)
!(first-host a)
!(host-then-tier a)
!(all-firsts)
!(all-host-firsts)
!(collapse (none))
!(collapse (none-host a))
!(nested a)
!(collapse (outer a))
!(pick-second a)
!(two-hosts a)
!(collapse (after-once a))
!(count-once)
""",
]


# Outputs fixed by the PeTTa reference implementation, where canonical
# equation search does not terminate: a closed call whose destination is
# demanded is bounded by it.
# Programs run under the extended profile, whose collections the tier runs.
EXTENDED_CLASSICS = [
    """(: hgen (-> Atom Atom))
(= (hgen $x) (h1 $x))
(= (hgen $x) (h2 $x))
(= (hgen $x) (h3 $x))
(= (gen $x) (g1 $x))
(= (gen $x) (g2 $x))
(= (gen $x) (g3 $x))
(= (nat $n) $n)
(= (nat $n) (nat (+ $n 1)))
(= (none $x) (if (== $x nope) $x (empty)))
(= (two $x) (select 2 (gen $x)))
(= (one $x) (select 1 (gen $x)))
(= (firstof $x) (select (gen $x)))
(= (zero $x) (select 0 (gen $x)))
(= (all $x) (collect (gen $x)))
(= (materialized $x) (reify (gen $x)))
(= (lazy2) (select 2 (nat 0)))
(= (lazy1) (select (nat 0)))
(= (escapes) (let $r (select (let $v (superpose (1 2 3)) (pair $v $w))) (seen $r $w)))
(= (copied) (let $r (select 2 (let $v (superpose (1 2 3)) (pair $v $w))) (seen $r $w)))
(= (fresh) (collect (superpose ((pair 1 $w) (pair 2 $w)))))
(= (host2 $x) (select 2 (let $h (hgen $x) (tag $h))))
(= (host1 $x) (select (let $h (hgen $x) (tag $h))))
(= (hostall $x) (collect (hgen $x)))
(= (hostpair $x) (select 2 (let* (($h (hgen $x)) ($k (hgen $h))) (got $h $k))))
(= (bound $k $x) (select $k (gen $x)))
(= (nested) (collapse (let $y (superpose (a b)) (select 2 (gen $y)))))
!(two a)
!(one a)
!(firstof a)
!(zero a)
!(all a)
!(materialized a)
!(lazy2)
!(lazy1)
!(escapes)
!(copied)
!(fresh)
!(collapse (select (none a)))
!(select 2 (none a))
!(collect (none a))
!(host2 a)
!(host1 a)
!(hostall a)
!(hostpair a)
!(bound 2 a)
!(bound 0 a)
!(bound 5 a)
!(nested)
!(select 2 (gen a))
!(select (gen a))
!(collect (gen a))
!(reify (gen a))
!(select 2 (nat 0))
!(select -1 (gen a))
""",
]

# Computed arguments must not change a static call into a dynamic dispatch.
CLASSICS.append("""(= (divide-computed $x) (/ 10 (- $x 2)))
(= (sort-computed $x) (msort (+ $x 1)))
(= (dynamic-forward $f $x) (+ 1 ($f $x)))
(= (divide-or-value $x) (divide-computed $x))
(= (divide-or-value $x) 7)
!(catch (collapse (divide-computed 2)))
!(collapse (let $f (superpose (divide-computed)) ($f 2)))
!(catch (collapse (divide-computed 4)))
!(catch (sort-computed 2))
!(collapse (let $f (superpose (sort-computed)) ($f 2)))
!(catch (collapse (dynamic-forward (superpose (divide-or-value)) 2)))
!(catch (collapse (dynamic-forward (superpose (divide-or-value)) 1)))
""")

def occurs_reuse_document(depth):
    # Two unbound names defeat the singleton-support shortcut. The first
    # check exhausts the large graph; the second finds a cycle in that same
    # graph. Its previously visited nodes must not survive the logical reset.
    term = '$other'
    for _ in range(depth):
        term = f'(Branch $needle {term})'
    return f"""(: same-term (-> Atom Atom %Undefined%))
(= (same-term $x $x) hit)
(: twice (-> Atom Atom %Undefined%))
(= (twice $term $needle)
   (let $first (same-term $fresh $term) (same-term $needle $term)))
(: accept-term (-> Atom %Undefined%))
(= (accept-term $term) (same-term $fresh $term))
!(collapse (twice {term} $needle))
!(accept-term {term})
"""


PETTA_FIXED = [
    (occurs_reuse_document(24), "()\nhit\n"),
    (occurs_reuse_document(64), "()\nhit\n"),
    # The annotations admit a call and filter its answers. Two applicable
    # declarations are not two executions (type_calls_once_per_tuple).
    ("""(: overloaded-length (-> Atom Number))
(: overloaded-length (-> Atom %Undefined%))
(= (overloaded-length $xs)
   (case $xs ((End 0) ((Link $head $tail) (+ 1 (overloaded-length $tail))))))
(= (wrapped-overloaded-length $xs) (overloaded-length $xs))
!(collapse (wrapped-overloaded-length (Link a (Link b End))))
(: overloaded-choice (-> Atom Number))
(: overloaded-choice (-> Atom %Undefined%))
(= (overloaded-choice $x) 3)
(= (overloaded-choice $x) 4)
!(collapse (overloaded-choice ok))
""", "(2)\n(3 4)\n"),
    ("""(: alias-length (-> Atom %Undefined%))
(= (alias-length $xs)
   (case $xs ((End 0) ((Link $head $xs) (+ 1 (alias-length $xs))))))
(= (wrapped-alias-length $xs) (alias-length $xs))
!(collapse (wrapped-alias-length (Link a End)))
(: ordinary-length (-> Atom %Undefined%))
(= (ordinary-length $xs)
   (case $xs ((End 0) ((Link $head $tail) (+ 1 (ordinary-length $tail))))))
(= (wrapped-ordinary-length $xs) (ordinary-length $xs))
!(wrapped-ordinary-length (Link a (Link b End)))
""", "()\n2\n"),
    ("""(= (nat) Z)
(= (nat) (S (nat)))
(= (nat2 $u) Z)
(= (nat2 $u) (S (nat2 $u)))
(= (natp $x) (pair $x (nat)))
(= (wrap $n) (let $m (nat2 $n) (box $m)))
!(let (S (S Z)) (nat) found)
!(let (nat2 u) (S (S Z)) found)
!(let (pair a (S Z)) (natp a) found2)
!(let (box (S Z)) (wrap 0) found3)
""", "found\nfound\nfound2\nfound3\n"),
]


def run(binary, path, reference, extended=False, strict_open=False):
    env = dict(os.environ)
    if strict_open:
        env["CETTA_PREPARED_PURE_REFERENCE"] = "1"
        env["CETTA_OPEN_QUERY_BODIES"] = "0"
    if reference:
        env["CETTA_OPEN_EQUATIONS_REFERENCE"] = "1"
    else:
        env.pop("CETTA_OPEN_EQUATIONS_REFERENCE", None)
    command = [binary, "--lang", "petta"]
    if extended:
        command += ["--profile", "extended"]
    command.append(path)
    result = subprocess.run(command, env=env, capture_output=True, text=True,
                            timeout=120)
    return result.returncode, result.stdout, result.stderr


def check_wide_heads(binary, directory):
    path = os.path.join(directory, "indexed-heads.metta")
    for count in (64, 65, 257):
        for cons in (False, True):
            def pattern(head, first, second):
                if cons:
                    return f"(cons {head} (cons {first} (cons {second} ())))"
                return f"({head} {first} {second})"

            first = pattern("Key", "$same", "$same")
            later = pattern("Key", "$left", "$right")
            clauses = ["(= (indexed $value) early)",
                       f"(= (indexed {first}) equal)"]
            clauses.extend(f"(= (indexed {pattern(f'Tag{i}', '$x', '$y')}) wrong)"
                           for i in range(count - 5))
            clauses.extend([f"(= (indexed {later}) hit)",
                            "(= (indexed $value) middle)",
                            f"(= (indexed {later}) hit)"])
            queries = ["!(collapse (indexed (quote (Key A B))))",
                       "!(collapse (indexed (quote (Key A A))))",
                       "!(collapse (indexed (quote (Missing A B))))",
                       "!(collapse (indexed (cons Key (cons A (cons B ())))))"]
            with open(path, "w") as handle:
                handle.write("\n".join(clauses + queries) + "\n")
            expected = "(early hit middle hit)\n(early equal hit middle hit)\n(early middle)\n(early hit middle hit)\n"
            for reference in (False, True):
                status, result, stderr = run(binary, path, reference, strict_open=True)
                assert status == 0 and result == expected, (count, cons, reference, result, stderr)


def check_mixed_tags(binary, directory):
    # A tag may stand alone or head commands of several arities. Repeated
    # variables, open heads and cons patterns still need the full matcher.
    path = os.path.join(directory, "mixed-tags.metta")
    for count in (64, 65, 257):
        clauses = [
            "(= (visit $cmd) before)",
            "(= (visit Ping) atom)",
            "(= (visit (Ping $x)) unary)",
            "(= (visit (Ping $x $x)) repeated)",
            "(= (visit 7) seven)",
            "(= (visit (7 $x)) number)",
            "(= (visit (cons Ping $tail)) sequence)",
            "(= (visit $cmd) after)",
            "(= (visit (Ping $x)) unary)",
        ]
        for i in range(count - len(clauses)):
            pat = f"Tag{i}" if i % 2 else f"(Tag{i} $x $y $z)"
            clauses.append(f"(= (visit {pat}) other)")
        cases = [
            ("Ping", "before atom after"),
            ("7", "before seven after"),
            ("(quote (7 A))", "before number after"),
            ("(quote (Ping A))", "before unary sequence after unary"),
            ("(quote (Ping A A))", "before repeated sequence after"),
            ("(quote (Ping A B))", "before sequence after"),
            ("(quote (Ping))", "before sequence after"),
            ("(quote ($tag A))", "before unary number sequence after unary"),
            ("(quote ($tag A A))", "before repeated sequence after"),
            ("(quote (Missing A))", "before after"),
            ("(cons Ping (cons A ()))", "before unary sequence after unary"),
            ("()", "before after"),
            ("Tag1", "before after other"),
            ("(quote (Tag0 A B C))", "before after other"),
        ]
        queries = [f"!(collapse (visit {x}))" for x, _ in cases]
        expected = "".join(f"({answers})\n" for _, answers in cases)
        with open(path, "w") as handle:
            handle.write("\n".join(clauses + queries) + "\n")
        for reference in (False, True):
            status, result, stderr = run(binary, path, reference, strict_open=True)
            assert status == 0 and result == expected, (count, reference, result, stderr)


def main():
    args = sys.argv[1:]
    programs = 40
    if "--programs" in args:
        position = args.index("--programs")
        programs = int(args[position + 1])
        del args[position:position + 2]
    binary = os.path.abspath(args[0])
    rng = random.Random(20260924)
    answers = 0
    documents = []
    for classic in CLASSICS:
        lines = classic.strip().splitlines()
        base = [line for line in lines if not line.startswith("!")]
        for query in (line for line in lines if line.startswith("!")):
            documents.append("\n".join(base + [query]) + "\n")
    for index in range(programs):
        documents += gen_program(rng, index)
        documents += gen_productive_program(rng, index)
    control = random.Random(20260925)
    for index in range(programs):
        documents += gen_control_program(control, index)
    collections = random.Random(20260926)
    for index in range(programs):
        documents += gen_collection_program(collections, index)
    onces = random.Random(20260927)
    for index in range(programs):
        documents += gen_once_program(onces, index)
    extended = set()
    for classic in EXTENDED_CLASSICS:
        lines = classic.strip().splitlines()
        base = [line for line in lines if not line.startswith("!")]
        for query in (line for line in lines if line.startswith("!")):
            extended.add(len(documents))
            documents.append("\n".join(base + [query]) + "\n")
    selects = random.Random(20260928)
    for index in range(programs):
        for document in gen_select_program(selects, index):
            extended.add(len(documents))
            documents.append(document)
    with tempfile.TemporaryDirectory(prefix="open-equations-") as directory:
        check_wide_heads(binary, directory)
        check_mixed_tags(binary, directory)
        queries = 0
        for index, text in enumerate(documents):
            query_index = 0
            if True:
                path = os.path.join(directory, f"d{index}.metta")
                with open(path, "w") as handle:
                    handle.write(text)
                tier = run(binary, path, False, index in extended)
                reference = run(binary, path, True, index in extended)
                queries += 1
                # Observations are bags: each document is one query, and
                # its answers may come in any order.
                if tier[0] != reference[0] or \
                        sorted(tier[1].splitlines()) != \
                        sorted(reference[1].splitlines()):
                    sys.stderr.write(
                        f"FAIL document {index}: exit "
                        f"{tier[0]} / {reference[0]}\n{text}\n"
                        f"open tier:\n{tier[1][:1500]}\n{tier[2][-800:]}\n"
                        f"reference:\n{reference[1][:1500]}\n"
                        f"{reference[2][-800:]}\n")
                    return 1
                answers += len(tier[1].splitlines())
        for index, (text, expected) in enumerate(PETTA_FIXED):
            path = os.path.join(directory, f"fixed{index}.metta")
            with open(path, "w") as handle:
                handle.write(text)
            tier = run(binary, path, False)
            queries += 1
            if tier[0] != 0 or tier[1] != expected:
                sys.stderr.write(
                    f"FAIL fixed document {index}: exit {tier[0]}\n{text}\n"
                    f"open tier:\n{tier[1][:1500]}\n{tier[2][-800:]}\n"
                    f"expected:\n{expected}\n")
                return 1
    print(f"PASS: {queries} queries ({answers} output lines) equal "
          "canonical equation search")
    return 0


if __name__ == "__main__":
    sys.exit(main())
