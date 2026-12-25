#!/usr/bin/env python3
"""Check written eliminations, their interpretations and the constructor equations."""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol as S
from cetta.conversion import Formation
from check_lean_formation import quote
from check_lean_induction import ROOT


def request(block, choices, *tasks, fuel=192):
    return S("Elimination"), fuel, block, choices, *tasks


def review(e, name, *names):
    source = " ".join((name, *names))
    block, = e.eval(f"(formation:paths (formation:source (quote ({source}))))").to_python()
    if block[0] != S("Declarations"):
        raise AssertionError(block)
    return block


def uses(*names):
    return tuple((S(n), 0) for n in names)


def named(e, definition):
    result, = e.eval(f"(formation:client {definition})").to_python()
    if result[0] != S("Has"):
        raise AssertionError(result)
    return result


def outcome(e, body, expected):
    val, = e.eval(f"(type:normal {body})").to_python()
    if val[0] != S("Normal") or val[2] != quote(e, expected):
        raise AssertionError((body, expected, val))


def original_clients():
    with Engine(language="relay") as e:
        e.import_("formation")
        e.load(ROOT / "examples/relay/inquiry.metta")
        clients = []
        for family, definition in (("Inquiry", "inquire"), ("Level", "measure"), ("Rose", "countFirst")):
            block = review(e, family)
            client = named(e, definition)
            clients.append(client)
            yield definition, request(block, uses(family), client), "Abstracted"
            yield "budget", request(block, uses(family), client, fuel=0), "Unresolved"
        block = review(e, "Inquiry", "Level", "Rose")
        yield "joint", request(block, uses("Rose", "Inquiry", "Level"), *clients), "Abstracted"
        yield "missing-operation", request(block, uses("Inquiry"), *clients), "Outside"
        yield "duplicate-operation", request(block, uses("Inquiry", "Inquiry"), clients[0]), "Conflict"
        yield "wrong-family", request(block, uses("survey"), clients[0]), "UnknownName"

        # Replacing just the child whose answer is requested keeps
        # the recursive shape and arity, but changes the answer index.
        _, body, T = clients[0]
        def swap(t):
            if isinstance(t, tuple):
                if len(t) == 2 and t[0] == S("Fst") and t[1][0] == S("App"):
                    return S("Snd"), t[1]
                return tuple(map(swap, t))
            return t
        wrong = swap(body)
        if wrong == body:
            raise AssertionError("child mutation not applied")
        yield "other-child", request(block, uses("Inquiry"), (S("Has"), wrong, T)), "Unresolved"

        def probe(term):
            return request(block, uses("Rose"), quote(e, f"(Has {term} Nat)"))
        expr = ("(IndG Rose (Params (Rose Nat)) (fn t Nat) "
                "(Cases (Case bud (fn item zero)) (Case grove (fn f (fn ih (succ (Fst (App ih zero))))))) "
                "(Indices) (bud (Rose Nat) (bud Nat zero)))")
        outcome(e, expr, "zero")
        yield "recursive-payload", probe(expr), "Abstracted"
        yield "imagined-child", probe(expr.replace("fn item zero", "fn item (fn ih zero)")), "Unresolved"
        yield "missing-hypothesis", probe(expr.replace("(fn ih (succ (Fst (App ih zero))))", "zero")), "Unresolved"
        yield "unused-bad-case", probe(expr.replace("(succ (Fst (App ih zero)))", "Nat")), "Unresolved"

        # The inner elimination sees an outer binder and a second
        # principle. It must not be captured by the outer motive.
        e.eval("(import! &self vectors (Cons End Nil Vec end))")
        v = review(e, "Vec", "End")
        term = ("(IndG Vec (Params Nat) (fn n (fn xs Nat)) "
                "(Cases (Case Nil zero) (Case Cons (fn n (fn x (fn tail (fn ih "
                "(IndG End (Params) (fn unit Nat) (Cases (Case end x)) (Indices) end))))))) "
                "(Indices (succ zero)) (Cons Nat zero (succ zero) (Nil Nat)))")
        outcome(e, term, "(succ zero)")
        yield "nested", request(v, uses("vectors::End", "vectors::Vec"), quote(e, f"(Has {term} Nat)")), "Abstracted"

    with Engine(language="relay") as e:
        e.import_("formation")
        e.load(ROOT / "examples/relay/forest.metta")
        expr = ("(IndG Forest (Params) (fn t Forest Nat) "
                "(Cases (Case tip zero) (Case branch (fn kids (fn rec (succ (App rec zero)))))) "
                "(Indices) (branch (fn n Nat (branch (fn y Nat tip)))))")
        outcome(e, expr, "(succ (succ zero))")
        yield "pointwise", request(review(e, "Forest"), uses("Forest"),
                                   quote(e, f"(Has {expr} Nat)")), "Abstracted"


def variants(e):
    def one(name):
        return e.eval(name).to_python()[0]

    block, ops, client = map(one, ("&family", "&ops", "&client"))
    impl, target = map(one, ("&implementation", "&expected"))
    _, lhs, ty = client
    yield "example", request(block, ops, client), "Abstracted"
    op, family, params, motive, cases, indices, major = lhs
    head, more, base = cases
    if more[1] != S("counted") or base[1] != S("begin"):
        raise AssertionError("case mutation basis")

    def call(arms=cases, ps=params, ns=indices, motive=motive):
        return request(block, ops, (S("Has"), (op, family, ps, motive, arms, ns, major), ty))
    yield "reordered", call((head, base, more)), "Abstracted"
    for cs in ((head,), (head, more), (head, more, more), (head, base, base),
               (head, more, base, base), (head, more, (S("Case"), S("missing"), base[2]))):
        yield "coverage", call(cs), "Outside"
    yield "bad-parameter", call(ps=(S("Params"),)), "Outside"
    yield "bad-index", call(ns=(S("Indices"), S("zero"))), "Unresolved"
    yield "missing-index", call(ns=(S("Indices"),)), "Outside"
    yield "wrong-motive", call(motive=quote(e, "(fn n (fn t Nat))")), "Unresolved"
    yield "bad-binder", call(motive=quote(e, "(fn n (Sort 0) (fn t Nat))")), "Unresolved"

    def run(table, right=target, kind="Compute"):
        return request(block, ops, (S(kind), table, (S("At"), lhs, right, ty)))

    yield "symbolic", run(impl), "Computes"
    yield "sample", run(impl, kind="Interpret"), "Interpreted"
    yield "unknown-answer", run(impl, quote(e, "(Pair (succ zero) (Pair zero (Refl (succ zero))))")), "Unresolved"
    yield "wrong-evidence", run(impl, quote(e, "(Pair (succ zero) (Pair (succ (succ zero)) (Refl zero)))")), "Unresolved"
    # Retain the right count and type the witness at the wrong
    # returned identifier; no assignment repairs a bad source term.
    wrong = quote(e, "(Pair zero (Pair (succ (succ zero)) (Refl zero)))")
    yield "other-sensor", run(impl, wrong), "Unresolved"
    pair = S("At"), lhs, target, ty
    bad_pair = S("At"), lhs, wrong, ty
    for i in range(3):
        pairs = [pair, pair]
        pairs.insert(i, bad_pair)
        yield "joint-failure", request(block, ops, (S("Compute"), impl, *pairs)), "Unresolved"
    yield "empty-batch", request(block, ops, (S("Compute"), impl)), "Outside"
    batch = []
    # Generate independent input/output pairs. The ID varies separately
    # from the length. The original cases and method order stay fixed.
    for i in ("zero", "(succ zero)", "(succ (succ zero))"):
        k = quote(e, i)
        ns = (S("Indices"), k)
        T = quote(e, f"(Sigma actual Nat (Sigma n Nat (Id Nat actual {i})))")
        value = (S("begin"), S("Nat"), k)
        tally = S("zero")
        for depth in range(8):
            subject = op, family, params, motive, cases, ns, value
            expected = S("Pair"), k, (S("Pair"), tally, (S("Refl"), k))
            query = (S("Compute"), impl, (S("At"), subject, expected, T))
            yield "by-sensor", request(block, ops, query, fuel=384), "Computes"
            if depth == 7:
                yield "insufficient-search", request(block, ops, query, fuel=8), "Unresolved"
            batch.append(query[-1])
            tally = S("succ"), tally
            value = S("counted"), S("Nat"), k, value
    yield "joint-computation", request(block, ops, (S("Compute"), impl, *batch), fuel=384), "Computes"
    d, a, b, rec = impl
    for bad in ((d, a, b), (a, d, b, rec), (d, a, b, rec, rec),
                (d, (a[0], S("Nat")), b, rec), (d, a, b, (rec[0], S("zero")))):
        yield "bad-assignment", run(bad), "Unresolved"
    yield "name", run((d, (b[0], a[1]), b, rec)), "Unresolved"
    yield "no-new-premise", run((d, a, b, (rec[0], quote(e, "(Ref reading)")))), "Outside"


def dial(e):
    e.run("(: Dial (Inductive 0 (Sort 0) (Constructors (left Dial) (right Dial) "
          "(advance (Pi k Dial Dial)))))")
    term = ("(IndG Dial (Params) (fn n Nat) (Cases (Case left zero) (Case right (succ zero)) "
            "(Case advance (fn k (fn i (succ i))))) (Indices) right)")
    outcome(e, term, "(succ zero)")
    # Collapsing the two nullary constructors still lets a typed
    # interpreter use either base method, so one test can be misleading.
    table = ("((Dial Nat) (left zero) (right zero) (advance (fn n (succ n))) "
             "((Elim Dial) (fn P (fn z (fn w (fn s (fn n "
             "(IndG Nat (Params) P (Cases (Case zero z) (Case succ s)) (Indices) n))))))))")
    block = review(e, "Dial")
    for mode in ("Interpret", "Compute"):
        for i, mapping in enumerate((table, table.replace("Case zero z", "Case zero w"))):
            for j, value in enumerate(("zero", "(succ zero)")):
                q = quote(e, f"({mode} {mapping} (At {term} {value} Nat))")
                want = "Interpreted" if mode == "Interpret" and i == j else "Unresolved"
                yield "collapsed-bases", request(block, uses("Dial"), q), want


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_formation.lean"]
    checks = list(original_clients())
    with Engine(language="relay") as e:
        reader = Formation(e, command, "formation", cwd=args.lean_project, timeout=180)
        seen = e.load(ROOT / "examples/relay/induction_review.metta").to_python()
        if seen[-3:] != [S("Abstracted"), S("Computes"), S("Unresolved")]:
            raise AssertionError(seen)
        checks.extend(variants(e))
        checks.extend(dial(e))
        verdict, = reader.verify(e, [case for _, case, _ in checks]).to_python()
        if verdict[:2] != (S("Audited"), "formation") or len(verdict[2]) != len(checks):
            raise AssertionError(str(verdict)[-400:])
        counts = Counter()
        for (label, case, want), receipt in zip(checks, verdict[2], strict=True):
            if receipt[-1] != S(want):
                raise AssertionError((label, want, receipt, str(case)[-400:]))
            counts[want] += 1
        print("PASS induction clients:", dict(counts), "and live typed computation")


if __name__ == "__main__":
    main()
