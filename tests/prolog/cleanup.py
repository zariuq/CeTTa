"""Differential checks for SWI cleanup, retries and update lifetimes."""

import itertools
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile


PRELUDE = r"""
:- dynamic event/1, row/1.
rows(Xs) :- pause, findall(X,row(X),Xs).
branch(What,Before-After) :- rows(Before), (call(What) -> true ; true), rows(After).
elsewhere(What,View) :-
    setup_call_cleanup(engine_create(R,branch(What,R),E),engine_next(E,View),engine_destroy(E)).
record(X) :- pause, assertz(event(X)).
value(X,V) :- pause, (var(X) -> V=free ; V=X).
observe(Tag,X,Y) :- value(X,V), value(Y,W), record(at(Tag,V,W)).
inspect(B) :- arg(1,B,X), nb_current(box,box(Y)), record(boxes(X,Y)).
run :-
    example(I), retractall(event(_)), nb_delete(box),
    catch((experiment(I), record(answer), fail ; true), E, record(caught(E))),
    findall(X,event(X),Trace), writeq(Trace), nl, fail.
run.
"""


def histories():
    bodies = ["X=a", "fail", "throw(body)", "(X=a;X=b)", "(X=a;fail)",
              "(X=a;throw(retry))", "(X=a,!,fail)", "(X=a,throw(body))"]
    cleanups = ["true", "fail", "throw(closed)", "(Y=x;Y=y)",
                "(record(action),!,fail)", "throw(error(bad,ctx))"]
    contexts = ["{}", "once({})", "({} -> record(then) ; record(else))", r"\+ ({})",
                "({},!)", "({},throw(out))", "({},fail)", "catch({},body,record(recovery))"]
    # Each action is observed in the caller's context. A final list
    # of solutions alone cannot tell when a cleanup ran.
    for body, first, second, context in itertools.product(bodies, cleanups, cleanups, contexts):
        inner = (f"setup_call_catcher_cleanup((A=one;A=two), ({body}), I,"
                 f" (observe(inner(I),X,A),({first})))")
        outer = (f"setup_call_catcher_cleanup(true,({inner},observe(answer,X,I),observe(link,A,Y)),O,"
                 f" (observe(outer(O),X,Y),({second})))")
        yield context.format(f"({outer},observe(return,X,O))")

    # Return order and nesting order can disagree. A choice created by
    # a cleanup can also occupy a slot previously used by its caller.
    for left, right, wrap, end in itertools.product(
            ["(X=a;X=b)", "(X=a;throw(left))", "(X=a;fail)"],
            ["(Y=c;Y=d)", "(Y=c;throw(right))", "(Y=c;fail)"],
            ["{}", "once({})", "with_mutex(s,{})", "catch({},right,record(handled))"],
            ["true", "fail", "throw(after)", "(fail;throw(later))", "!", "(X==a->fail;true)"]):
        a = f"setup_call_catcher_cleanup(true,{left},A,record(first(A)))"
        b = f"setup_call_catcher_cleanup(true,{right},B,((fail;true),record(second(B))))"
        both = f"({a},observe(between,X,Y),{wrap.format(b)},observe(through,X,Y))"
        yield (f"setup_call_catcher_cleanup(true,{both},C,record(outer(C))),"
               f"observe(out,X,Y),{end}")

    # A successful condition cancels the fallback even when every
    # action fails. If the condition has alternatives, keep their effects.
    arms = ["true", "fail", "!", "throw(arm)", "(X=a;X=b)"]
    for body, arm, context in itertools.product(bodies, arms, contexts):
        soft = f"(({body}) *-> (record(hit),{arm}) ; record(miss))"
        yield context.format(f"setup_call_catcher_cleanup(true,{soft},K,observe(K,X,X))")

    # Clause edits roll back as a group. Changes to globals do not.
    for scope, body, cleanup, context in itertools.product(
            ["transaction({})", "snapshot({})", "with_mutex(file,{})",
             "transaction(with_mutex(file,{}))", "snapshot(transaction({}))"],
            bodies, cleanups, contexts):
        action = (f"setup_call_cleanup(record(open),"
                  f"(nb_linkval(box,box(saved)),({body}),observe(proof,X,Y)),"
                  f"(observe(close,X,Y),({cleanup})))")
        query = context.format(scope.format(action))
        yield (f"catch((({query})->record(yes);record(no)),E,record(caught(E))),"
               f"(nb_current(box,B)->record(B);record(absent))")

    # A nested engine has a different owner. Compare its two observations,
    # the caller's private read and the result after publication or rollback.
    edits = ["assertz(row(a))", "asserta(row(b))", "once(retract(row(a)))",
             "retractall(row(a))", "(retractall(row(_)),assertz(row(c)))"]
    endings = ["transaction(({}))", "snapshot(({}))", r"\+ transaction(({},fail))",
               "catch(transaction(({},throw(abort))),abort,true)"]
    for own, other, end, inner in itertools.product(edits, edits, endings,
                                                    ["{}", "transaction({})", "snapshot({})"]):
        action = (f"{own},elsewhere(({inner.format(other)}),B),rows(T),"
                  "nb_setval(box,views(B,T)),assertz(row(tail))")
        yield (f"retractall(row(_)),assertz(row(a)),assertz(row(d)),assertz(row(a)),"
               f"{end.format(action)},nb_getval(box,R),record(R),rows(F),record(F)")

    for store, get, update, context in itertools.product(
            ["nb_linkval", "nb_setval"], ["nb_current", "nb_getval"],
            ["a", "t(b)", "[item(1)]"], contexts):
        action = f"(nb_setarg(1,X,{update}),inspect(B),(true;fail))"
        yield (f"B=box(old),{store}(box,B),{get}(box,X),inspect(B),"
               f"({context.format(action)},inspect(B);inspect(B),fail)")

    # A nested reader can require a value overwritten after its mark.
    # Observe each name both inside the scope and after retry.
    for update, context in itertools.product(
            ["b_setval(box,b)", "nb_setval(box,c)", "nb_delete(box)",
             "b_setval(extra,1),b_setval(box,b),b_setval(extra,2)"], contexts):
        observe = "(nb_current(box,V)->record(V);record(absent))"
        body = f"(b_setval(box,a),{update},{observe},(fail;throw(body)))"
        scoped = context.format(body)
        yield (f"b_setval(box,initial),b_setval(box,outer),"
               f"(catch(({scoped}),body,record(handler)),fail;true),"
               f"{observe},(nb_current(extra,W)->record(W);record(no_extra))")


def populations():
    """Vary wildcard frequency, key count and imbalance independently."""
    rng = random.Random(396)
    for size in (2, 3, 4, 5, 6, 7, 9, 10, 12, 16, 19, 21, 22, 32, 49, 60, 78):
        for wild in sorted({0, 1, 2, 3, 4, size // 2, size - 1}):
            fixed = size - wild
            for keys in sorted({1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 16, 19, 20, 21, 25, 30, 40, fixed}):
                if 0 < keys <= fixed:
                    yield wild, [i % keys for i in range(fixed)]
                    yield wild, list(range(keys)) + [rng.randrange(keys) for _ in range(fixed-keys)]


def check_retries(native, swipl, probe):
    # Each call exhausts its wildcard rows. The remaining heads would
    # raise an error on the repeated variable before the last field.
    # Each predicate gets its own fresh first call in both engines.
    cases = list(populations())
    for tag in ("static", "dynamic", "bound"):
        rows = ["observe(G) :- catch((G,fail;write(n)),error(occurs_check(_,_),_),write(e))."]
        goals = []
        for i, (wild, fields) in enumerate(cases):
            name = f"candidate_{i}"
            arity = 4 if tag == "bound" else 3
            if tag != "static":
                rows.append(f":- dynamic {name}/{arity}.")
            head = name + ("(_," if tag == "bound" else "(")
            rows.extend([head + "_,_,_)."] * wild)
            for j, field in enumerate(fields):
                functor = "f" if j == 0 else "g"
                rows.append(head + f"X,{functor}(X),b{field}).")
            first = "x," if tag == "bound" else ""
            goals.append(f"observe({name}({first}X,X,a))")
        # Keep the syntax depth independent of the number of cases.
        batches = []
        for i in range(0, len(goals), 80):
            batches.append(f"batch_{i}")
            rows.append(f"batch_{i} :- " + ",".join(goals[i:i+80]) + ".")
        rows.append("run :- set_prolog_flag(occurs_check,error)," + ",".join(batches) + ",nl.")
        probe.write_text("\n".join(rows) + "\n", encoding="utf-8")
        for mode in ("reference", "0", "auto", "eager"):
            cmd = ([swipl, "-q", "-f", "none", "-s", probe, "-g", "run,halt"]
                   if mode == "reference" else
                   [native, "--lang", "prolog", "--profile", "swi", "--query", "run,halt.", probe])
            proc = subprocess.run(cmd, text=True, capture_output=True, timeout=60,
                                  env={**os.environ, "CETTA_PREPARED_PURE_NATIVE": mode})
            events = proc.stdout.rstrip("\n")
            if proc.returncode or proc.stderr or len(events) != len(cases) or set(events) != {"e", "n"}:
                raise SystemExit(f"{tag} {mode} returned {proc.returncode} with "
                                 f"{len(events)} observations, {proc.stderr[:300]}")
            if mode == "reference":
                expected = events
            elif events != expected:
                i = next(i for i, e in enumerate(events) if e != expected[i])
                raise SystemExit(f"{tag} {mode} candidate_{i} {cases[i]} "
                                 f"SWI {expected[i]} CeTTa {events[i]}")
    print(f"PASS: {3 * len(cases)} retry and head exception cases in all three modes")


def main():
    swipl = shutil.which("swipl")
    if not swipl:
        raise SystemExit("swipl is required for the reference run")
    native = Path(sys.argv[1]).resolve()
    cases = list(histories())
    with tempfile.TemporaryDirectory() as directory:
        probe = Path(directory) / "cleanup.pl"
        cetta = [native, "--lang", "prolog", "--profile", "swi", "--query", "run,halt.", probe]
        for offset in range(0, len(cases), 256):
            batch = cases[offset:offset + 256]
            indexes = "".join(f"example({i}).\n" for i in range(len(batch)))
            clauses = "".join(f"experiment({i}) :- {q}.\n" for i, q in enumerate(batch))
            streams = []
            # A collection between two observations changes none of them. In
            # swipl it can: a cleanup that a cut runs then finds variables free.
            for command, pause in (([swipl, "-q", "-f", "none", "-s", probe, "-g", "run,halt"],
                                    "true"), (cetta, "true"), (cetta, "garbage_collect")):
                probe.write_text(f"{PRELUDE}pause :- {pause}.\n{indexes}{clauses}",
                                 encoding="utf-8")
                result = subprocess.run(command, capture_output=True, text=True, timeout=60)
                rows = result.stdout.splitlines()
                if result.returncode or result.stderr or len(rows) != len(batch):
                    raise SystemExit(f"{command[0]} returned {result.returncode} and {len(rows)} "
                                     f"traces in batch {offset}, {result.stderr[:300]}")
                streams.append(rows)
            for i, (reference, observed, collected) in enumerate(zip(*streams)):
                if not reference == observed == collected:
                    raise SystemExit(f"cleanup {offset+i} {batch[i]}\nSWI {reference}\n"
                                     f"CeTTa {observed}\nCeTTa with collections {collected}")
        check_retries(native, swipl, probe)
    print(f"PASS: {len(cases)} ordered SWI cleanup, transaction, soft cut and mutation histories, "
          "also with a collection at every step")


if __name__ == "__main__":
    main()
