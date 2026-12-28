#!/usr/bin/env python3
"""Compare live transactional search with ordinary one-step tcalc exploration.

The reference gives each branch its own program counter and store. It explores
to quiescence. Only states containing a result count as successful executions.
Compare a published answer and both complete space bags with one such outcome;
if the set is empty the live call must fail and both original bags must survive.
"""
import argparse
import itertools
from pathlib import Path
import os
import subprocess
import tempfile

from check_transform_differential import atoms_of


def text(term):
    if isinstance(term, tuple):
        return "(" + " ".join(map(text, term)) + ")"
    return term


def reference(initial, plan, answer):
    rules = []
    variables = sorted({t for op in (plan, answer) for t in leaves(op) if t.startswith("$")})

    def pc(n):
        return ("pc" + str(n), *variables)

    def edge(before, after, take=(), read=(), absent=(), make=()):
        clauses = [("take", pc(before), *take), ("make", *after, *make)]
        if read:
            clauses.append(("read", *read))
        clauses.extend(("absent", fact) for fact in absent)
        rules.append(("transform", "r" + str(len(rules)), *clauses))

    ids = itertools.count(1)

    def compile_plan(ops, entry, end):
        for op in ops:
            dest = next(ids)
            if op == ("fail",):
                return
            if op[0] == "choose":
                for branch in op[1:]:
                    compile_plan(branch, entry, dest)
            else:
                fact = ("at", op[1], op[2])
                edge(entry, [pc(dest)], **{op[0]: [fact]})
            entry = dest
        edge(entry, [pc(end)])

    stop = next(ids)
    compile_plan(plan, 0, stop)
    edge(stop, [("result", answer)])
    return "\n".join(map(text, [("step", "one"), ("store", "multiset"), *initial, pc(0), *rules]))


def leaves(term):
    if isinstance(term, tuple):
        for child in term:
            yield from leaves(child)
    else:
        yield term


def live(initial, plan, answer):
    def locate(ops):
        result = []
        for op in ops:
            if op[0] == "choose":
                result.append(("choose", locate(op[1]), locate(op[2])))
            elif op == ("fail",):
                result.append(op)
            else:
                mode, space, pattern = op
                result.append((mode, "&" + space, pattern))
        return tuple(result)

    lines = ["!(import! &self (library lib_tcalc_control))",
             "!(bind! &left (new-space))", "!(bind! &right (new-space))"]
    lines += ["!" + text(("add-atom", "&" + loc, fact)) for _, loc, fact in initial]
    lines += ["!" + text(("answer", ("collapse", ("tcalc:commit-first", locate(plan), answer))))]
    lines += ["!" + text((loc, ("collapse", ("get-atoms", "&" + loc)))) for loc in ("left", "right")]
    return "\n".join(lines)


def bag(facts):
    return tuple(sorted(facts, key=repr))


def run(binary, lang, path, source, options=None):
    path.write_text(source + "\n")
    proc = subprocess.run([binary, "--lang", lang, str(path)], text=True, capture_output=True,
                          env={**os.environ, **(options or {})}, timeout=30, check=True)
    return atoms_of(proc.stdout)


def compare(binary, work, case, initial, plan, answer, options):
    program = reference(initial, plan, answer)
    states = run(binary, "tcalc", work / "control.tcalc", program)
    if not any(fact[0] == "explored" and ("finished", "true") in fact for fact in states):
        raise AssertionError(f"{case}: reference exploration was incomplete: {states}")
    winners = set()
    for entry in states:
        if entry[0] == "outcome":
            results = [r[1] for r in entry[1:] if r[0] == "result"]
            if results:
                assert len(results) == 1
                winners.add(((results[0],), bag(fact for fact in entry[1:] if fact[0] == "at")))
    if not winners:
        winners.add(((), bag(initial)))

    observed = run(binary, "petta", work / "live.metta", live(initial, plan, answer), options)
    values = {fact[0]: fact[1] for fact in observed if isinstance(fact, tuple) and len(fact) == 2}
    actual = (values["answer"], bag(("at", loc, t) for loc in ("left", "right") for t in values[loc]))
    if actual not in winners:
        raise AssertionError(f"{case}: got {actual}, expected one of {winners}\n{program}")


def cases():
    x = "$x"
    pick = ("take", "left", ("ticket", x))
    log = ("make", "right", ("log", x))
    ok = ("read", "right", ("ok", x))
    deny = ("absent", "right", ("deny", x))
    missing = ("read", "right", ("missing",))
    other = ("take", "left", ("ticket", "b"))
    for tickets in ((), ("a",), ("b",), ("a", "a"), ("a", "b"), ("b", "a", "b")):
        for permitted in ((), ("b",), ("a", "b")):
            initial = tuple(("at", "left", ("ticket", v)) for v in tickets)
            initial += tuple(("at", "right", ("ok", v)) for v in permitted)
            initial += (("at", "right", ("deny", "a")),)
            for name, plan in [
                ("publish", (pick, log, ok, deny)),
                ("read-own-write", (pick, log, ("take", "right", ("log", x)), deny)),
                ("duplicate", (pick, ("take", "left", ("ticket", x)), log)),
                ("read-then-take", (("read", "left", ("ticket", x)), pick, log)),
                ("take-then-read", (pick, ("read", "left", ("ticket", x)), log)),
                ("explicit-failure", (("choose", (pick, log, ("fail",)), (pick, deny)), log)),
                ("failed-prefix", (("choose", (pick, log, missing), (pick, log)), ok)),
                ("nested", (pick, ("choose", (log, ("choose", (missing,), (deny,))), (other,)), ok)),
            ]:
                yield f"{name}/{tickets}/{permitted}", initial, plan, ("won", x)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    corpus = list(cases())
    carriers = [{}, {"CETTA_TRANSFORM_TCALC_CARRIER": "terms"}]
    with tempfile.TemporaryDirectory() as directory:
        for options in carriers:
            for name, initial, plan, answer in corpus:
                compare(binary, Path(directory), name, initial, plan, answer, options)
    print(f"PASS: {len(corpus)} plan/store cases agree with complete tcalc outcome bags on {len(carriers)} live carriers")


if __name__ == "__main__":
    main()
