#!/usr/bin/env python3
"""Replay actual Relay register plans in a receiver-selected Lean checker.

Compare against the two source readings at small inputs as a separate
test. No sample outputs are passed to the translation validator.
"""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import EquationPlan


def doc(zero, step, reverse):
    clauses = [f"(Record (= (rec.mix zero $x) {zero}))",
               f"(Record (= (rec.mix (succ $k) $x) {step}))"]
    if reverse:
        clauses.reverse()
    return "(Source (Record (: rec.mix (Pi n Nat (Pi m Nat Nat)))) " + " ".join(clauses) + ")"


def recursion(base, step):
    def reference(n, x):
        return base(x) if not n else step(n-1, x, lambda y: reference(n-1, y))
    return reference


def programs():
    # Direct recursion, independent of the two-coefficient algorithm.
    bases = [("zero", lambda x: 0), ("$x", lambda x: x),
             ("(succ zero)", lambda x: 1), ("(succ $x)", lambda x: x+1)]
    steps = [
        ("$x", lambda k,x,f: x), ("zero", lambda k,x,f: 0),
        ("$k", lambda k,x,f: k), ("(succ $k)", lambda k,x,f: k+1),
        ("(rec.mix $k $k)", lambda k,x,f: f(k)),
        ("(rec.mix $k zero)", lambda k,x,f: f(0)),
        ("(rec.mix $k $x)", lambda k,x,f: f(x)),
        ("(succ (rec.mix $k $x))", lambda k,x,f: f(x)+1),
        ("(rec.mix $k (succ $x))", lambda k,x,f: f(x+1)),
        ("(rec.mix $k (rec.mix $k $x))", lambda k,x,f: f(f(x))),
        ("(succ (rec.mix $k (succ $x)))", lambda k,x,f: f(x+1)+1),
    ]
    for z, base in bases:
        for s, step in steps:
            reference = recursion(base, step)
            for changed in (False, True):
                yield doc(z, s, changed), reference


def numeral(n):
    return "(succ " * n + "zero" + ")" * n


def unary(n):
    v = Symbol("zero")
    for _ in range(n):
        v = (Symbol("succ"), v)
    return v


def check_schedule(engine, text, fixed, reference):
    # Each program here has exactly two equation heads. All remaining
    # occurrences of this head are strict calls on the predecessor.
    calls = text.count("(rec.mix ") - 2
    events, paid, bought = (), 0, False
    for n in (2, 2, 2, 0, 5):
        source = sum(calls**i for i in range(n+1))
        scan = n+2
        if not bought:
            paid += max(0, source - scan)
        if not bought and paid > 6:
            route, cost, bought = "Prepare", 6+scan, True
        elif bought and source > scan:
            route, cost = "Scan", scan
        else:
            route, cost = "Source", source
        events = ((reference(n, fixed), Symbol(route), cost), *events)
    observed = engine.eval(f"""
        (let (Run $_ $events)
           (foldl-atom (quote (2 2 2 0 5)) (Run (demand:start &m {fixed} 6) ()) $run $n
             (let* (((Run $current $history) $run)
                    ((Served $y $how $fee $next) (demand:ask $current $n)))
                (Run $next (cons-atom ($y $how $fee) $history))))
           $events)""").to_python()
    if observed != [events]:
        raise AssertionError((text, events, observed))


def alterations(packet):
    tag, sources, x, plan = packet
    head, reads, entry, step = plan
    # Another parameter would answer differently for only some programs;
    # reject it because the readback has changed even when outputs tie.
    yield "parameter", (tag, sources, x+1, plan), "Rejected"
    label, arity, base, test, *instructions = step
    def changed(items, guard=test):
        return tag, sources, x, (head, reads, entry, (label, arity, base, guard, *items))
    yield "jump", changed(instructions, (test[0], test[1]+1, *test[2:])), "Outside"
    yield "suffix", changed(instructions + [instructions[-1]]), "Outside"
    yield "uninitialized", changed([(*instructions[0][:3], (Symbol("Slot"), 99),
                                     instructions[0][4]), *instructions[1:]]), "Rejected"
    tail, target, args = instructions[-1]
    swapped = (tail, target, (args[1], args[0], *args[2:]))
    yield "swapped", changed([*instructions[:-1], swapped]), "Rejected"
    yield "dropped", (tag, sources[:-1], x, plan), "Outside"
    # Both assignments can use the same scratch slot in the return arm.
    a, b, ret, *more = instructions
    # A bad read still executes even if the first real write immediately
    # replaces the destination. Move the other arm past the extra write.
    extra = (*a[:3], (Symbol("Slot"), 99), a[4])
    yield "dead_read", changed([extra, *instructions], (test[0], test[1]+1, *test[2:])), "Rejected"
    # The same move with two initialized operands is a valid dead write.
    yield "dead_write", changed([a, *instructions], (test[0], test[1]+1, *test[2:])), "Established"
    reuse = (b[0], a[1], *b[2:])
    yield "reuse", changed([a, reuse, (ret[0], (Symbol("Slot"), a[1])), *more]), "Established"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_equation_plan.lean"]
    checks, results = [], 0
    candidates = []
    with Engine(language="relay") as e:
        host = EquationPlan(e, command, "compiler", cwd=args.lean_project, timeout=180)
        e.run("!(import-as! &self equations eqs) !(import-as! &self affine aff) !(import! &self demand)")
        for i, (program, reference) in enumerate(programs()):
            x = i % 5
            installed = e.run(f"""!(bind! &m (eqs:install (quote {program})))
                      !(bind! &p (aff:prepare &m {x}))""").to_python()
            if installed != [(), ()]:
                raise AssertionError((program, x, installed))
            article = e.eval(f"(aff:article &m {x} (aff:plan &p))").to_python()[0]
            probes = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)]
            expected = (Symbol("Five"), *(unary(reference(n,y)) for n,y in probes))
            seen = e.eval("(aff:observe &m)").to_python()
            if seen != [expected]:
                raise AssertionError((program, expected, seen))
            check_schedule(e, program, x, reference)
            observations = tuple(reference(k, y) for k in range(6) for y in (0, 1, 2, 9))
            candidates.append((article, observations))
            checks.append(("original", article, "Established"))
            checks.extend(alterations(article))
            for n in (0, 1, 3):
                value = e.eval(f"(aff:apply &p {n})").to_python()[0]
                if type(value) is not int or value != reference(n, x):
                    raise AssertionError((program, n, x, value))
                for op in ("rec.mix", "Ref rec.mix"):
                    call = f"({op} {numeral(n)} {numeral(x)})"
                    out = e.eval(f"(module:query &m (quote {call}))").to_python()
                    if out != [(Symbol("Answers"), (unary(value),))]:
                        raise AssertionError((i, program, call, value, out))
                    results += 1
        for (_, old, fixed, plan), original in candidates[::2]:
            for (_, new, _, _), current in candidates[1::2]:
                packet = (Symbol("EquationReuse"), old, fixed, plan, new)
                if original == current:
                    checks.append(("equivalent", packet, "Established"))
                else:
                    checks.append(("different", packet, "Rejected"))
        report = host.verify(e, [case for _,case,_ in checks]).to_python()[0]
        if report[:2] != (Symbol("Audited"), "compiler"):
            raise AssertionError(str(report)[:180])
        for (kind, packet, expected), receipt in zip(checks, report[2], strict=True):
            if receipt[2] != Symbol(expected):
                raise AssertionError((kind, expected, receipt, packet))
        live = ('(case (aff:reviewed host:equation-plan "compiler" &m 3) '
                '(((Reviewed $id $hash $p) (aff:apply $p 12)) ($bad $bad)))')
        # Last program: x+1 at depth zero; adds two at each later depth.
        if e.eval(live).to_python() != [28]:
            raise AssertionError("reviewed method did not run")
        # A fresh declaration in a different module with a different
        # plan. The execution counter belongs to the old handle.
        example = Path(__file__).resolve().parents[2] / "examples/relay/revised_recursion.metta"
        returned = e.run(example.read_text()).to_python()
        expected = [(), (), (), (), (), 7, Symbol("different"), Symbol("SameNumbers"), 15,
                    (Symbol("Executions"), 2, 0, 0, Symbol("native"))]
        if returned != expected:
            raise AssertionError((expected, returned))
        keep = '(aff:reuse host:equation-plan "compiler" &a &b 3 &p)'
        # An erroneous edit must not be justified by the old method,
        # even though its value at the fixed input agrees for depth 0.
        edited = doc("$x", "(rec.mix $k $x)", False)
        if e.run(f"!(bind! &c (eqs:install (quote {edited})))").to_python() != [()]:
            raise AssertionError("new source not installed")
        denied = e.eval(keep.replace("&b ", "&c ")).to_python()[0]
        if (denied[0] != Symbol("NotReviewed") or denied[1][0] != Symbol("Audited")
                or denied[1][2][0][2] != Symbol("Rejected")):
            raise AssertionError(denied)
        host.withdraw()
        for request in (live, keep):
            if e.eval(request).to_python() != [(Symbol("NotReviewed"), Symbol("Unavailable"))]:
                raise AssertionError("stale authorization")
    print("PASS:", results, "comparisons;", dict(Counter(tag for tag,_,_ in checks)),
          len(candidates), "adaptive traces; live service and withdrawal")


if __name__ == "__main__":
    main()
