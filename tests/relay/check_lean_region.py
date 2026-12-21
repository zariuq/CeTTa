"""Cross-check real register plans and scoped equations, never submit native code."""
import argparse
from hashlib import sha256
from pathlib import Path
from random import Random

from cetta import Engine, Symbol as S
from cetta.conversion import IntegerRegion

EXAMPLE = Path(__file__).resolve().parents[2] / "examples/relay/region_review.metta"


def replace(node, path, value):
    if not path:
        return value
    i, *rest = path
    return (*node[:i], replace(node[i], rest, value), *node[i+1:])


def generated(e):
    rng = Random(2471)
    for i in range(24):
        k, offset = rng.randrange(2, 35), rng.randrange(-8, 8)
        sign = ["<", "<=", ">", ">=", "=="][i % 5]
        src = f"(fn x (if ({sign} x {i}) (- (* x {k}) {offset}) (+ {i} x)))"
        plan, = e.eval(f"(method:plan (method:prepare {src}))").to_python()
        fn, = e.eval(src).to_python()
        packet = S("IntegerRegion"), (S("ScopedRecords"),), fn, plan
        yield packet, "Established"
        # Alter the source rather than relying on any particular allocation.
        yield replace(packet, [2, 1, 1, 2], i+1), "Rejected"
        yield replace(packet, [3, 2, 3, 1], 0), "Outside"


def packets(e, original):
    yield original, "Established"
    _, rows, _, plan = original
    yield replace(original, [2, 1, 2], 1), "Rejected"
    yield replace(original, [3, 3, 3, 1], 5), "Outside"
    yield replace(original, [3, 3, 7, 1], S("Absent")), "Outside"
    yield replace(original, [3, 1], plan[1][:-1]), "Outside"
    yield replace(original, [1], (*rows, rows[1])), "Outside"
    yield replace(original, [1, 2, 2, 1, 1, 1, 1], (S("idx"), 0)), "Outside"
    # An unselected branch cannot silently acquire a new literal.
    yield replace(original, [3, 4, 3, 4], 4), "Rejected"
    # Renumber a local consistently; block-relative registers start fresh.
    moved = replace(original, [3, 4, 3, 1], 56)
    yield replace(moved, [3, 4, 4, 1, 1], 56), "Established"
    # This still decodes: the old register fails the definition-use check.
    yield moved, "Rejected"
    make = "(method:prepare (App (fn y (fn x (- x y))) -12))"
    cap, = e.eval(f"(method:source {make})").to_python()
    code, = e.eval(f"(method:plan {make})").to_python()
    closure = S("IntegerRegion"), (S("ScopedRecords"),), cap, code
    yield closure, "Established"
    yield replace(closure, [2, 1, 1], -9), "Rejected"
    yield from generated(e)


def orbits(e):
    e.import_("relay_orbit")
    for start in range(3):
        for factor in (1, 2, 3, 5):
            name = f"&orbit{start}x{factor}"
            fn = f"(fn x (+ (* x {factor}) 2))"
            e.run(f"!(bind! {name} (method:prepare {fn}))")
            item, = e.eval(f"(orbit:article {fn} {name} {start} (orbit:find {fn} {start} 1))").to_python()
            yield item, "Established"
            yield replace(item, [2], start + 1), "Rejected"
            yield replace(item, [3, 4], factor + 1), "Rejected"
            yield replace(item, [1, 3, 2, 3, 4], factor + 1), "Rejected"
    e.run("!(bind! &even (method:prepare (fn x (if (== x 5) 0 (+ x 2)))))")
    even, = e.eval("(orbit:article (method:source &even) &even 0 (Orbit () 0 2 1))").to_python()
    yield even, "Established"
    # Change the guard in BOTH source and plan. They still agree on the
    # program, but the proposed orbit now crosses a reset at six.
    changed = replace(even, [1, 2, 1, 1, 2], 6)
    yield replace(changed, [1, 3, 2, 3, 4], 6), "Rejected"


def indices(e):
    demo = e.load(EXAMPLE.parent / "checked_index.metta").to_python()
    if demo[-4:] != [(0, 1, 1, 0), S("Outside"), S("Established"), S("Rejected")]:
        raise AssertionError(demo)
    for size in (0, 1, 2, 7, 3**9, 2**31-1, 2**31, 2**32-1, 2**32, 2**48, 2**63-1):
        fn = f"(fn i (if (< i 0) 0 (if (< i {size}) 1 0)))"
        item, = e.eval(f"""(IndexLowering
           (IntegerRegion (ScopedRecords) {fn} (method:plan (method:prepare {fn})))
           (index:lower {fn}))""").to_python()
        yield item, "Established"
        # Successful arithmetic doesn't license a different signedness,
        # result port, width or bound. A consistent register move does work.
        yield replace(item, [2, 3, 1, 1, 1], S("CondSlt")), "Rejected"
        yield replace(item, [2, 3, 1, 1, 2], S("TyU32Z")), "Rejected"
        yield replace(item, [2, 3, 1, 1, 5, 1], size+1), "Rejected"
        moved = replace(item, [2, 3, 1, 1, 3], 5)
        yield moved, "Rejected"
        yield replace(moved, [2, 3, 2, 2], 5), "Established"
        yield replace(item, [2, 3, 2, 1], 0), "Rejected"
        yield replace(item, [2, 3, 2, 2], 12), "Outside"
        yield replace(item, [1, 3, 2, 3, 4], 1), "Rejected"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_integer_region.lean"]
    with Engine(language="relay") as e:
        host = IntegerRegion(e, command, "integer", cwd=args.lean_project, timeout=180)
        observed = e.run(EXAMPLE.read_text()).to_python()
        values = [x for x in observed if x != ()]
        expected = [S("matches"), S("Established"), 270, S("Rejected"), False, 350, S("Established")]
        if values != expected:
            raise AssertionError(values)
        article, = e.eval("&article").to_python()
        cases = list(packets(e, article)) + list(orbits(e)) + list(indices(e))
        audited, = host.verify(e, [a for a, _ in cases]).to_python()
        if audited[:2] != (S("Audited"), host.authority):
            raise AssertionError(audited)
        for i, ((a, expected), receipt) in enumerate(zip(cases, audited[2], strict=True)):
            key = sha256(host._line(a).encode("ascii")).hexdigest()
            if receipt != (S("Receipt"), key, S(expected)):
                raise AssertionError((i, a, receipt, expected))
        host.withdraw()
        if e.eval("(review &article)").to_python() != [S("Unavailable")]:
            raise AssertionError("an absent service is not a verdict")
        print(f"PASS: {len(cases)} independent region, orbit and assembly readings, live edit and withdrawal")


if __name__ == "__main__":
    main()
