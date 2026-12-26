#!/usr/bin/env python3
"""Independent review of the same constructor in three readings."""
import argparse
from hashlib import sha256
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import ConstructorReview

ROOT = Path(__file__).resolve().parents[2]


def get(engine, expression):
    row, = engine.eval(expression).to_python()
    return row


def with_evidence(packet, edit):
    tag, q, (head, labels, (views, claim, evidence, judgment)) = packet
    return tag, q, (head, labels, (views, claim, edit(evidence), judgment))


def as_symbols(tree):
    if isinstance(tree, str):
        return Symbol(tree)
    if isinstance(tree, tuple):
        return tuple(as_symbols(x) for x in tree)
    return tree


def cases(e):
    short = get(e, "(family:packet &down Depth &short &one &first)")
    long = get(e, "(family:packet &up Depth &long &two (family:infer &up Depth &long 60000))")
    common = get(e, "(family:packet &down Depth &term2 &goal2 &record2)")
    cross = get(e, "(family:packet &up Depth &term2 &goal2 &record2)")
    fresh = get(e, "(family:packet &up Depth &term2 &goal2 (family:infer &up Depth &term2 60000))")
    for p in (short, long, common, fresh):
        yield p, "ConstructorChecked"
    # Same final judgment, different method table.
    yield cross, "Unresolved"
    yield get(e, "(family:packet &down Depth &long &two &first)"), "Unresolved"
    yield with_evidence(short, lambda r: (*r[:-1], r[-1][:-1])), "Unresolved"
    yield with_evidence(short, lambda r: (*r[:3], r[3][:-1], r[4])), "Unresolved"
    yield with_evidence(short, lambda r: (*r[:2], as_symbols(r[2]), *r[3:])), "Unresolved"
    yield with_evidence(short, lambda r: (*r[:3], *long[2][2][2][3:])), "Unresolved"
    yield get(e, "(family:packet &down Depth &short &one (family:infer &down Depth &short 0))"), "Unresolved"


def opening_checks(command, project):
    with Engine(language="relay") as e:
        reader = ConstructorReview(e, command, "family", cwd=project, timeout=600)
        e.load(ROOT / "examples/relay/one_layer.metta")
        packets = list(e.load(ROOT / "tests/relay/layer_cases.metta").to_python())
        if len(packets) != 3:
            raise AssertionError(("constructor packet count", len(packets)))
        expected = ["LayerChecked"] * len(packets)
        for tag, level, request, (opened, x, value, claim, proof) in tuple(packets):
            nt = request[-1]
            identity = Symbol("Lam"), nt, (Symbol("idx"), 0)
            converted = Symbol("App"), identity, value
            packets.append((tag, level, request, (opened, x, converted, claim, proof)))
            expected.append("DifferentResidual")
        tag, level, request, (opened, x, value, claim, proof) = packets[0]
        packets.append((tag, level, request, (opened, x, value, claim, (*proof[:-1], ()))))
        expected.append("Unresolved")
        packets.append((tag, level, request, (opened, x, value, packets[1][3][3], proof)))
        expected.append("Unresolved")
        budget = Symbol("Budget"), 512, 4096, 4096
        if reader._accept((Symbol("Opening"), budget, packets[0]), "ConstructorChecked"):
            raise AssertionError("a membership review did not check a reduction")
        result, = e.call("induction:submit", reader.handle, "family", budget, tuple(packets)).to_python()
        if (not isinstance(result, tuple) or len(result) != 3
                or result[:2] != (Symbol("Audited"), "family")
                or [row[-1] for row in result[2]] != list(map(Symbol, expected))):
            raise AssertionError(str(result)[:800])
        print("PASS one-layer review:", len(expected), "readings, convertible residuals and controls")


def catalogue_checks(command, project):
    with Engine(language="relay") as e:
        reader = ConstructorReview(e, command, "family", cwd=project, timeout=600)
        e.load(ROOT / "examples/relay/occurrences.metta")
        packets = [p for p in e.load(ROOT / "tests/relay/occurrence_cases.metta").to_python()
                   if p != ()]
        left, right, head, last, kept, gap, enlarged, vector, listed = packets
        budget = Symbol("Budget"), 512, 4096, 4096

        def at(index, packet):
            return Symbol("AtPosition"), index, packet

        def catalogue(packet):
            return Symbol("ForCatalogue"), packet

        count = 0

        def check(*cases):
            nonlocal count
            rows, expected = zip(*cases)
            result, = e.call("family:submit", reader.handle, "family", budget, rows).to_python()
            if (not isinstance(result, tuple) or len(result) != 3
                    or result[:2] != (Symbol("Audited"), "family")
                    or len(result[2]) != len(rows)):
                raise AssertionError(str(result)[:300])
            for i, (row, want, request) in enumerate(zip(result[2], expected, rows)):
                if request[0] == Symbol("ForCatalogue"):
                    article = (Symbol("Catalogue"), budget, *request[1][1:])
                else:
                    article = (Symbol("Occurrence"), budget, request[1], *request[2][1:])
                wire = reader._line(article)
                if row != (Symbol("Receipt"), sha256(wire.encode("ascii")).hexdigest(), Symbol(want)):
                    raise AssertionError((count + i, row, want))
            count += len(rows)

        # A caller cannot present a generic typing receipt as a material result.
        generic = Symbol("Catalogue"), budget, *left[1:]
        address = Symbol("Occurrence"), budget, 0, *left[1:]
        if (reader._accept(generic, "OccurrenceChecked") or reader._accept(address, "CatalogueChecked")
                or reader._accept(generic, "ConstructorChecked")):
            raise AssertionError("different questions need different receipts")
        check((at(0, left), "OccurrenceChecked"), (at(1, right), "OccurrenceChecked"),
              (at(1, left), "Unresolved"), (at(0, right), "Unresolved"))
        check((at(0, head), "OccurrenceChecked"), (at(1, last), "OccurrenceChecked"),
              (at(0, kept), "OccurrenceChecked"))
        check((catalogue(gap), "CatalogueChecked"), (catalogue(enlarged), "CatalogueChecked"),
              (at(0, gap), "Unresolved"), (at(0, enlarged), "Unresolved"))
        changed = *enlarged[:2], left[2]
        check((catalogue(vector), "CatalogueChecked"), (catalogue(listed), "CatalogueChecked"),
              (catalogue(changed), "Unresolved"),
              (at(0, with_evidence(left, lambda r: (*r[:-1], ()))), "Unresolved"))
        print("PASS catalogue review:", count, "named typings, material positions and controls")


def shared_checks(command, project):
    with Engine(language="relay") as e:
        reader = ConstructorReview(e, command, "family", cwd=project, timeout=600)
        e.load(ROOT / "examples/relay/occurrences.metta")
        packet = get(e, """(let* (((Has $p $t) (hop:claim &before &gone))
                 ($reading (family:shared &s Occurs $p $t 60000)))
                  (family:packet &s Occurs $p $t $reading))""")
        _, _, (_, _, (_, _, (_, _, _, graph, (_, terms, root, instances)), _)) = packet
        # The two number spaces are local. Changing only the table in
        # which assignment positions are read is not a relabelling.
        def shifted(ev):
            return (*ev[:-1], (Symbol("Shared"), graph[1], root, instances))

        def unused(ev):
            return (*ev[:-1], (Symbol("Shared"), (*terms, "Nat"), root, instances))

        def forward(ev):
            table = (terms[0], (Symbol("lam"), 1), *terms[2:])
            return (*ev[:-1], (Symbol("Shared"), table, root, instances))

        def changed(ev):
            conclusion = (*root[:2], root[3], *root[3:])
            return (*ev[:-1], (Symbol("Shared"), terms, conclusion, instances))

        def cite(ev):
            before, last = graph[:-1], graph[-1]
            return (*ev[:3], (*before, (*last[:4], (Symbol("parents"),), *last[5:])), ev[-1])

        def review(nodes, packets, expected):
            rows = tuple((Symbol("AtPosition"), 1, p) for p in packets)
            budget = Symbol("Budget"), 512, 4096, 4096, nodes
            result, = e.call("family:submit", reader.handle, "family", budget, rows).to_python()
            if (not isinstance(result, tuple) or len(result) != 3
                    or result[:2] != (Symbol("Audited"), "family")
                    or [r[-1] for r in result[2]] != list(map(Symbol, expected))):
                raise AssertionError(str(result)[:800])

        controls = [with_evidence(packet, edit) for edit in (shifted, unused, forward, changed, cite)]
        conventional = get(e, """(let (Has $p $t) (hop:claim &before &gone)
                                  (family:compare &s Occurs $p $t 60000))""")
        _, _, (_, _, (_, _, _, tree, marks), _) = conventional

        def size(x):
            return 1 + sum(map(size, x)) if isinstance(x, tuple) else 1

        # A boundary computed from the ordinary article, not the table.
        needed = size(tree) + size(tree[-1][1]) + size(marks)
        review(needed - 1, [packet], ["ExposureLimit"])
        review(needed, [packet, *controls], ["OccurrenceChecked", *(["Unresolved"] * len(controls))])
        print("PASS shared review: position, exposure, table scope, root and premise controls")


def sketch_checks(command, project):
    with Engine(language="relay") as e:
        reader = ConstructorReview(e, command, "family", cwd=project, timeout=600)
        e.load(ROOT / "examples/relay/sketches.metta")
        e.import_("family")
        packet = get(e, "(let $p &packet $p)")
        first = get(e, "(sketch:packet &m &target (quote (By first-at)) 60000)")
        # Same target, different constructor spine. Swapping the two
        # complete proofs, not just the conclusion, must be observable.
        changed = *packet[:2], first[2]
        budget = Symbol("Budget"), 512, 4096, 4096, 100000
        replies = tuple((Symbol("AtPosition"), i, p)
                        for i, p in ((0, first), (1, packet), (0, packet), (1, changed)))
        result, = e.call("family:submit", reader.handle, "family", budget, replies).to_python()
        expected = ["OccurrenceChecked", "OccurrenceChecked", "Unresolved", "Unresolved"]
        if (not isinstance(result, tuple) or len(result) != 3
                or result[:2] != (Symbol("Audited"), "family")
                or [r[-1] for r in result[2]] != list(map(Symbol, expected))):
            raise AssertionError(str(result)[:800])
        print("PASS sketch review: distinct readings of one type, their positions and a swapped proof")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--lean-command", nargs=argparse.REMAINDER)
    runner.add_argument("--checker", type=Path, help="compiled relayTheoryCheck executable")
    args = parser.parse_args()
    command = ([str(args.checker.resolve(strict=True))] if args.checker else
               (args.lean_command or ["lake", "env", "lean"]) +
               ["--run", "scripts/CheckRelayTheories.lean"])
    command.extend([str(ROOT), "--review-families"])
    with Engine(language="relay") as e:
        reader = ConstructorReview(e, command, "family", cwd=args.lean_project, timeout=600)
        e.load(ROOT / "examples/relay/halving_revision.metta")
        packets, expected = zip(*cases(e))
        budget = Symbol("Budget"), 512, 4096, 4096

        def submit():
            result, = e.call("family:submit", reader.handle, "family", budget, packets).to_python()
            return result

        result = submit()
        if (not isinstance(result, tuple) or len(result) != 3
                or result[:2] != (Symbol("Audited"), "family") or len(result[2]) != len(expected)):
            raise AssertionError(str(result)[:200])
        for i, (row, want, packed) in enumerate(zip(result[2], expected, packets)):
            wire = reader._line((Symbol("Constructor"), budget, *packed[1:]))
            if row != (Symbol("Receipt"), sha256(wire.encode("ascii")).hexdigest(), Symbol(want)):
                raise AssertionError((i, row, want))
        reader.withdraw()
        if submit() != Symbol("Unavailable") or reader.invocations != 1:
            raise AssertionError("withdrawing the host must stop review")
        print("PASS named constructor review:", len(expected), "readings, receipt identity and withdrawal")
    opening_checks(command, args.lean_project)
    catalogue_checks(command, args.lean_project)
    shared_checks(command, args.lean_project)
    sketch_checks(command, args.lean_project)


if __name__ == "__main__":
    main()
