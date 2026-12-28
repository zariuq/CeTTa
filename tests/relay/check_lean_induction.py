#!/usr/bin/env python3
"""Compare typed family readouts with independent structural replay in Lean."""
import argparse
from collections import Counter
from pathlib import Path

from cetta import Engine, Symbol
from cetta.conversion import Induction

ROOT = Path(__file__).resolve().parents[2]


def articles():
    fixtures = {
        "inquiry.metta": ("Nat", "Inquiry", "Rose", "Level"),
        "forest.metta": ("Forest",),
        "vectors": ("vectors::Vec", "vectors::End"),
        "lists": ("lists::List",),
        "stream": ("stream::Stream",),
        "effects": ("effects::Program",),
        "course": ("course::AtMost",),
    }
    for source, names in fixtures.items():
        with Engine(language="relay") as e:
            if source.endswith(".metta"):
                e.load(ROOT / "examples" / "relay" / source)
            else:
                e.import_(source)
            for name in names:
                packet = e.eval(f"(type:induction {name})").to_python()[0]
                if packet[:2] != (Symbol("Induction"), Symbol(name)):
                    raise AssertionError((name, packet))
                yield packet


def alterations(packet):
    head, name, (decl, params, kind, (ctors, *rows)) = packet

    def change(new):
        return head, name, (decl, params, kind, (ctors, *new))

    yield "name", change([*rows, rows[0]]), "Rejected"
    yield "self", (head, name, (decl, params, name, (ctors, *rows))), "Rejected"
    for i, (constructor, body, positions) in enumerate(rows):
        if not i:
            yield "escape", change([(constructor, (Symbol("idx"), 0), positions),
                                    *rows[1:]]), "Outside"
        for k, shape in enumerate(positions[1:], 1):
            replacement = Symbol("Data") if shape != Symbol("Data") else Symbol("Child")
            new = positions[:k] + (replacement,) + positions[k+1:]
            yield f"path{i}.{k}", change([*rows[:i], (constructor, body, new), *rows[i+1:]]), "Rejected"


def pair_projection(packet):
    if packet == Symbol("Fst"):
        return Symbol("Snd")
    if isinstance(packet, tuple):
        return tuple(pair_projection(x) for x in packet)
    return packet


def panel():
    with Engine(language="relay") as e:
        packet, value, good, bad = e.load(ROOT / "examples/relay/indexed_panel.metta").to_python()
        if packet[:2] != (Symbol("Induction"), Symbol("Panel")):
            raise AssertionError(packet)
        one = (Symbol("succ"), Symbol("zero"))
        if value[1][-2:] != (Symbol("zero"), one) or good[1][-2:] != (one, one):
            raise AssertionError((value, good))
        if bad[:2] != (Symbol("Rejected"), Symbol("type-mismatch")):
            raise AssertionError(bad)
        return packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--material", action="store_true")
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_induction.lean"]
    authority = "material" if args.material else "structural"
    if args.material:
        command = [*command, "--material"]
    checks, escapes = [], []
    with Engine(language="relay") as e:
        e.import_("occurs")
        occurrence, = e.eval("(type:induction occurs::Occurs)").to_python()
    for packet in [*articles(), panel(), occurrence]:
        checks.append(("original", packet, "Established"))
        if packet[1] == Symbol("stream::Stream"):
            op, key, (d, n, (pi, small, _), cs) = packet
            other = op, key, (d, n, (pi, small, small), cs)
            checks.append(("lowered-sort", other, "Outside" if args.material else "Established"))
        if packet[1] == Symbol("effects::Program"):
            op, key, (d, n, kind, (cs, *ctors)) = packet
            ask, body, positions = ctors[-1]
            if ask != Symbol("effects::AskFor"):
                raise AssertionError(("expected AskFor constructor", ask))
            # Substitute the result type A for Q in the request slot.
            # The binder typing R q no longer has the right argument.
            pi, domain_q, (_, domain_r, (_, domain_a, (_, q, k))) = body
            if q != (Symbol("idx"), 2):
                raise AssertionError(("unexpected request binder", q))
            altered = (pi, domain_q, (pi, domain_r, (pi, domain_a, (pi, (Symbol("idx"), 0), k))))
            ctors[-1] = (ask, altered, positions)
            other = op, key, (d, n, kind, (cs, *ctors))
            checks.append(("wrong-reply", other, "Outside" if args.material else "Established"))
        if packet[1] == Symbol("Level"):
            # Snd refers to the child, not to the field holding the index.
            # The structural path check alone cannot tell the difference.
            other = pair_projection(packet)
            if packet == other:
                raise AssertionError("child-index control did not change the packet")
            checks.append(("child-index", other, "Outside" if args.material else "Established"))
        for item in alterations(packet):
            if item[0] == "escape":
                escapes.append(item[1])
            else:
                checks.append(item)
    with Engine(language="relay") as e:
        reader = Induction(e, command, authority, cwd=args.lean_project, timeout=180)
        result = reader.verify(e, [case for _, case, _ in checks]).to_python()[0]
        if result[:2] != (Symbol("Audited"), authority) or len(result[2]) != len(checks):
            raise AssertionError(str(result)[-250:])
        counts = Counter()
        for (change, packet, expected), receipt in zip(checks, result[2]):
            if receipt[-1] != Symbol(expected):
                raise AssertionError((change, expected, receipt, packet))
            counts[expected] += 1
        initial = reader.invocations
        for article in escapes:
            result = reader.verify(e, [article]).to_python()[0]
            if result[-1] != Symbol("IllScopedTerm") or reader.invocations != initial:
                raise AssertionError(("escape", str(result)[-250:]))
            counts["IllScopedTerm"] += 1
        e.import_("vectors")
        vec = e.eval(f'(conversion:induction host:induction "{authority}" vectors:Vec)').to_python()[0]
        if vec[:2] != (Symbol("Paths"), Symbol("vectors::Vec")) or vec[2][2][0][-1] != Symbol("Established"):
            raise AssertionError(vec)
        print("PASS", authority, "induction articles:", dict(counts), "and live Vec review")


if __name__ == "__main__":
    main()
