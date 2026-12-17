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
        "relay_vectors": ("Vec", "End"),
        "relay_lists": ("List",),
        "relay_stream": ("Stream",),
        "relay_effects": ("Program",),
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-project", required=True, type=Path)
    parser.add_argument("--lean-command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.lean_command or ["lake", "env", "lean", "--run", "scripts/relay_induction.lean"]
    checks, escapes = [], []
    for packet in articles():
        checks.append(("original", packet, "Established"))
        for item in alterations(packet):
            if item[0] == "escape":
                escapes.append(item[1])
            else:
                checks.append(item)
    with Engine(language="relay") as e:
        reader = Induction(e, command, "structural", cwd=args.lean_project, timeout=180)
        result = reader.verify(e, [case for _, case, _ in checks]).to_python()[0]
        if result[:2] != (Symbol("Audited"), "structural") or len(result[2]) != len(checks):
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
        e.import_("relay_vectors")
        vec = e.eval('(conv:induction host:induction "structural" Vec)').to_python()[0]
        if vec[:2] != (Symbol("Paths"), Symbol("Vec")) or vec[2][2][0][-1] != Symbol("Established"):
            raise AssertionError(vec)
        print("PASS induction paths:", dict(counts), "and live Vec review")


if __name__ == "__main__":
    main()
