"""Read the finite operation premises directly from Lean's NatOp.claims."""

import json
from pathlib import Path
import subprocess

from lean_declarations import count, number


def operator(expression):
    """The declared constant whose defining equation is being checked."""
    while expression[0] == "app":
        expression = expression[1]
    if expression[0] != "const":
        raise ValueError(f"expected a constant at the head of {expression}")
    return tuple(expression[1])


class LiteralFamilies:
    def __init__(self, module: Path, requested):
        root = module.parents[3]
        package = root / "lean/mettapedia"
        source = root / "metta/gslt/examples/LeanLiteralClaims.json"
        saved = source.read_bytes()
        subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/ExportLeanLiteralClaims.lean", "--check"],
            cwd=package,
            check=True,
        )
        if saved != source.read_bytes():
            raise ValueError("the literal families changed during the source check")
        data = json.loads(saved)
        assert data["source"] == "Mettapedia.Languages.Lean.Spec.NatLitArith.NatOp.claims"
        items = {f["constant"][1]: f for f in data["operations"]}
        self.requested = list(dict.fromkeys(requested or ["add"]))
        if unknown := set(self.requested).difference(items):
            raise ValueError(f"unknown natural operation {sorted(unknown)}")
        # A family already includes its prerequisites. Preserve their order
        # and share only claims with identical contexts, terms and type.
        self.checks = {}
        self.required = {}
        self.declarations = []
        by_claim = {}
        positions = {}
        for op in self.requested:
            self.required[op] = []
            for claim in items[op]["claims"]:
                key = json.dumps(claim, sort_keys=True)
                if key not in by_claim:
                    namespace, name = owner = operator(claim["left"])
                    assert namespace == "Nat" and name.isidentifier()
                    i = positions.setdefault(owner, 2)
                    label = f"{name}-{i}"
                    by_claim[key] = label
                    self.checks[label] = claim
                    positions[owner] = i + 1
                    if claim["left"][0] == "const":
                        assert claim["left"] == claim["right"]
                        if name not in ("zero", "succ"):
                            self.declarations.append(".".join(owner))
                self.required[op].append(by_claim[key])
        self.operations = [
            items[name] for decl in self.declarations if (name := decl.split(".")[1]) in self.requested
        ]
        assert len(self.operations) == len(self.requested)

    def report(self, directory, *, active=False):
        ready = [op["constant"][1] for op in self.operations] if active else []
        value = {
            "requested": self.requested,
            "declarations": self.declarations,
            "required": self.required,
            "active": ready,
        }
        (directory / "literal-families.json").write_text(json.dumps(value, indent=2) + "\n")


def decode(expression, keys, names):
    """Resolve each symbol against the very same exported environment."""
    tag, *args = expression
    if tag == "const":
        [parts] = args
        key = "kn." + parts[0].lower() + "".join(part[0].upper() + part[1:] for part in parts[1:])
        symbol = keys.get(key)
        if names is not None:
            current = names[tuple(parts)]
            if symbol is not None and current != symbol:
                raise ValueError(f"the exported key for {parts} disagrees with the host")
            symbol = current
        if not symbol or symbol == ("nm.nil",):
            raise ValueError(f"the full chapter environment is required for {parts}")
        return "e.const", symbol, ("lvs.nil",)
    if tag == "var":
        [index] = args
        return "e.bvar", count(index)
    if tag == "nat":
        [n] = args
        return "e.nat", number(n)
    if tag in ("app", "pi"):
        left, right = args
        return "e." + tag, decode(left, keys, names), decode(right, keys, names)
    raise ValueError(f"unsupported claim syntax {tag}")
