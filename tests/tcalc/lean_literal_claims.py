"""Load the independent NatOp input data and express it as typed source declarations."""

import json
import subprocess


def expression(tree):
    head, *args = tree
    if head == "const":
        return ".".join(args[0])
    if head == "var":
        return "x" + str(args[0])
    if head == "nat":
        return str(args[0])
    if head in ("app", "pi"):
        sep = " " if head == "app" else " → "
        return "(" + sep.join(map(expression, args)) + ")"
    raise ValueError(tree)


def statements(package, requested):
    source = package.parents[1] / "metta/gslt/examples/LeanLiteralClaims.json"
    subprocess.run(["lake", "env", "lean", "--run", "scripts/ExportLeanLiteralClaims.lean", "--check"],
                   cwd=package, check=True)
    data = json.loads(source.read_text())
    assert data["source"] == "Mettapedia.Languages.Lean.Spec.NatLitArith.NatOp.claims"
    operations = {op["constant"][1]: op for op in data["operations"]}
    chosen = set(requested or operations)
    if chosen - operations.keys():
        raise ValueError(f"unknown operations {chosen - operations.keys()}")
    for name in sorted(chosen):
        op = operations[name]
        for i, premise in enumerate(op["claims"]):
            context = " ".join(f"(x{j} : {expression(t)})" for j, t in reversed(list(enumerate(premise["context"]))))
            ty = expression(premise["type"])
            a, b = expression(premise["left"]), expression(premise["right"])
            yield f"theorem {name}Claim{i} {context} : ({a} : {ty}) = {b} := rfl"
        examples = [(2, 2, op["sample"])]
        if name == "add":
            examples.append((21, 34, ["nat", 55]))
        if name == "mul":
            examples += [(2, 21, ["nat", 42]), (3, 4, ["nat", 12])]
        for a, b, answer in examples:
            arg = f"((fun x : Nat => x) {a})"
            yield f"theorem {name}Hidden{a}by{b} : Nat.{name} {arg} {b} = {expression(answer)} := rfl"
