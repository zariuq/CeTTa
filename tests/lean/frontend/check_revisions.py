"""Recheck imported declarations after editing the meaning of a dependency.

Each provider and client is compiled from ordinary source. Only Basis
is rebuilt after an edit. The proof in Seal then concerns its earlier
dependency, even though its statement still has the same spelling.
"""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from check_objects import REPORT, environment

BASIS = r"""module

public def Ordered.{u,v} := Type u × Type v
public def LargeNat : Nat := 184467440737095516160000000123
public def Word : String := "prefix\x00x"
public def Field : Nat := ((3, 7) : Nat × Nat).1

public inductive Compass where
  | north
  | south

mutual
  public inductive Oak where
    | first : Oak
    | last : Oak
    | next : Acorn → Oak
  public inductive Acorn where
    | seed : Oak → Acorn
end

public inductive Tree where
  | leaf
  | fork : List Tree → Tree
"""

EDITS = (
    ("Ordered.{u,v}", "Ordered.{v,u}"),
    ("000000123", "000000124"),
    (r'prefix\x00x', r'prefix\x00y'),
    ("Nat × Nat).1", "Nat × Nat).2"),
    ("| north\n  | south", "| south\n  | north"),
    ("| first : Oak\n    | last : Oak", "| last : Oak\n    | first : Oak"),
    ("| leaf\n  | fork : List Tree → Tree", "| fork : List Tree → Tree\n  | leaf"),
)

# The first expression of each row is hidden behind a public definition.
# None of the consumers need access to Basis.
CLAIMS = (
    ("levels", "Type 2", "Ordered.{0,1}", "(Type × Type 1)"),
    ("large", "Nat", "LargeNat", "184467440737095516160000000123"),
    ("word", "String", "Word", r'"prefix\x00x"'),
    ("field", "Nat", "Field", "3"),
    ("tag", "Bool", "Compass.rec (motive := fun _ => Bool) true false Compass.north", "true"),
    ("mutualTag", "Bool", "match Oak.first with | .first => true | .last => false | .next _ => false", "true"),
    ("nestedTag", "Bool", "match Tree.leaf with | .leaf => true | .fork _ => false", "true"),
)


def sources(edits):
    basis = BASIS
    for old, new in edits:
        if basis.count(old) != 1:
            raise ValueError(f"edit {old!r} no longer selects a unique declaration")
        basis = basis.replace(old, new)
    seal = "module\nimport all Basis\nset_option Elab.async false\n"
    user = "module\npublic import Seal\nset_option Elab.async false\n"
    for name, ty, value, target in CLAIMS:
        # A direct use of a recursor is checked by the kernel but has
        # no executable implementation in these editions.
        modifier = "noncomputable " if name == "tag" else ""
        seal += f"public {modifier}def result_{name} : {ty} := {value}\n"
        equation = f"result_{name} = {target}"
        seal += f"public theorem proved_{name} : {equation} := by rfl\n"
        user += f"public theorem use_{name} : {equation} := proved_{name}\n"
    return {"Basis": basis, "Seal": seal, "User": user}


def compile_file(tool, root, module, source, *, record=None, failures=()):
    env = environment(tool)
    env.update(LEAN_PATH=str(root), CETTA_KERNEL_RECORD=str(record) if record is not None else "")
    name = module + ".lean"
    (root / name).write_text(source)
    opts = ["-o", module + ".olean"] if module != "User" else []
    result = subprocess.run([tool / "bin/lean", "-j1", *opts, name], cwd=root, env=env,
                            stdin=subprocess.DEVNULL, capture_output=True, text=True)
    text = result.stdout + result.stderr
    reports = REPORT.findall(text)
    library = re.findall(r"library checked (\d+), from the record (\d+), malformed (\d+)", text)
    if (result.returncode != int(bool(failures)) or len(reports) != 1 or len(library) != 1 or
            any(s in text for s in ("PANIC", "uncaught exception", "declaration uses 'sorry'"))):
        raise SystemExit(f"FAIL {name} unexpected file result\n{text}")
    asked, yes, refused, left, _, ours, stock, limit, _, _ = map(int, reports[0])
    checked, used, malformed = map(int, library[0])
    # The reference kernel trusts the importing environment. Only CeTTa
    # reports a refusal for a stale dependency. A generated matcher can
    # also occur in the recovery declaration added to continue elaboration.
    # Count distinct source errors and account separately for each request.
    sites = re.findall(r"^User\.lean:(\d+):\d+: error: \(kernel\) refused: .*?, in (.+)$", text, re.M)
    if (not asked or asked != yes + refused or left or stock or limit or malformed
            or refused != ours or refused != text.count("DISAGREEMENT [")
            or len(sites) != len(failures) or text.count(": error") != len(failures)):
        raise SystemExit(f"FAIL {name} expected refusals {failures}\n{text}")
    for row, bad in enumerate(failures, 4):
        if not any(n == str(row) and (what == f"proved_{bad}" or f".result_{bad}.match_" in what)
                   for n, what in sites):
            raise SystemExit(f"FAIL missing refusal at use_{bad}\n{text}")
    return checked, used


def check_edits(tool, root):
    root.mkdir()
    original = sources(())
    for name in ("Basis", "Seal"):
        compile_file(tool, root, name, original[name])
    record = root / "checked"
    user = original["User"]
    first = compile_file(tool, root, "User", user, record=record)
    second = compile_file(tool, root, "User", user, record=record)
    # Even the first process can reuse a statement it just checked
    # under another name. The second needs no new library checks.
    if not first[0] or second[0] or not second[1]:
        raise SystemExit(f"FAIL expected cold and warm library, received {first}, {second}")
    compile_file(tool, root, "Basis", sources(EDITS)["Basis"])
    failed = [row[0] for row in CLAIMS]
    compile_file(tool, root, "User", user, failures=failed)
    compile_file(tool, root, "User", user, record=record, failures=failed)
    compile_file(tool, root, "Basis", original["Basis"])
    compile_file(tool, root, "User", user, record=record)
    print(f"PASS {len(failed)} dependency edits, cold and warm refusals and restoration")


def check_assumptions(tool, root):
    """An extra assumption can occur only in a proof's hidden witness."""
    root.mkdir()
    provider = """module
public inductive Pick where
  | left
  | right
public structure Envelope where
  payload : Pick
axiom selected : Pick
noncomputable def computed : Pick := selected
noncomputable opaque chosen : Pick := selected
noncomputable def stored : Envelope := ⟨selected⟩
"""
    examples = {"plain": "Pick.left", "proof": "selected", "definition": "computed",
                "opaque": "chosen", "projection": "stored.payload"}
    for label, witness in examples.items():
        provider += f"public theorem pick_{label} : ∃ v : Pick, v = v := ⟨{witness}, rfl⟩\n"
    compile_file(tool, root, "Basis", provider)
    for label in examples:
        # A previous proof of this same proposition would suffice. Use
        # independent records to isolate the support of each proof.
        record = root / ("only_" + label)
        source = ("module\npublic import Basis\n"
                  f"public theorem use_{label} : ∃ v : Pick, v = v := pick_{label}\n")
        first = compile_file(tool, root, "User", source, record=record)
        again = compile_file(tool, root, "User", source, record=record)
        if not first[0] or not again[1] or bool(again[0]) != (label != "plain"):
            raise SystemExit(f"FAIL support of {label}: first {first}, again {again}")
    print("PASS one independent proof and four witnesses resting on a local assumption")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("toolchain", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check_edits(args.toolchain.resolve(), Path(tmp).resolve() / "revision")
        check_assumptions(args.toolchain.resolve(), Path(tmp).resolve() / "assumptions")


if __name__ == "__main__":
    main()
