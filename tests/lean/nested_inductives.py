"""Cross-check nested declarations and actual recursor uses on fresh exports."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess

from lean_test_support import require


# Each exported theorem reduces at least one recursor. Each group is a
# separate environment, with no imported axioms or cached family templates.
CASES = (
    ("Rose", "NestedRose", ("empty", "firstLeaf"), 1),
    ("Mutual", "NestedRoseControls", ("Mutual.even", "Mutual.odd"), 2),
    ("Composed", "NestedRoseControls", ("Composed.innerList",), 4),
    ("Uniform", "NestedRoseControls", ("Uniform.firstLeaf",), 1),
)


def nested(rows):
    (block,) = (r["inductive"] for r in rows if "inductive" in r
                and r["inductive"]["types"][0]["numNested"])
    return block


def examples(project, work, tools):
    out = work / "Mettapedia/Validation/Lean"
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(work))
    for module in dict.fromkeys(case[1] for case in CASES):
        source = Path("Mettapedia/Validation/Lean") / (module + ".lean")
        subprocess.run([tools / "lean", "-o", out / (module + ".olean"), source],
                       cwd=project, check=True)
    for label, module, roots, copies in CASES:
        name = "Mettapedia.Validation.Lean." + module
        cmd = [tools / "leanexport", name, "--", *(name + "." + r for r in roots)]
        data = subprocess.check_output(cmd, cwd=project, env=env)
        (work / (label + ".ndjson")).write_bytes(data)
        rows = [json.loads(row) for row in data.splitlines()]
        block = nested(rows)
        n = len(block["types"]) + copies
        require(len(block["recs"]) == n and all(r["numMotives"] == n for r in block["recs"]),
                (label, n))
        require(all(t["numNested"] == copies for t in block["types"]), label)
        require(sum("thm" in row for row in rows) == len(roots), label)
        yield label, rows


def permuted(rows):
    # The lists of family and constructor names determine the minor
    # order, independently of the order of the serialized records.
    changed = deepcopy(rows)
    block = nested(changed)
    for key in ("types", "ctors", "recs"):
        block[key].reverse()
    return changed


def rose_controls(rows):

    changed = deepcopy(rows)
    nested(changed)["recs"][0]["numMotives"] += 1
    yield "extra motive", changed, "recursor-motives"

    changed = deepcopy(rows)
    nested(changed)["types"][0]["numNested"] += 1
    yield "incorrect copy count", changed, "recomputed-inductive-metadata"

    changed = deepcopy(rows)
    nested(changed)["recs"].pop()
    yield "missing recursor", changed, "recursor-count"

    changed = deepcopy(rows)
    nested(changed)["recs"][0]["rules"][0]["nfields"] += 1
    yield "incorrect field count", changed, "recursor-rules"

    changed = deepcopy(rows)
    nested(changed)["types"][0]["ctors"].pop()
    yield "unlisted constructor", changed, "unlisted-constructor"

    # The cons branch has two recursive answers, both of type Bool.
    # Return the tail's answer. The empty case must still succeed, and
    # firstLeaf must fail at its proof, after the rose tree was installed.
    changed = deepcopy(rows)
    expr = {r["ie"]: r for r in changed if "ie" in r}
    names = {r["in"]: r["str"]["str"] for r in changed if "str" in r}
    (first,) = (r["lam"] for r in changed
                if "lam" in r and names.get(r["lam"]["name"]) == "first")
    tail = expr[first["body"]]["lam"]
    require(expr[tail["body"]]["bvar"] == 1, "expected the first recursive answer")
    tail["body"] = next(i for i, t in expr.items() if t.get("bvar") == 0)
    yield "tail instead of first", changed, "value-check"


def scope_controls(rows):
    changed = deepcopy(rows)
    block = nested(changed)
    (family,) = block["types"]
    require((family["numParams"], family["numIndices"]) == (1, 0), family)
    family.update(numParams=0, numIndices=1)
    for ctor in block["ctors"]:
        ctor["numParams"] = 0
    yield "local in a container parameter", changed, "nested-local-parameter"

    changed = deepcopy(rows)
    expr = {r["ie"]: r for r in changed if "ie" in r}
    (leaf,) = (c for c in nested(changed)["ctors"] if not c["numFields"])
    binder = expr[leaf["type"]]["forallE"]
    # Replace Tm n with Tm Nat. The uniformity check precedes substitution.
    expr[binder["body"]]["app"]["arg"] = binder["type"]
    yield "nonuniform application", changed, "nonuniform-inductive"
