"""Compare stock Lean and the authored reader on freshly exported telescopes."""
import json
import os
from pathlib import Path
import subprocess

from lean_test_support import require


MODULE = "Mettapedia.Validation.Lean.InductiveTelescope"
ROOTS = ("readLabel", "readSelected", "readBranch", "readFamily", "signal")


def exports(project, work, tools):
    path = Path(*MODULE.split("."))
    out = work / path.with_suffix(".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([tools / "lean", "-o", out, path.with_suffix(".lean")], cwd=project, check=True)
    env = dict(os.environ, LEAN_PATH=str(work))
    for root in ROOTS:
        cmd = [tools / "leanexport", MODULE, "--", MODULE + "." + root]
        data = subprocess.check_output(cmd, cwd=project, env=env)
        yield root, [json.loads(row) for row in data.splitlines()]


def cases(root, rows):
    """Emit the exact bytes for each observation before making the next change."""
    def sample(label, reason="complete"):
        data = b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in rows)
        return label, data, reason

    names = {r["in"]: r["str"]["str"] for r in rows if "str" in r}
    expr = {r["ie"]: r for r in rows if "ie" in r}

    def head(index):
        while "app" in expr[index]:
            index = expr[index]["app"]["fn"]
        return names[expr[index]["const"]["name"]]

    if root == "signal":
        opaque = rows[-1]["opaque"]
        helper, public = opaque["all"]
        require(names[helper] == "loop" and public == opaque["name"], opaque)
        yield sample("shared opaque metadata")
        opaque["all"][0] = 1 + max(r["in"] for r in rows if "in" in r)
        yield sample("unresolved helper name", "malformed-export")
        opaque["all"][0] = helper
        opaque["value"] = opaque["type"]
        yield sample("ill-typed opaque", "value-check")
        return

    block = next(r["inductive"] for r in reversed(rows) if "inductive" in r)
    (target,) = block["types"]
    require(names[target["name"]] == root.removeprefix("read") and "thm" in rows[-1], root)
    if root == "readFamily":
        (definition,) = (r["def"] for r in rows if "def" in r)
        require(head(expr[target["type"]]["forallE"]["body"]) == "result", target)
        yield sample("computed sort")
        # A family of types still needs its argument. Its unapplied head
        # computes to a lambda, which is not the final sort of a telescope.
        original = target["type"]
        application = expr[original]["forallE"]["body"]
        target["type"] = expr[application]["app"]["fn"]
        yield sample("unapplied family", "type-telescope")
        target["type"] = original
        # Replace fun _ : Bool => Type with fun _ : Bool => Bool. The definition
        # is still well typed. Its application can no longer end a telescope.
        signature = expr[definition["type"]]["forallE"]
        value = expr[definition["value"]]["lam"]
        signature["body"] = value["body"]
        value["body"] = value["type"]
        yield sample("computed non-sort", "type-telescope")
        return
    if root == "readSelected":
        param = expr[target["type"]]["forallE"]
        index = expr[param["body"]]["forallE"]
        require((head(param["type"]), head(index["type"])) == ("outParam", "semiOutParam"), root)
        yield sample("parameter and index")
        return
    if root == "readBranch":
        kids = expr[block["ctors"][1]["type"]]["forallE"]["type"]
        require(head(expr[kids]["forallE"]["type"]) == "optParam", root)
        yield sample("recursive binder")
        return

    (ctor,) = block["ctors"]
    (rec,) = block["recs"]
    dom = expr[ctor["type"]]["forallE"]["type"]
    ann = expr[dom]["app"]
    bool_type = expr[ann["fn"]]["app"]["arg"]
    minor = expr[expr[rec["type"]]["forallE"]["body"]]["forallE"]["type"]
    field = expr[minor]["forallE"]
    require(head(dom) == "optParam" and field["type"] == bool_type != dom, (dom, field))
    yield sample("optional field")
    default = ann["arg"]
    ann["arg"] = bool_type
    yield sample("ill-typed default", "field-sort")
    ann["arg"] = default

    # Put the annotation back in the generated minor and computation rule.
    # This preserves conversion but changes the recursor chosen by Lean.
    rhs = expr[rec["rules"][0]["rhs"]]["lam"]
    minor_rhs = expr[rhs["body"]]["lam"]
    bit = expr[minor_rhs["body"]]["lam"]
    require(minor_rhs["type"] == minor and bit["type"] == bool_type, bit)
    field["type"] = dom
    yield sample("annotation in minor alone", "recursor-rules")
    field["type"], bit["type"] = bool_type, dom
    yield sample("annotation in rule alone", "recursor-rules")
    field["type"] = dom
    yield sample("unconsumed annotation", "recursor-rules")
    field["type"] = bit["type"] = bool_type

    # Change just the actual constructor argument in the theorem.
    (subject,) = (r["app"] for r in rows if "app" in r
                  and expr[r["app"]["fn"]].get("const", {}).get("name") == ctor["name"]
                  and "const" in expr[r["app"]["arg"]])
    require(subject["arg"] != default, subject)
    subject["arg"] = default
    yield sample("wrong bit", "value-check")
