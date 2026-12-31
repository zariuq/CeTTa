"""An equality about Nat.log2 depends on its definition.

Compile the theorem with all its imports present. Then test the result
against the original function and a constant function with the same
name, domain and codomain. Check both versions of the conclusion.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from lean_test_support import ROOT, result
from test_open_names import verify

HERE = Path(__file__).resolve().parent


def export(tools, work, options):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN_", "LAKE_", "ELAN_", "CETTA_KERNEL_"))}
    prefix = tools.parent
    env.update(PATH=str(tools) + os.pathsep + os.defpath, LEAN_SYSROOT=str(prefix),
               LEAN_PATH=str(work) + os.pathsep + str(prefix / "lib/lean"))
    version = subprocess.check_output([tools / "lean", "--short-version"], env=env, text=True).strip()
    if version == "4.36.0":
        directory, module, name = HERE, "Evaluation", "logarithm"
    else:
        directory, module, name = HERE / "computed_kernel", "Arithmetic", "by_halvings"
    subprocess.run([tools / "lean", *options, "-o", work / (module + ".olean"), module + ".lean"],
                   cwd=directory, env=env, check=True, stdin=subprocess.DEVNULL)
    theorem = module + "." + name
    data = subprocess.check_output([tools / "leanexport", module, "--", theorem], env=env, cwd=directory)
    if json.loads(data.splitlines()[0])["meta"]["lean"]["version"] != version:
        raise ValueError(f"{theorem} has different compiler and exporter editions")
    return version, theorem, data


def comparisons(data):
    """Use the last theorem's operands, independent of row numbers."""
    rows = list(map(json.loads, data.splitlines()))
    names = {r["in"]: r["str"] for r in rows if "str" in r}
    exprs = {r["ie"]: r for r in rows if "ie" in r}
    nat, = [i for i, n in names.items() if n == {"pre": 0, "str": "Nat"}]
    op, = [i for i, n in names.items() if n == {"pre": nat, "str": "log2"}]
    definition, = [r["def"] for r in rows if r.get("def", {}).get("name") == op]
    zero = next(i for i, r in exprs.items() if r.get("natVal") == "0")
    final = exprs[rows[-1]["thm"]["type"]]["app"]
    outcome = final["arg"]
    product = exprs[final["fn"]]["app"]
    call = exprs[product["arg"]]["app"]
    if exprs[call["fn"]]["const"]["name"] != op:
        raise ValueError("the left side must be a call to Nat.log2")

    def encode():
        return b"".join(json.dumps(r, separators=(",", ":")).encode() + b"\n" for r in rows)

    yield "original", data, False
    final["arg"] = zero
    yield "wrong-result", encode(), True
    exprs[definition["value"]]["lam"]["body"] = zero
    yield "returns-zero", encode(), False
    final["arg"] = outcome
    yield "name-alone", encode(), True


def exercise(args, tool, work):
    version, theorem, data = export(tool, work, args.lean_arg)
    for label, blob, bad in comparisons(data):
        path = work / (label + ".ndjson")
        path.write_bytes(blob)
        stock = subprocess.run([tool / "leanchecker", "--from-export", path], capture_output=True,
                               text=True, stdin=subprocess.DEVNULL)
        if stock.returncode != int(bad) or (bad and theorem not in stock.stdout + stock.stderr):
            raise ValueError(f"{version} {label} reference: {stock.stdout[:400]} {stock.stderr[:160]}")
        verify(args.native.resolve(), path, 1, blob, bad)
        binary, program = (p.resolve() for p in args.generated)
        p = subprocess.run([binary, "--no-results", "--lang", "petta", "tools/check_lean_export.metta",
                            "--reader", "json", "--compact-input", "--policy", "open", program, path],
                           cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True)
        answer = result(p.returncode, p.stdout, p.stderr)
        n = sum(bool(set(json.loads(row)) & {"def", "thm", "axiom", "inductive", "opaque", "quot"})
                for row in blob.splitlines())
        if (p.stderr or answer.status != ("refused" if bad else "accepted")
                or answer.aside or answer.declarations != n - int(bad)
                or (bad and answer.line != len(blob.splitlines()))):
            raise ValueError(f"{version} {label}: {answer}")
        print(version, label, hashlib.sha256(blob).hexdigest(), n, answer.status, answer.reason, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tools", type=Path, action="append", required=True, help="directory with lean and leanexport")
    p.add_argument("--lean-arg", action="append", default=[])
    p.add_argument("--native", type=Path, required=True, help="cetta-lean")
    p.add_argument("--generated", nargs=2, type=Path, required=True, metavar=("CETTA", "PROGRAM"))
    options = p.parse_args()
    for entry in options.tools:
        with tempfile.TemporaryDirectory() as d:
            exercise(options, entry.resolve(), Path(d))
