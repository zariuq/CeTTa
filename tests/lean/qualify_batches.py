"""Replay pinned modular exports through compiled CeTTa and reconcile the planned modules.

Use a prepared bundle with bNNNN.ndjson, bNNNN.erased and bNNNN.json for each
batch. Reconciliation checks earlier full proofs and the definitions visible
in their exported environments. Supply bNNNN.owned.jsonl files produced by
ModuleInventory.lean to check every safe owned declaration and its kind.
For each batch, write that inventory with the matching toolchain using
    lean --run tests/lean/ModuleInventory.lean OLEAN_ROOT bNNNN.modules > bNNNN.owned.jsonl
With TCalcSpec on the Lean search path, prepare independent root receipts using
    lean --run tests/lean/ReferenceInput.lean bNNNN.ndjson > bNNNN.root.json
and supply their directory with --reference-roots during reconciliation.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, closing
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile

from modular_receipts import DeclarationLedger, ExportTerms, owned_declarations


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def load_plan(path):
    plan = {}
    owned = set()
    for batch in json.loads(path.read_text()):
        i, modules = batch["batch_id"], batch["modules"]
        if i in plan or not modules or len(set(modules)) != len(modules) or owned.intersection(modules):
            raise ValueError(f"duplicate or empty ownership in batch {i}")
        plan[i] = batch
        owned.update(modules)
    return plan


def run_batch(i, batch, args, pins):
    stem = f"b{i:04d}"
    lock_dir = args.receipts / ".locks"
    lock_dir.mkdir(exist_ok=True)
    with (lock_dir / stem).open("a+b") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        return run_locked_batch(i, batch, args, pins, stem)


def run_locked_batch(i, batch, args, pins, stem):
    source = args.exports / f"{stem}.ndjson"
    meta = json.loads((args.exports / f"{stem}.json").read_text())
    if (meta["batch_id"], meta["modules"], meta["file"]) != (i, batch["modules"], source.name):
        raise ValueError(f"{stem}: export disagrees with the plan")
    if digest(source) != meta["input_sha256"] or digest(args.exports / f"{stem}.erased") != meta["erased_sha256"]:
        raise ValueError(f"{stem}: export changed")
    identity = {**pins, "export": meta}
    path = args.receipts / f"{stem}.json"
    if path.is_file():
        cached = json.loads(path.read_text())
        if cached["pins"] == identity and valid_for_export(cached["result"], meta, source, batch):
            return cached
    if args.reconcile:
        raise ValueError(f"{stem}: missing acceptance for the pinned inputs")
    env = {**os.environ, "CETTA_LEAN_RULES": str(args.rules), "LC_ALL": "C"}
    for key in ("CETTA_TCALC_POOL_STATS", "CETTA_TCALC_MATCHER", "CETTA_TCALC_TRACE_FILE",
                "CETTA_TCALC_PLAN_FILE", "CETTA_TCALC_MATCHER_STATS"):
        env.pop(key, None)
    command = [args.checker, "--lang", "lean", "--profile", "open", "--steps", str(args.steps),
               "--explain", source]
    with ExitStack() as stack:
        diagnostics = subprocess.PIPE
        if args.pool_log:
            diagnostics = stack.enter_context(args.pool_log.open("w"))
            env["CETTA_TCALC_POOL_STATS"] = "1"
        proc = subprocess.run(command, text=True, stdout=subprocess.PIPE, stderr=diagnostics, env=env)
    if proc.returncode:
        detail = proc.stderr[-500:] if proc.stderr is not None else str(args.pool_log)
        raise RuntimeError(f"{stem}: checker exited {proc.returncode}: {proc.stdout[-800:]} {detail}")
    record = json.loads(proc.stdout)
    if (not valid_for_export(record, meta, source, batch) or digest(args.checker) != pins["checker"]
            or digest(args.rules) != pins["catalogue"]):
        raise RuntimeError(f"{stem}: verdict or checker inputs changed")
    receipt = {"pins": identity, "result": record}
    with tempfile.NamedTemporaryFile("w", dir=args.receipts, delete=False) as out:
        json.dump(receipt, out)
        out.write("\n")
    os.replace(out.name, path)
    print(stem, record["decl_count"], record["tcalc_steps"], flush=True)
    return receipt


def valid(record, meta):
    declarations = record.get("decl_count")
    firings = record.get("tcalc_steps")
    proof_hash = record.get("root_proof_hash")
    axioms = record.get("axioms")
    if any(type(meta.get(k)) is not int or meta[k] < 0 for k in ("full_proofs", "matched")):
        return False
    complete = (record.get("verdict") == "accepted" and "root_proof_hash" in record
            and record.get("input_sha256") == meta["input_sha256"]
            and record.get("checker_backend") == "tcalc-rules-compiled-c11"
            and type(declarations) is int and declarations >= meta["full_proofs"]
            and type(firings) is int
            and isinstance(axioms, list) and all(isinstance(name, str) for name in axioms)
            and isinstance(record.get("has_sorryAx"), bool)
            and isinstance(record.get("has_trustCompiler"), bool))
    if not complete:
        return False
    if declarations == 0:
        return (firings == 0 and meta["matched"] == 0 and not axioms and not record["has_sorryAx"]
                and not record["has_trustCompiler"] and all(k in record and record[k] is None for k in
                ("root", "root_type_hash", "root_proof_hash")))
    type_hash = record.get("root_type_hash")
    return (firings > 0 and isinstance(record.get("root"), str) and bool(record["root"])
            and isinstance(type_hash, str) and re.fullmatch("[0-9a-f]{16}", type_hash) is not None
            and (proof_hash is None or isinstance(proof_hash, str) and re.fullmatch("[0-9a-f]{16}", proof_hash) is not None))


def valid_for_export(record, meta, source, batch):
    if not valid(record, meta):
        return False
    if record["decl_count"] > 0:
        return True
    if batch.get("safe_consts", 0) != 0:
        return False
    # Import-only modules can export just the format header. A zero receipt
    # must also agree with the contents of the exact file that was checked.
    terms = ExportTerms()
    with source.open("rb") as stream:
        header = json.loads(next(stream, b"{}"))
        if set(header) != {"meta"} or not header["meta"].get("format", {}).get("version"):
            return False
        try:
            return all(terms.primitive(json.loads(line)) for line in stream)
        except (KeyError, TypeError, ValueError):
            return False


def check_reference_root(path, result):
    fields = ("input_sha256", "decl_count", "root", "root_type_hash", "root_proof_hash")
    reference = json.loads(path.read_bytes())
    observed = {key: result[key] for key in fields}
    if reference != observed:
        differences = [key for key in fields if key not in reference or reference[key] != result[key]]
        raise ValueError(f"{path.name}: independent decoder receipt disagrees {differences}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checker", "rules", "plan", "exports", "receipts"):
        parser.add_argument(f"--{name}", type=lambda x: Path(x).resolve(), required=True)
    parser.add_argument("--steps", type=int, default=5000000000)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--batch", action="append", type=int)
    parser.add_argument("--reconcile", action="store_true", help="Require an existing acceptance for every batch")
    parser.add_argument("--inventories", type=Path, help="Directory containing independently read module inventories")
    parser.add_argument("--reference-roots", type=Path, help="Directory containing standalone Lean decoder receipts")
    parser.add_argument("--pool-log", type=Path,
                        help="Write live per-declaration pool counters for a single batch replay")
    args = parser.parse_args()
    if args.jobs < 1 or args.steps < 1 or (args.batch and args.reconcile):
        parser.error("invalid jobs, budget or partial reconciliation")
    if (args.inventories or args.reference_roots) and not args.reconcile:
        parser.error("--inventories and --reference-roots are used with --reconcile")
    if args.pool_log and (args.reconcile or not args.batch or len(args.batch) != 1):
        parser.error("--pool-log requires one --batch replay")
    plan = load_plan(args.plan)
    chosen = list(plan) if args.batch is None else args.batch
    if len(set(chosen)) != len(chosen) or any(i not in plan for i in chosen):
        parser.error("each selected batch must occur exactly once in the plan")
    pins = {key: digest(path) for key, path in (("checker",args.checker),("catalogue",args.rules),("plan",args.plan))}
    args.receipts.mkdir(parents=True, exist_ok=True)
    commitment = hashlib.sha256()
    proofs = erasures = firings = 0
    inventory_dir = args.inventories or args.exports
    inspect_owners = args.reconcile and (args.inventories is not None or any(inventory_dir.glob("b*.owned.jsonl")))
    owned_count = 0
    with ExitStack() as stack:
        pool = stack.enter_context(ThreadPoolExecutor(args.jobs))
        ledger = None
        if args.reconcile:
            temp = stack.enter_context(tempfile.TemporaryDirectory(prefix=".interfaces-", dir=args.receipts))
            db = stack.enter_context(closing(sqlite3.connect(Path(temp) / "declarations.sqlite")))
            ledger = DeclarationLedger(db)
        for row in pool.map(lambda i: run_batch(i, plan[i], args, pins), sorted(chosen)):
            export = row["pins"]["export"]
            result = {k: v for k, v in row["result"].items() if k != "elapsed_ms"}
            if ledger is not None:
                i = export["batch_id"]
                erased = set((args.exports / f"b{i:04d}.erased").read_text().splitlines())
                owned = None
                if inspect_owners:
                    inventory = inventory_dir / f"b{i:04d}.owned.jsonl"
                    owned = owned_declarations(inventory, export["modules"])
                    owned_count += len(owned)
                    commitment.update(bytes.fromhex(digest(inventory)))
                if args.reference_roots:
                    reference = args.reference_roots / f"b{i:04d}.root.json"
                    check_reference_root(reference, result)
                    commitment.update(bytes.fromhex(digest(reference)))
                with (args.exports / export["file"]).open("rb") as source:
                    counts = ledger.check_batch(i, source, erased, owned, result)
                if counts != (export["full_proofs"], export["matched"]):
                    raise ValueError(f"batch {i} has different full-proof or erasure counts")
            commitment.update(json.dumps([row["pins"], result], separators=(",", ":"), sort_keys=True).encode())
            commitment.update(b"\n")
            proofs += export["full_proofs"]
            erasures += export["matched"]
            firings += result["tcalc_steps"]
        dependencies = {} if ledger is None else {
            "distinct_full_statements": db.execute("SELECT count(*) FROM proof_dependencies").fetchone()[0],
            "nonstandard_axiom_uses": ledger.dependency_summary(),
        }
    print(json.dumps({**pins, "batches_checked": len(chosen),
                      "modules_checked": sum(len(plan[i]["modules"]) for i in chosen),
                      "planned_batches": len(plan), "full_proof_occurrences": proofs,
                      "matched_erased_occurrences": erasures, "committed_firings": firings,
                      "owned_declarations_checked": owned_count if inspect_owners else None,
                      "receipt_sha256": commitment.hexdigest(), **dependencies}))


if __name__ == "__main__":
    main()
