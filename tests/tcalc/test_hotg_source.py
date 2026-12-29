#!/usr/bin/env python3
"""Compare a live Tier-0 specialization to a theorem checked by stock Megalodon."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from test_live_guests import ROOT, check

SOURCE = Path("examples/tcalc_hotg_checked_source.mg")
STOCK_PROOFS = """
Theorem StockResult : Empty :e Empty -> Empty :e Empty.
exact Subq_refl Empty Empty.
Qed.
Theorem StockOther : forall X:set, X :e X -> X :e X.
let X.
assume H : X :e X.
exact H.
Qed.
"""


def stock_reference(stock, work):
    source = work / "specializations.mg"
    source.write_text((ROOT / SOURCE).read_text() + STOCK_PROOFS)
    run = subprocess.run([stock, "-sexprinfo", source], capture_output=True, check=True, timeout=60)
    data = run.stdout.decode()
    identities = re.findall(r'^\(THM "([^"]+)" "([0-9a-f]{64})" ', data, re.MULTILINE)
    proved = re.findall(r'^\(PROOF "([^"]+)" ', data, re.MULTILINE)
    names = ["Subq_refl", "StockResult", "StockOther"]
    if ([name for name, _ in identities] != names or proved != names
            or data.splitlines().count("(QED)") != len(names)
            or len({identity for _, identity in identities}) != len(names)):
        raise ValueError(f"Unexpected stock proof inventory: {identities!r}, {proved!r}")
    records = work / "stock.sexpr"
    records.write_bytes(run.stdout)
    return records, dict(identities)


def comparison(records, ids):
    # Stock's two comparison theorems belong to a separate read-only oracle
    # for the test. The actual issuer can cite only its own source theorem.
    return f'''!(import! &self megalodon)
!(import! &self tcalc)
!(let* (($doc (mg:check-document () {json.dumps(str(SOURCE))} ((theory egal) forbid-holes)))
        (($tag $theory $authority verified $summary $entries) $doc)
        (($oracle-tag $oracle $oracle-authority) (mg:new-theory egal))
        ($_ (mg:import $oracle-authority {json.dumps(str(records))} (axioms)))
        ($reference (mg:known $oracle "{ids["StockResult"]}"))
        ($different (mg:known $oracle "{ids["StockOther"]}"))
        ($prior (mg:lookup $theory "StockResult"))
        ($session (mg:tcalc $theory))
        ($source (mg:tcalc-cite $session (mg:known $theory "{ids["Subq_refl"]}")))
        ($flat (tcalc:view $session flat)) ($frames (tcalc:view $session frames))
        ($ctx (tcalc:node $session EMPTY ())) ($empty (tcalc:node $session PRIM (2)))
        ($first (tcalc:infer $flat PTMAP ($ctx $source $empty)))
        ($second (tcalc:infer $frames PTMAP ($ctx $first $empty)))
        ($issued (mg:tcalc-theorem $second)))
    (stock (mg:convertible $theory (mg:context $issued) (mg:proposition $issued) (mg:proposition $reference))
           (mg:convertible $theory (mg:context $issued) (mg:proposition $issued) (mg:proposition $different))
           (cdr-atom $prior)
           (tcalc:same $second (mg:tcalc-cite $session $issued))
           (tcalc:inspect $session SUPPORT ($second))))
'''


def check_definition_identity(binary, env, dialects, records):
    """The receiver pins both inputs. The declaration must still name its actual body."""
    prefix = []
    for line in records.read_bytes().splitlines(keepends=True):
        prefix.append(line)
        found = re.match(rb'^\(DEF "Subq" "([0-9a-f]{64})" ', line)
        if found:
            break
    else:
        raise ValueError("stock export omitted the Subq definition")
    start, end = found.span(1)
    original = b"".join(prefix)
    # End the file at this declaration so no later name lookup can cause the failure.
    replacement = b"1" if line[start:start+1] == b"0" else b"0"
    prefix[-1] = line[:start] + replacement + line[start+1:]
    altered = b"".join(prefix)
    name = line[start:end].decode()
    for data, valid in ((original, True), (altered, False)):
        source = records.parent / "definition.sexpr"
        source.write_bytes(data)
        manifest = source.with_suffix(".json")
        manifest.write_text(json.dumps({
            "version": 1, "profile": "egal",
            "theory_id": "29c988c5e6c620410ef4e61bcfcbe4213c77013974af40759d8b732c07d61967",
            "imports": [{"path": source.name, "sha256": hashlib.sha256(data).hexdigest()}],
        }))
        selected = dict(env, TCALC_MG_MANIFEST=str(manifest),
                        TCALC_MG_MANIFEST_SHA256=hashlib.sha256(manifest.read_bytes()).hexdigest())
        if valid:
            call = f'!(let $s (mg:tcalc) (tcalc:inspect $s NAME ("{name}")))'
            expected = "(Sealed tcalc-guest)"
        else:
            call = "!(mg:tcalc)"
            expected = '(tcalc:invalid "initial guest theory")'
        for dialect in dialects:
            names = "!(import! &self tcalc (mg:tcalc))\n" if dialect == "relay" else ""
            wire = expected.replace("tcalc:invalid", "tcalc:refused") if dialect == "relay" else expected
            check(binary, selected, dialect, "!(import! &self tcalc)\n" + names + call, wire)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path)
    parser.add_argument("--stock-megalodon", default="megalodon")
    parser.add_argument("--language", choices=["petta", "he", "prime", "relay"], action="append")
    args = parser.parse_args()
    env = dict(os.environ, TCALC_GUEST_TRANSPORT="native", TCALC_MG_BIN="/no-such-tcalc-worker/mg")
    with tempfile.TemporaryDirectory(prefix="cetta-hotg-source-") as directory:
        records, ids = stock_reference(args.stock_megalodon, Path(directory))
        program = comparison(records, ids)
        dialects = args.language or ("petta", "he", "prime")
        check_definition_identity(args.cetta.resolve(), env, dialects, records)
        for dialect in dialects:
            code, inputs = program, []
            if dialect == "relay":
                code = code.replace("!(import! &self megalodon)", "!(import-as! &self megalodon mg)")
                for key, path in (("current", SOURCE), ("oracle", records)):
                    code = code.replace(json.dumps(str(path)), "&" + key)
                    inputs.extend(["--relay-input", key, str(path)])
            check(args.cetta.resolve(), env, dialect, code, "(stock true false () true ())",
                  imports=2, inputs=inputs)
            print(f"{dialect}: live specialization agrees with stock {ids['StockResult']}; "
                  "distinct stock conclusion fails conversion")


if __name__ == "__main__":
    main()
