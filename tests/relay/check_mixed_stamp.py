"""Opt-in STAMP transport. Import only the reviewed, pinned replay snapshot."""
from argparse import ArgumentParser
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
from zipfile import ZipFile

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
SNAPSHOT = "35297bd5b3dfa00bd4fd0b88d29d1c4c256dd10f97cb65c7c36bf855daad9660"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def direct(directory, rows, reader, engine):
    """Rebuild the law from the CNF, not the saved .module or .tcalc header."""
    checked = {}
    canonical = {}
    for key, row in rows.items():
        path = directory / "direct" / (row["cnf_sha256"] + ".tcalc")
        if not path.exists():
            continue
        clauses, _ = engine.problem(row)
        ax, neg = (c[0] for c in clauses)
        source, _ = engine.module_for(ax)
        program = engine.compile_law(source, engine.engine.WORK)
        canonical[key] = program
        left, right = (engine.term_to_tcalc(t, {}) for t in (neg.lhs, neg.rhs))
        script = path.read_text()
        goal, receipt = engine.replay_saved(program, script, left, right)
        wrong = goal.removesuffix(right + ")") + left + ")"
        src = f"""!(import! &self theory)
!(bind! &program {json.dumps(program)})
!(bind! &article (quote {receipt}))
!(theory:inspect Stamp &program (quote {goal}) &article 1000000 Check)
!(theory:inspect Stamp &program (quote {wrong}) &article 1000000 Check)"""
        reader.check(src, "(Checked Stamp)", "(Rejected article)", args=("--quiet",))
        checked[key] = (script, left, right, goal, receipt)
    require(len(checked) == 78 and "477_1426" in checked, sorted(checked))
    script, left, right, goal, receipt = checked["477_1426"]
    other = next(p for p in canonical.values() if p != canonical["477_1426"])
    try:
        engine.replay_saved(other, script, left, right)
    except ValueError as exc:
        require("different theory" in str(exc), exc)
    else:
        raise AssertionError("accepted the wrong compiled premise")
    reader.check(f"""!(import! &self theory)
!(theory:inspect Stamp {json.dumps(other)} (quote {goal}) (quote {receipt}) 1000000 Check)""",
                 "(Rejected article)", args=("--quiet",))
    print("477_1426 finite carriers only:", left, "=", right)
    print(f"PASS: {len(checked)} direct receipts in {len(set(canonical.values()))} laws; "
          "78 changed conclusions and changed axiom refused")


def quotients(directory, rows, engine, binary):
    # Reuse the snapshot's checker in its own PeTTa syntax. Match all
    # queries against one immutable certificate, not a second solver run.
    libraries = "\n".join((directory / (name + ".metta")).read_text() for name in
                          ("trs_model", "ordered_completion_cert", "quotient_cardinality", "stamp_joint"))
    queries = """
(= (cross:ask (Problem $base $facts ((Neq $l $r)))
              (OrderedCompletionCert $sig $order $eqs $cps $axioms $fuel) $automaton $cycle)
  (let* (($problem (Problem $base $facts ((Neq $l $r))))
         ($model (OrderedCompletionCert $sig $order $eqs $cps $axioms $fuel))
         ((InfiniteQuotient $size $count $states (Distinct $s $t))
            (stamp:replay $problem $model $automaton $cycle))
         ((Equal $normal) (occ:query-eq $sig $order $eqs $fuel $l $s))
         ((Distinct $u $v) (occ:query-eq $sig $order $eqs $fuel $r $l))
         ($square (occ:query-eq $sig $order $eqs $fuel $l (App m ($l $l)))))
    (Queries (== $s $normal) (== $s $v) (== $t $u) $square $s $t)))
"""
    for key in ("477_1426", "481_1488", "1486_151"):
        row = rows[key]
        model = json.loads((directory / "models" / f"{key}.json").read_text())
        require(model["cnf_sha256"] == row["cnf_sha256"], key)
        _, problem = engine.problem(row)
        cert = model["certificate"]
        ray = engine.render_ray(model["ray"])
        src = directory / "queries.metta"
        src.write_text(libraries + queries + f"!(cross:ask {problem} {cert} {ray})\n")
        cmd = [binary, "--quiet", "--lang", "petta", src]
        p = subprocess.run(cmd, check=True, text=True, capture_output=True, timeout=180)
        result, = p.stdout.splitlines()
        require(result.startswith(("(Queries true true true (Equal ",
                                   "(Queries true true true (Distinct ")), result)
        print(key, "infinite quotient", sha256(cert.encode()).hexdigest()[:16], result)


def finite(directory, row, reader, iv):
    raw = (directory / "finite/1486_151.interp.tptp").read_text()
    ok, detail = iv.verify_tptp_interp_independent(row["cnf_raw"], raw)
    require(ok, detail)
    model = iv.parse_exported_tptp_finite_model(raw)
    n = model["size"]
    a = model["const_tab"]["a"]
    m = model["func_tab"]["m"]
    cells = " ".join(str(m[i, j]) for i in range(n) for j in range(n))
    # Relay parses the original problem and evaluates the exported table
    # at every assignment. Reorder columns to match Relay's declarations.
    src = f"""!(import! &self cnf)
!(import-as! &self lib_tptp tptp)
!(import-as! &self finite-model fm)
!(bind! &parser (tptp:open-reader strict))
!(bind! &source (cnf:problem &parser {json.dumps(row["cnf_raw"])}))
!(bind! &table (let (Problem (Signature $fs $ps) $roots) &source
    (Model {n} (map-atom $fs $entry
        (case $entry (((cnf.a 0) (cnf.a ({a}))) ((cnf.m 2) (cnf.m ({cells})))))) ())))
!(let (Problem $sig $roots) &source (fm:check $sig $roots &table))
!(let (Model $n $fs ()) &table
   (Pair (fm:value $n $fs cnf.a) (fm:value $n $fs (cnf.m cnf.a cnf.a))))"""
    p = reader.execute(src, "--quiet", timeout=180)
    p.check_returncode()
    require(p.stdout.splitlines() == [f"[(Satisfies {n**3+1})]", f"[(Pair {a} {m[a, a]})]"], p.stdout)
    print("1486_151 finite carrier", n, p.stdout.strip())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    opt = parser.parse_args()
    raw = opt.archive.read_bytes()
    require(sha256(raw).hexdigest() == SNAPSHOT, "not the reviewed STAMP snapshot")
    reader = Relay(ROOT / "cetta")
    os.environ["CETTA_ROOT"] = str(ROOT)
    with tempfile.TemporaryDirectory(prefix="mixed-stamp-") as work:
        directory = Path(work)
        with ZipFile(BytesIO(raw)) as archive:
            archive.extractall(directory)
        sys.path.insert(0, work)
        from gslt import check_gslt_transform_stamp78 as direct_reader
        import stamp_replay
        import tptp_interp_verifier as iv

        direct_reader.engine.WORK = directory / "compiled"
        direct_reader.engine.WORK.mkdir()
        data = json.loads((directory / "inputs/manifest_817.json").read_text())
        rows = {r["id"]: r for r in data["rows"] if r["needs_infin_color"]}
        require(len(rows) == 304, len(rows))
        quotients(directory, rows, stamp_replay, reader.binary)
        finite(directory, rows["1486_151"], reader, iv)
        direct(directory, rows, reader, direct_reader)


if __name__ == "__main__":
    main()
