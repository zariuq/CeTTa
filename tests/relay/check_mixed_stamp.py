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
sys.path.insert(0, str(ROOT / "tools"))
from relay_theories import Symbol, compile_views, parse_sexprs, proof_layout, render
SNAPSHOT = "35297bd5b3dfa00bd4fd0b88d29d1c4c256dd10f97cb65c7c36bf855daad9660"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def archive_tree(script, declarations, left, right):
    """Read the fixed archive format as data. It grants no executable rules."""
    forms = list(parse_sexprs(script))
    application = forms.pop()
    require(forms == list(parse_sexprs(declarations)), "receipt compiled in a different theory")
    require(len(application) == 3 and application[0] == Symbol("read-judgment"), "expected one record")
    _, receipt, conclusion = application
    require(conclusion[0] == Symbol("conclusion") and len(conclusion) == 2, "missing conclusion")
    goal = conclusion[1]
    require(len(goal) == 4 and goal[0] == Symbol("refutes") and
            goal[2:] == tuple(parse_sexprs(f"{left} {right}")), "wrong conclusion endpoints")
    require(receipt[0] == Symbol("derivation") and len(receipt) > 1, "missing archived evidence")
    rules = [r for r in forms if r[0] == Symbol("infer")]
    modes = [r[1] for r in forms if r[0] == Symbol("mode")]
    reached = set()

    def visit(i):
        require(isinstance(i, int) and 0 < i < len(receipt), "bad archived address")
        reached.add(i)
        step = receipt[i]
        tag, seq = step[:2]
        require(seq[0] == Symbol("sequent") and 0 <= seq[1] < len(modes), "bad archived judgment")
        if tag == Symbol("assumption"):
            require(len(step) == 3 and modes[seq[1]] == Symbol("goalNeq"), "bad local assumption")
            return "assumption"
        require(tag == Symbol("inference") and len(step) == 7, "bad archived step")
        site, fresh, parents, reads, members = step[2:]
        if isinstance(site, tuple):
            require(site[0] == Symbol("instance"), "bad archived instance")
            site = site[1]
        require(0 <= site < len(rules) and modes[seq[1]] == rules[site][-1][0], "wrong rule")
        require(fresh[0] == Symbol("fresh") and parents[0] == Symbol("parents") and
                reads == (Symbol("reads"),) and members == (Symbol("members"),), "unexpected premise")
        require(all(0 < j < i for j in parents[1:]), "forward premise")
        return rules[site][1].text, tuple(visit(j) for j in parents[1:])

    tree = visit(len(receipt) - 1)
    require(len(reached) == len(receipt) - 1, "unused archived step")
    return goal, tree


def received_tree(image, receipt):
    """Keep the original rule choices, ordered parent uses and hypothesis leaves."""
    views, = parse_sexprs(image)
    layout = proof_layout(views[1].text, views[3][1].text)
    sites = {op: (len(data), scopes) for op, data, scopes in layout}

    def visit(node):
        if isinstance(node, Symbol):
            return "assumption"
        op, *args = node
        skip, scopes = sites[op]
        require(len(args) == skip + len(scopes), "wrong proof arity")
        children = []
        for field, telescope in zip(args[skip:], scopes, strict=True):
            for _ in telescope:
                require(len(field) == 2 and isinstance(field[0], Symbol) and
                        field[0].text.endswith("."), "missing proof abstraction")
                field = field[1]
            children.append(visit(field))
        return op.text.removeprefix("proof:"), tuple(children)

    return visit(receipt[2][1])


def checked_receipt(reader, image, goal):
    # The first argument of refutes is the full supplied higher-order
    # proof, including all its binders. Never solve for this argument.
    src = f"""!(import! &self theory)
!(let (Evidence Stamp $q $proof $fields)
   (theory:inquire Stamp {image} (quote {render(goal)}) Explain 1000000) $proof)"""
    result = reader.execute(src, "--quiet")
    require(result.returncode == 0 and not result.stderr, result.stderr[:250])
    require(result.stdout.startswith("[(ByProof Stamp ") and result.stdout.endswith("]\n"),
            result.stdout[:250])
    receipt, = parse_sexprs(result.stdout[1:-2])
    wrong = (*goal[:3], goal[2])
    src = f"""!(import! &self theory)
!(bind! &program {image})
!(bind! &article (quote {render(receipt)}))
!(theory:review-in Stamp &program (quote {render(goal)}) &article 1000000 Check)
!(theory:review-in Stamp &program (quote {render(wrong)}) &article 1000000 Check)"""
    reader.check(src, "(Checked Stamp)", "(Rejected article)", args=("--quiet",))
    return receipt


def direct(directory, rows, reader, engine):
    """Rebuild the law from the CNF and check the supplied statement and ordered evidence."""
    checked = {}
    canonical = {}
    for key, row in rows.items():
        path = directory / "direct" / (row["cnf_sha256"] + ".tcalc")
        if not path.exists():
            continue
        clauses, _ = engine.problem(row)
        ax, neg = (c[0] for c in clauses)
        source, _ = engine.module_for(ax)
        if source not in canonical:
            module = engine.engine.WORK / (sha256(source.encode()).hexdigest() + ".module")
            module.write_text(source)
            image = compile_views(Path(reader.binary), [("Stamp", module, "RunLaw")])["Stamp"]
            canonical[source] = image
        image = canonical[source]
        views, = parse_sexprs(image)
        left, right = (engine.term_to_tcalc(t, {}) for t in (neg.lhs, neg.rhs))
        script = path.read_text()
        goal, tree = archive_tree(script, views[1].text, left, right)
        receipt = checked_receipt(reader, image, goal)
        require(received_tree(image, receipt) == tree, f"{key}: changed proof")
        checked[key] = (script, source, left, right, goal, receipt)
    require(len(checked) == 78 and "477_1426" in checked, sorted(checked))
    script, source, left, right, goal, receipt = checked["477_1426"]
    other = next(image for law, image in canonical.items() if law != source)
    views, = parse_sexprs(other)
    try:
        archive_tree(script, views[1].text, left, right)
    except ValueError as exc:
        require("different theory" in str(exc), exc)
    else:
        raise ValueError("accepted the wrong compiled premise")
    reader.check(f"""!(import! &self theory)
!(theory:review-in Stamp {other} (quote {render(goal)}) (quote {render(receipt)}) 1000000 Check)""",
                 "(Rejected article)", args=("--quiet",))
    print("477_1426 finite carriers only:", left, "=", right)
    print(f"PASS: {len(checked)} direct receipts in {len(canonical)} laws; "
          "78 changed conclusions and changed axiom rejected")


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
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    opt = parser.parse_args()
    raw = opt.archive.read_bytes()
    require(sha256(raw).hexdigest() == SNAPSHOT, "not the reviewed STAMP snapshot")
    reader = Relay(opt.binary)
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
