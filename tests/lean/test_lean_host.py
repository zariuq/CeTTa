#!/usr/bin/env python3
"""Lean's kernel as a host offers it: `cetta --lang lean` and the library lib_lean.

The command and the library, in each language that imports it, give the same
answers:
  - a proof is accepted, a wrong one rejected (exit 1), an axiom that the policy
    excludes declined (exit 2), a request for an absent declaration is a fault (exit 3);
  - a declaration's statement and proof have fingerprints that do not depend on
    an export's numbering and names of bound variables;
  - a handle is opaque: its printed form has no authority, and handles of two
    theories are not compared;
  - a declaration is found by its name as it is written, whatever characters it has;
  - a check that ran out of work leaves the theory as it was;
  - how deep a proof may nest does not depend on who asks for the check.
The executable needs none of Lean's libraries.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from check_kernel import PRINTED, printed, reasons, sound_statements
import inductive_blocks as blocks

ROOT = Path(__file__).resolve().parent.parent.parent
BIN = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (ROOT / "cetta")
EXITS = {"accepted": 0, "rejected": 1, "declined": 2, "fault": 3}

META_LINE = '{"meta":{"format":{"version":"3.1.0"},"exporter":{"name":"lean4export","version":"3.1.0"}}}'

# Minimal valid NDJSON v3.1.0 with an axiom, a theorem (Prop), and a twin with wrong proof.
GOOD_PROP_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"hP"}}',
    '{"in":3,"str":{"pre":0,"str":"th"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"const":{"name":1,"us":[]}}',
    '{"ie":2,"const":{"name":2,"us":[]}}',
    '{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":2,"levelParams":[],"type":1,"isUnsafe":false}}',
    '{"thm":{"name":3,"all":[3],"levelParams":[],"type":1,"value":2}}',
]) + "\n"

GOOD_CLOSED_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"idProp"}}',
    '{"in":3,"str":{"pre":0,"str":"x"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"bvar":0}',
    '{"ie":2,"bvar":1}',
    '{"ie":3,"forallE":{"name":3,"type":1,"body":2,"binderInfo":"default"}}',
    '{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}',
    '{"ie":5,"lam":{"name":3,"type":1,"body":1,"binderInfo":"default"}}',
    '{"ie":6,"lam":{"name":1,"type":0,"body":5,"binderInfo":"default"}}',
    '{"thm":{"name":2,"all":[2],"levelParams":[],"type":4,"value":6}}',
]) + "\n"

BAD_PROOF_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"Q"}}',
    '{"in":3,"str":{"pre":0,"str":"hQ"}}',
    '{"in":4,"str":{"pre":0,"str":"badThm"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"const":{"name":1,"us":[]}}',
    '{"ie":2,"const":{"name":2,"us":[]}}',
    '{"ie":3,"const":{"name":3,"us":[]}}',
    '{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}',
    '{"axiom":{"name":3,"levelParams":[],"type":2,"isUnsafe":false}}',
    '{"thm":{"name":4,"all":[4],"levelParams":[],"type":1,"value":3}}',
]) + "\n"

ADD_FRAG_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"P"}}',
    '{"in":2,"str":{"pre":0,"str":"idProp"}}',
    '{"in":3,"str":{"pre":0,"str":"idProp2"}}',
    '{"in":4,"str":{"pre":0,"str":"x"}}',
    '{"ie":0,"sort":0}',
    '{"ie":1,"bvar":0}',
    '{"ie":2,"bvar":1}',
    '{"ie":3,"forallE":{"name":4,"type":1,"body":2,"binderInfo":"default"}}',
    '{"ie":4,"forallE":{"name":1,"type":0,"body":3,"binderInfo":"default"}}',
    '{"ie":5,"const":{"name":2,"us":[]}}',
    '{"thm":{"name":3,"all":[3],"levelParams":[],"type":4,"value":5}}',
]) + "\n"


# Its statement is its own proof: no proposition proves itself.
INVALID_NDJSON = "\n".join([
    META_LINE,
    '{"in":1,"str":{"pre":0,"str":"Bad"}}',
    '{"ie":0,"sort":0}',
    '{"thm":{"name":1,"all":[1],"levelParams":[],"type":0,"value":0}}',
]) + "\n"


def nested_identity(result):
    """The same proof term under P, Q and x : P, claiming either P or Q."""
    names = [{"in": i, "str": {"pre": 0, "str": name}}
             for i, name in enumerate(("P", "Q", "x", "keep"), 1)]
    exprs = [{"ie": 0, "sort": 0}]
    exprs.extend({"ie": i + 1, "bvar": i} for i in range(3))
    # Under x the three indices refer to x, Q, P. Its domain is read
    # outside x, where index 1 already refers to P.
    fields = [(3, 2, {"P": 3, "Q": 2}[result]), (2, 0, 4), (1, 0, 5),
              (3, 2, 1), (2, 0, 7), (1, 0, 8)]
    for i, (name, domain, body) in enumerate(fields, 4):
        kind = "forallE" if i < 7 else "lam"
        exprs.append({"ie": i, kind: {"name": name, "type": domain, "body": body,
                                       "binderInfo": "default"}})
    thm = {"thm": {"name": 4, "all": [4], "levelParams": [], "type": 6, "value": 9}}
    return META_LINE + "\n" + "".join(json.dumps(item) + "\n" for item in [*names, *exprs, thm])


def applied_identity(depth, proof):
    """A theorem that states P. Its proof applies the identity of P DEPTH times to hP : P or hQ : Q."""
    names = "P", "Q", "hP", "hQ", "th"
    rows = [{"in": i, "str": {"pre": 0, "str": name}} for i, name in enumerate(names, 1)]
    rows += [{"ie": 0, "sort": 0}, {"ie": 5, "bvar": 0}]
    rows += [{"ie": i, "const": {"name": i, "us": []}} for i in range(1, 5)]
    rows += [{"axiom": {"name": i, "levelParams": [], "type": kind, "isUnsafe": False}}
             for i, kind in enumerate((0, 0, 1, 2), 1)]
    rows.append({"ie": 6, "lam": {"name": 0, "type": 1, "body": 5, "binderInfo": "default"}})
    rows += [{"ie": i, "app": {"fn": 6, "arg": i - 1 if i > 7 else names.index(proof) + 1}}
             for i in range(7, 7 + depth)]
    rows.append({"thm": {"name": 5, "all": [5], "levelParams": [], "type": 1, "value": 6 + depth}})
    return META_LINE + "\n" + "".join(json.dumps(row) + "\n" for row in rows)


def renumbered(document, by=40):
    """The same declarations with other indices and another name of every bound variable."""
    def shift(key, value, binder):
        if isinstance(value, dict):
            return {k: shift(k, v, key in ("forallE", "lam")) for k, v in value.items()}
        if key == "name" and binder:
            return by
        if key == "all":
            return [i + by for i in value]
        if key in ("in", "name", "pre"):
            return value and value + by
        return value + by if key in ("ie", "type", "body", "value", "fn", "arg") else value

    meta, *rows = [json.loads(line) for line in document.splitlines()]
    rows = [meta, {"in": by, "str": {"pre": 0, "str": "bound"}}, *(shift(None, row, False) for row in rows)]
    return "".join(json.dumps(row) + "\n" for row in rows)


def run_cetta(args):
    env = {k: v for k, v in os.environ.items() if k not in ("CETTA_CHECK", "CETTA_CHECK_REPORT")}
    return subprocess.run([str(BIN), *map(str, args)], cwd=str(ROOT), env=env,
                          capture_output=True, text=True, timeout=60)


def run_program(dialect, path, text, *options):
    path.write_text(text)
    result = run_cetta(["--lang", dialect, *options, path])
    assert not result.returncode and not result.stderr, result
    return result.stdout


def explain(verdict, path, *options):
    result = run_cetta(["--lang", "lean", *options, "--explain", path])
    assert result.returncode == EXITS[verdict], (verdict, options, result)
    answer = json.loads(result.stdout)
    assert answer["verdict"] == verdict, (verdict, options, answer)
    return answer


def check_ldd():
    p = subprocess.run(["ldd", str(BIN)], capture_output=True, text=True, check=True)
    for forbidden in ("libleanshared", "libtcalc_lean_provider", "libInit"):
        assert forbidden not in p.stdout, f"forbidden Lean library linked into cetta: {forbidden}"


def check_command(td, closed, axioms, bad):
    """One export at a time, under each policy."""
    first = explain("accepted", closed)
    assert first["root"] == "idProp" and first["axioms"] == []
    again = td / "renumbered.ndjson"
    again.write_text(renumbered(GOOD_CLOSED_NDJSON))
    more = td / "more.ndjson"
    more.write_text(GOOD_CLOSED_NDJSON + renumbered(ADD_FRAG_NDJSON).partition("\n")[2])
    alias = run_cetta(["--lang", "lean4", "--explain", closed])
    assert not alias.returncode and json.loads(alias.stdout)["root_proof_hash"] == first["root_proof_hash"], alias
    for conclusion in "PQ":
        (td / f"return-{conclusion}.ndjson").write_text(nested_identity(conclusion))
    for path in closed, again:
        answer = explain("accepted", path)
        assert all(answer[k] == first[k] for k in ("root", "root_type_hash", "root_proof_hash", "axioms",
                                                   "decl_count")), (path, first, answer)
        assert answer["input_sha256"] == hashlib.sha256(path.read_bytes()).hexdigest()
    # Another proof of the same statement, and another statement.
    other = explain("accepted", more)
    assert other["root"] == "idProp2" and other["root_type_hash"] == first["root_type_hash"], other
    assert other["root_proof_hash"] != first["root_proof_hash"], other
    assert explain("accepted", td / "return-P.ndjson")["root_type_hash"] != first["root_type_hash"]
    explain("rejected", td / "return-Q.ndjson")
    explain("rejected", bad, "--profile", "open")
    explain("fault", closed, "--root", "Does.Not.Exist")
    explain("declined", axioms)
    explain("declined", axioms, "--profile", "sealed")
    assert set(explain("accepted", axioms, "--profile", "open")["axioms"]) == {"P", "hP"}
    for extra in ["--profile", "unheard-of"], [closed]:
        refused = run_cetta(["--lang", "lean", "--explain", *extra, closed])
        assert refused.returncode == 2 and not refused.stdout, (extra, refused)
    print("PASS an export is decided by its meaning and the policy")
    return first


def check_interrupted(td, closed, axioms, invalid, cost):
    """One unit of work too few: neither the attempt nor what follows it counts for the declaration."""
    program = td / "interrupted.metta"
    for dialect in "petta", "he":
        out = run_program(dialect, program, f"""
!(import! &self lib_lean)
!(let $env (lean:environment "{axioms}" open)
   (let $limit (lean:budget $env {cost - 1})
     (let $attempt (lean:load-file $env "{closed}")
       (let $reset (lean:budget $env 1000000)
         (let $invalid (lean:load-file $env "{invalid}")
           (let $before (lean:theorem $env "idProp")
             (let $retry (lean:load-file $env "{closed}")
               (Recovered (Prefix $attempt $invalid (lean:name (lean:theorem $env "th")) $before)
                          $retry (lean:name (lean:theorem $env "idProp"))))))))))
""")
        assert '(Prefix (Resource "idProp" "work") (Refused "Bad" ' in out, (dialect, out)
        assert '"th" (Refused "idProp" "declaration not found in theory"))' in out, (dialect, out)
        assert '(Checked (Root "idProp")' in out and '"idProp")' in out, (dialect, out)
    print("PASS an interrupted Lean check leaves its theory as it was")


def check_nesting(td):
    """No stack of an evaluator reaches as deep as these proofs nest."""
    program = td / "nested.metta"
    for proof, verdict, answer in ("hP", "accepted", '(Checked (Root "th")'), ("hQ", "rejected", '(Refused "th" '):
        path = td / f"nested-{proof}.ndjson"
        path.write_text(applied_identity(100000, proof))
        explain(verdict, path, "--profile", "open")
        # Relay opens no file: the command gives it the document.
        for dialect, name, *given in ("petta", f'"{path}"'), ("he", f'"{path}"'), (
                "relay", "&export", "--relay-input", "export", path):
            library = "!(import-as! &self lib_lean lean)" if dialect == "relay" else "!(import! &self lib_lean)"
            out = run_program(dialect, program, f"{library}\n!(lean:check-file {name} open)\n", *given)
            assert answer in out, (dialect, proof, out)
    print("PASS a proof may nest as deeply in a program as on the command line")


def check_refused_family(td):
    """A family is entered before its constructors are checked. A refused one leaves nothing,
    so that its names can still be declared."""
    tree = blocks.const("Tree")
    for name, field in ("negative", blocks.arrow(tree, tree)), ("positive", tree):
        doc = blocks.Library()
        doc.family("Tree", blocks.TYPE, [("leaf", []), ("node", [field])])
        (td / f"{name}.ndjson").write_bytes(doc.encode())
    program = td / "family.metta"
    names = "Tree", "Tree.leaf", "Tree.node", "Tree.rec"
    asked = [f'(lean:theorem $env "{name}")' for name in names]
    for dialect in "petta", "he":
        out = run_program(dialect, program, f"""
!(import! &self lib_lean)
!(let $env (lean:theory sealed)
   (let $refused (lean:load-file $env "{td / 'negative.ndjson'}")
     (let $before (Names {" ".join(asked)})
       (let $admitted (lean:load-file $env "{td / 'positive.ndjson'}")
         (Family $refused $before $admitted (Names {" ".join(f"(lean:name {x})" for x in asked)}))))))
""")
        missing = " ".join(f'(Refused "{name}" "declaration not found in theory")' for name in names)
        assert '(Family (Refused "Tree" ' in out and f"(Names {missing})" in out, (dialect, out)
        assert "(Names " + " ".join(f'"{name}"' for name in names) + "))" in out, (dialect, out)
    print("PASS a refused family leaves its names free")


def check_policies(td):
    """The three policies of the library and what each says of an axiom of Lean's own library."""
    sound = td / "sound.ndjson"
    sound.write_bytes(next(data for changed, data in sound_statements() if changed == "none"))
    names = "open", "standard", "sealed"
    program = td / "policies.metta"
    for dialect in "petta", "he":
        out = run_program(dialect, program, "!(import! &self lib_lean)\n" +
                          "".join(f'!(lean:check-file "{sound}" {name})\n' for name in names))
        answers = [line for line in out.splitlines() if '"Quot.sound"' in line]
        assert len(answers) == len(names), (dialect, out)
        for name, answer in zip(names, answers):
            expected = "(Declined " if name == "sealed" else "(Checked "
            assert expected in answer and ("(Axioms (" in answer) == (expected == "(Checked "), (dialect, name, answer)
    print("PASS the open, standard and sealed policies of the library")


def check_names(td):
    """Each theorem of a theory by its written name, among them the anonymous one and names that do not show."""
    theory = td / "names.ndjson"
    theory.write_bytes(reasons(PRINTED))
    written = [json.dumps(printed(name), ensure_ascii=False) for name in PRINTED]
    program = "!(import! &self lib_lean)\n!(let $env (lean:environment \"%s\" open)\n   (Names %s))\n" % (
        theory, "\n     ".join(f"(lean:name (lean:theorem $env {name})) (lean:axioms $env {name})" for name in written))
    for dialect in "petta", "he":
        out = run_program(dialect, td / "names.metta", program)
        assert "(Names %s)" % " ".join(f'{name} ("base")' for name in written) in out, (dialect, out)
    print("PASS theorems of the library by their written names")


def check_library(td, closed, axioms, bad, fragment, invalid, reference):
    """Theories and declarations as sealed handles, in both languages."""
    queries = td / "handles.metta"
    corrupt = td / "truncated.ndjson"
    corrupt.write_text(GOOD_CLOSED_NDJSON + '{"ie":')
    # One unit of work for each input record reaches the declaration and
    # leaves nothing for its proof, even with a warm type cache.
    budget = len(GOOD_CLOSED_NDJSON.splitlines())
    # The indices of this document are also those of the first one. The
    # names of what was checked survive the new numbering.
    inputs = json.dumps(ADD_FRAG_NDJSON)
    program = f"""
!(import! &self lib_lean)
!(let $env (lean:environment "{axioms}" open)
   (let $limited (lean:budget $env {budget})
     (let $attempt (lean:load-file $env "{closed}")
       (let $reset (lean:budget $env 1000000)
         (let $bad (lean:load-file $env "{invalid}")
           (let $missing (lean:theorem $env "idProp")
             (let $next (lean:add $env "{closed}")
               (let $then (lean:check-ndjson $env {inputs})
                 (let $saved (lean:theorem $env "th")
                   (Prefix $attempt $bad $missing $next $then
                           (lean:name $saved) (lean:axioms $saved) (lean:axioms $env "th")
                           (lean:axioms $env "idProp2") (lean:stats $env)))))))))))
!(let $env (lean:theory sealed)
   (let $first (lean:load-file $env "{corrupt}")
     (let $added (lean:add $env "{fragment}")
       (let $d (lean:theorem $env "idProp2")
         (Interrupted $first $added (lean:name $d)
                      (lean:same-declaration $d (lean:theorem $env "idProp2"))
                      (lean:name (lean:theorem $env "idProp")))))))
!(let $env (lean:environment "{closed}" standard)
   (let $elsewhere (lean:environment "{closed}" standard)
     (let $d (lean:theorem $env "idProp")
       (Handles (lean:kind $d) (lean:hashes $d) (lean:same-declaration $d $d)
                (lean:same-declaration $d (lean:theorem $elsewhere "idProp"))
                (lean:name "idProp") (lean:check-file "{fragment}" $env) (lean:stats $env)))))
!(lean:check-file "{axioms}" sealed)
!(lean:check-file "{bad}" open)
!(lean:check-file "{closed}" standard)
!(lean:theory unheard-of)
!(Forged (lean:name (Theorem idProp)))
"""
    idProp = (f'(Statement "{reference["root_type_hash"]}") (Proof "{reference["root_proof_hash"]}")')
    for dialect in "petta", "he":
        out = run_program(dialect, queries, program)
        for text in ('(Prefix (Resource "idProp" "work") (Refused "Bad"',
                     '(Refused "idProp" "declaration not found in theory")',
                     '(Added (Declarations 1) (Verdicts ((Accepted "idProp"))))',
                     '(Checked (Root "idProp2")', '"th" ("P" "hP") ("P" "hP") ()',
                     '(LeanStats (Declarations 5)', '(Interrupted (Refused ',
                     '(Verdicts ((Accepted "idProp2")))', '(Declined "P" "axiom policy or statement")',
                     f'(Handles thm (Hashes {idProp}) ', '"handles belong to different Lean theories"',
                     '"expected a live sealed Lean theorem handle"', '(Refused "badThm"',
                     f'(Checked (Root "idProp") {idProp} (Declarations 1) (Axioms ()))',
                     "(Fault \"unheard-of\" \"unknown Lean profile 'unheard-of'\")"):
            assert text in out, (dialect, text, out)
        # The check over a theory left it with its one declaration.
        handles = out[out.index("(Handles "):]
        assert handles[handles.index("(LeanStats "):].startswith("(LeanStats (Declarations 1)"), out
        # The printed form of a theorem is not one.
        assert '"expected a live sealed Lean theorem handle"' in out[out.index("(Forged "):], (dialect, out)
    print("PASS Lean theories and declarations as sealed handles")


def check_branch_reuse(td, closed):
    """Reuse the same proof addresses and names in temporary extensions."""
    # The two declaration lists differ only in the type of an axiom.
    # Both include term IDs also used by the base document.
    bad = BAD_PROOF_NDJSON.replace('"hQ"', '"hP"').replace('"badThm"', '"th"')
    good = bad.replace('"name":3,"levelParams":[],"type":2', '"name":3,"levelParams":[],"type":1')
    assert bad != good
    # Grow both intern tables past their first rehash. The removed
    # names, levels and integer storage are reused on the next branch.
    def branch(name, decls):
        head, rest = decls.split("\n", 1)
        path = td / f"branch-{name}.ndjson"
        with path.open("w") as out:
            print(head, file=out)
            for i in range(10, 8210):
                print(json.dumps({"in": i, "str": {"pre": 0, "str": f"{name}{i}"}}), file=out)
                print(json.dumps({"il": i, "param": i}), file=out)
            print(json.dumps({"ie": 100, "natVal": str(1 << 256)}), file=out)
            out.write(rest)
        return path

    a, b = branch("first", good), branch("second", bad)
    ref = explain("accepted", a, "--profile", "open")
    assert set(ref["axioms"]) == {"P", "hP"}
    assert explain("rejected", b, "--profile", "open")["attempted"] == "th"
    compact = td / "branch.leanb"
    encoded = run_cetta(["--lang", "lean", "--emit-leanb", compact, a])
    assert encoded.returncode == 0, encoded
    for dialect in ("petta", "he"):
        program = f"""
!(import! &self lib_lean)
!(let $env (lean:environment "{closed}" open)
   (let* (($id (lean:theorem $env "idProp"))
          ($ok (lean:check-file "{a}" $env))
          ($gone (lean:theorem $env "th"))
          ($bad (lean:check-file "{b}" $env))
          ($still-gone (lean:theorem $env "th"))
          ($again (lean:check-file "{compact}" $env))
          ($before (lean:stats $env))
          ($extend (lean:add $env "{compact}"))
          ($now (lean:theorem $env "th")))
     (Branches $ok $gone $bad $still-gone $again $before $extend
       (lean:same-declaration $id (lean:theorem $env "idProp"))
       (lean:hashes $now) (lean:axioms $now) (lean:stats $env))))
"""
        out = run_program(dialect, td / "branches.metta", program)
        hashes = f'(Statement "{ref["root_type_hash"]}") (Proof "{ref["root_proof_hash"]}")'
        assert out.count(f'(Checked (Root "th") {hashes}') == 2, (dialect, out)
        assert out.count('(Refused "th" "declaration not found in theory")') == 2, (dialect, out)
        assert out.count('(Refused "th" ') == 3, (dialect, out)
        yes = 'True' if dialect == 'he' else 'true'
        for word in ('(LeanStats (Declarations 1)', '(Added (Declarations 4)', f'{yes} (Hashes {hashes})',
                     '("P" "hP") (LeanStats (Declarations 5)'):
            assert word in out, (dialect, out)
    print("PASS temporary branches reopen names and proof obligations in both formats")


def check_empty_export(td):
    """A valid header-only export has zero declarations and is accepted; missing or empty headers are not."""
    fixtures = ROOT / "tests/lean/empty_export"
    right = fixtures / "right.ndjson"
    wrong = fixtures / "wrong.ndjson"
    zero = td / "zero.ndjson"
    zero.write_bytes(b"")

    ok = run_cetta(["--lang", "lean", "--profile", "open", right])
    assert ok.returncode == 0 and ok.stdout.strip() == "(lean:accepted 0 0)" and not ok.stderr, ok
    count = run_cetta(["--lang", "lean", "--profile", "open", "--count-only", right])
    assert count.returncode == 0 and count.stdout.strip() == "0" and not count.stderr, count
    report = explain("accepted", right, "--profile", "open")
    assert (report["checked"] == 0 and report["decl_count"] == 0 and report["line"] == 1
            and report["root"] is None and report["root_type_hash"] is None
            and report["root_proof_hash"] is None and report["axioms"] == []), report
    absent = run_cetta(["--lang", "lean", "--profile", "open", "--root", "Missing", right])
    assert absent.returncode == EXITS["fault"] and "requested root absent" in absent.stderr, absent

    compact = td / "empty.leanb"
    emitted = run_cetta(["--lang", "lean", "--emit-leanb", compact, right])
    assert emitted.returncode == 0 and emitted.stdout.strip() == "(lean:written 1)", emitted
    rechecked = run_cetta(["--lang", "lean", "--profile", "open", compact])
    assert rechecked.returncode == 0 and rechecked.stdout.strip() == "(lean:accepted 0 0)", rechecked

    bad = run_cetta(["--lang", "lean", "--profile", "open", wrong])
    assert bad.returncode == EXITS["rejected"] and "malformed export" in bad.stderr, bad
    empty = run_cetta(["--lang", "lean", "--profile", "open", zero])
    assert empty.returncode == EXITS["declined"] and "empty export" in empty.stderr, empty

    program = td / "empty_export.metta"
    for dialect in "petta", "he":
        out = run_program(dialect, program, f"""
!(import! &self lib_lean)
!(HeaderOnly (lean:check-file "{right}" open)
             (lean:check-file "{wrong}" open)
             (let $env (lean:environment "{right}" open)
               (Env (lean:stats $env) (lean:add $env "{right}"))))
""")
        for expected in ('(Checked (Root None) (Statement None) (Proof None) (Declarations 0) (Axioms ()))',
                         '(Refused ', '"malformed export"',
                         '(Env (LeanStats (Declarations 0) (Steps 1)) (Added (Declarations 0) (Verdicts ())))'):
            assert expected in out, (dialect, expected, out)
    print("PASS header-only zero-declaration exports accepted and malformed/empty rejected")


def main():
    check_ldd()
    with tempfile.TemporaryDirectory(prefix="cetta-lean-host-") as td:
        td = Path(td)

        def document(name, text):
            path = td / f"{name}.ndjson"
            path.write_text(text)
            return path

        closed = document("closed", GOOD_CLOSED_NDJSON)
        axioms = document("axioms", GOOD_PROP_NDJSON)
        bad = document("bad", BAD_PROOF_NDJSON)
        fragment = document("fragment", ADD_FRAG_NDJSON)
        invalid = document("invalid", INVALID_NDJSON)
        reference = check_command(td, closed, axioms, bad)
        check_empty_export(td)
        check_branch_reuse(td, closed)
        check_policies(td)
        check_names(td)
        check_refused_family(td)
        check_library(td, closed, axioms, bad, fragment, invalid, reference)
        check_interrupted(td, closed, axioms, invalid, explain("accepted", closed)["work"])
        check_nesting(td)


if __name__ == "__main__":
    main()
