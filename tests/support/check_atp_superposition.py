#!/usr/bin/env python3
"""Check given-clause refutations in the compiled superposition calculus."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "examples/atp"
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from guest_derivations import compile_source, display, forms, invoke

INPUTS = [
    ("problems/superposition_unit", "kbo negative"),
    ("problems/renaming_two_steps", "kbo negative"),
    ("problems/factoring_two_clauses", "none none"),
    ("certificates/equality_resolution_variable", "kbo negative"),
    ("certificates/every_element_is_a", "kbo negative"),
    ("certificates/every_element_is_a_turned", "kbo negative"),
    ("certificates/superposition_from_nonunit", "kbo negative"),
    ("certificates/superposition_into_nonunit", "none none"),
    ("certificates/chain_10", "kbo negative"),
    ("certificates/vanishing_variable", "kbo negative"),
    ("certificates/quoted_name", "kbo negative"),
    ("problems/commutativity_rewrite", "kbo negative"),
]


def certificate(binary, path, policy, budget, library=None):
    root = f"(TPTP:LibraryRoot {json.dumps(str(library))})" if library else "TPTP:NoLibraryRoot"
    program = f"""!(import! &self ./examples/atp/superposition_query.metta)
!(import! &self ./examples/atp/tptp_resolution/trace_check.metta)
!(case (gcc:certify {json.dumps(str(path))} {root} (lightest {policy}) {budget})
   (((Certified $problem $proof)
      (let $check (tptp-resolution-example:check:certificate $problem $proof)
         (Result $check (sp:query $problem $proof))))
    ($reason $reason)))
"""
    proc = subprocess.run([binary, "--lang", "petta", "-e", program], check=True,
                          capture_output=True, text=True, cwd=ROOT)
    if proc.stderr:
        raise RuntimeError(proc.stderr[:240])
    first, second, result = forms(proc.stdout)
    if first != "true" or second != "true":
        raise RuntimeError(proc.stdout[:140])
    if result == ("NoCertificate", ("NotRefuted", "out-of-fuel")):
        return None
    if result[:2] != ("Result", ("FOCheck.Verified",)) or result[2][:2] != ("query", "refutes"):
        raise ValueError((path, str(result)[:160]))
    return result[2]


def verify(binary, program, data, expected, label):
    request = display(data)
    # This finite replay visits earlier rows and strictly smaller paths,
    # lists or proposal bodies. Incomplete answers never count as refusals.
    responses = invoke(binary, 256 * (len(program) + len(request)), label,
                       input=program + "\n" + request + "\n")
    answers = [s for s in responses if s.startswith("(queried ")]
    if answers != [f"(queried {data[1]} {expected})"]:
        raise AssertionError((label, answers, responses[-1:][0][:180] if responses else ""))
    return {m[1] for s in responses if (m := re.match(r"\(evidence \d+ (\w+) ", s))}


def mutant(action):
    tag = action[0]
    if tag == '"Resolve"':
        return tag, action[1], action[1]
    if tag == '"Superpose"':
        # The atom itself cannot be the term occurrence to rewrite.
        return (*action[:-1], ('"Stop"',))
    if tag == '"Factor"':
        return tag, action[1], action[1][2]
    if tag == '"EqFactor"':
        return tag, action[1], action[2], action[1][2], action[4]
    if tag == '"EqResolve"':
        parent = action[1]
        return tag, (*parent[:2], ('"S"', parent[2]), parent[3])
    raise ValueError(tag)


def invalid_proposals(proof):
    # Test each proposal directly in its own prefix. A refusal must arise
    # at this inference, independently of whether a later step uses it.
    _, _, store, article = proof
    while article[0] == '"Add"':
        _, proposal, claim, article = article
        term, binders = proposal, []
        while term[0] in ('"Generalize"', '"Auxiliary"'):
            binders.append(term[0])
            term = term[1][1]
        if term[0] != '"Step"':
            raise ValueError(term[0])
        act = term[1]
        broken = ('"Step"', mutant(act))
        for binder in reversed(binders):
            broken = (binder, ("lam", broken))
        yield act[0], ("query", "justifies", store, proposal, claim), (
            "query", "justifies", store, broken, claim)
        store = ('"Entry"', claim, store)


def pin_parameter(term):
    """Replace one occurrence of the innermost parameter by a closed term."""
    if term == "^0":
        return ('"Fun"', ('"Z"',), ('"Nil"',))
    if isinstance(term, tuple):
        for i, t in enumerate(term):
            pinned = pin_parameter(t)
            if pinned != t:
                return (*term[:i], pinned, *term[i + 1:])
    return term


def run(binary, theory, library):
    evidence, mutations, binders = set(), set(), set()
    for name, policy in INPUTS:
        proof = certificate(binary, ROOT / "tests/atp" / (name + ".p"), policy, 150)
        if proof is None:
            raise AssertionError(name)
        evidence.update(verify(binary, theory, proof, "answered", name))
        for kind, step, bad in invalid_proposals(proof):
            if kind not in mutations:
                verify(binary, theory, step, "answered", name)
                verify(binary, theory, bad, "refused", name)
                mutations.add(kind)
            proposal, claim = step[3:]
            binder = proposal[0]
            if binder in binders:
                continue
            if binder == '"Generalize"' and pin_parameter(claim) != claim:
                forged = (*step[:-1], pin_parameter(claim))
            elif (binder == '"Auxiliary"' and kind == '"Resolve"'
                  and display(proposal).count("^0") >= 2):
                forged = (*step[:3], pin_parameter(proposal), claim)
            else:
                continue
            verify(binary, theory, step, "answered", name)
            verify(binary, theory, forged, "refused", name)
            binders.add(binder)
    required = {"Resolution", "Factoring", "Superposition", "EqualityResolution",
                "EqualityFactoring", "Parametric", "Local"}
    if not required <= evidence or len(mutations) != 5 or len(binders) != 2:
        raise AssertionError((required - evidence, mutations, binders))
    print(f"PASS: {len(INPUTS)} GSLT refutations, five forged inferences and two broken bindings")
    if library:
        manifest = ROOT / "benchmarks/atp/cnf.txt"
        for line in manifest.read_text().splitlines():
            if line.startswith("test "):
                name = line.split()[1]
                path = library / "Problems" / name[:3] / (name + ".p")
                proof = certificate(binary, path, "kbo negative", 64, library)
                if proof is None:
                    print(name, "out-of-fuel")
                else:
                    verify(binary, theory, proof, "answered", name)
                    print(name, "checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--tptp", type=Path, help="also replay the held-out CNF problems")
    args = parser.parse_args()
    binary = args.binary.resolve()
    with tempfile.TemporaryDirectory(prefix="cetta-superposition-") as directory:
        theory = compile_source(binary, BASE / "Superposition.module", Path(directory))
        run(binary, theory, args.tptp.resolve() if args.tptp else None)
