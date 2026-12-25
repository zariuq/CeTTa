"""Certify that the law lists used by the examples are ground confluent, so
that ordered normal forms decide equality in their infinite models: the eight
plan laws (plans.metta) and the three chain laws (interface.metta, with the
fresh constants p and q that stand for "any input").

The producer (ordered_cert_engine) is untrusted and only read, not changed.
The verdict comes from the existing checker ordered_completion_cert.metta,
run in a fresh process that loads the two checker files and nothing else.

usage: python3 -B plan_model.py
"""
import pathlib
import subprocess
import sys
import tempfile

import os
from runner import ROOT as RELAY, BIN as CETTA, example, exact
ROOT = pathlib.Path(os.environ.get("METTAPEDIA", RELAY.parents[1] / "Mettapedia")) / "metta/saturated_models"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT))
import ordered_cert_engine as engine                      # noqa: E402
from vampire_extract import App, Const, EqLit, Var        # noqa: E402


x, y, z = Var("X"), Var("Y"), Var("Z")
done, ask, act = Const("done"), Const("ask"), Const("act")
then = lambda a, b: App("then", (a, b))
both = lambda a, b: App("both", (a, b))
LAWS = [
    (then(done, x), x), (then(x, done), x),
    (then(then(x, y), z), then(x, then(y, z))),
    (both(done, x), x), (both(x, done), x), (both(x, y), both(y, x)),
    (both(both(x, y), z), both(x, both(y, z))),
    (both(x, both(y, z)), both(y, both(x, z))),
]
# Three pairs that must stay different in the model.
APART = [(ask, then(ask, ask)), (then(ask, act), then(act, ask)), (act, then(ask, act))]
# The order of relay_proof: weight one everywhere, earlier symbols greater.
ORDER = engine.KBOSpecPy(1, {s: 1 for s in ("both", "then", "act", "ask", "done")},
                         ("both", "then", "act", "ask", "done"))


def check(packet):
    code = "\n".join([(ROOT / "trs_model.metta").read_text(),
                      (ROOT / "ordered_completion_cert.metta").read_text(), packet])
    with tempfile.NamedTemporaryFile("w", suffix=".metta") as f:
        f.write(code)
        f.flush()
        run = subprocess.run([CETTA, "--quiet", "--lang", "petta", f.name],
                             capture_output=True, text=True, timeout=600, check=True)
    if run.stderr or not run.stdout.strip():
        raise ValueError((run.stdout[:240], run.stderr[:240]))
    return run.stdout.strip()


def clauses(laws, apart):
    return [(EqLit(True, a, b),) for a, b in laws] + [(EqLit(False, a, b),) for a, b in apart]


def relay_term(t):
    if isinstance(t, Var):
        return "$" + t.name
    if isinstance(t, Const):
        return t.name
    return "(" + t.func + " " + " ".join(map(relay_term, t.args)) + ")"


def match_source(world, text, laws, operations):
    # The law list in the client is supplied separately. Compare the
    # closed clauses, not variable spelling or sampled normal forms.
    equations = " ".join(f"((Pos (eq {relay_term(l)} {relay_term(r)})))" for l, r in laws)
    source = text + f"""
!(let (World (Signature $fs $ps) $see $laws) ({world})
   (and (== $fs (quote {operations})) (== (cl:pack $laws) (cl:pack (quote ({equations}))))))
"""
    exact(world + " ordered input", source, ["[True]"])


def certify(name, laws, apart, order, false_claim):
    packet, info = engine.build_occ_certificate(clauses(laws, apart), laws, order, fuel=80)
    print(f"{name}: producer {info}")
    if not packet:
        raise ValueError(f"{name}: missing certificate")
    verdict = check(packet)
    if len(verdict.splitlines()) != 1 or not verdict.startswith("(Accepted"):
        raise ValueError(f"{name}: {verdict[:300]}")
    print(f"{name}: checker  {verdict[:300]}")
    bad, _ = engine.build_occ_certificate(clauses(laws, apart + [false_claim]), laws, order, fuel=80)
    refusal = check(bad)
    if len(refusal.splitlines()) != 1 or not refusal.startswith("(Rejected"):
        raise ValueError(f"{name}: expected rejection, got {refusal[:300]}")
    print(f"{name}: control, equal pair claimed different: {refusal[:300]}")
    return packet


if __name__ == "__main__":
    match_source("plans", """!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import! &self observed-types (is?))
""" + example("plan_world"),
                 LAWS, "((both 2) (then 2) (act 0) (ask 0) (done 0))")
    match_source("chain", example("interface").split("!(rule?")[0],
                 LAWS[:3], "((then 2) (q 0) (p 0) (done 0))")
    certify("plans", LAWS, APART, ORDER, (ask, then(done, ask)))
    less, why = engine.build_occ_certificate(clauses(LAWS, APART), LAWS[:-1], ORDER, fuel=80)
    if less is not None and not check(less).startswith("(Rejected"):
        raise ValueError("unclosed system accepted")
    print("plans: last law removed:", why if less is None else "rejected")
    p, q = Const("p"), Const("q")
    names = ("then", "q", "p", "done")
    certify("chain", LAWS[:3], [(p, then(p, p)), (then(p, q), then(q, p))],
            engine.KBOSpecPy(1, {s: 1 for s in names}, names), (then(then(p, done), q), then(p, q)))
