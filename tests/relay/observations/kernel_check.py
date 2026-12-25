"""Have the Lean kernel re-check the generated evidence, independently of Relay.

The library's declarations and claims are read back from the installed Relay
module and sent, as data, to the existing reviewer scripts/relay_kernel.lean.
It rebuilds the inductive types and definitions in an empty Lean environment
and asks the Lean kernel. Three forged articles must fail.

usage: PYTHONPATH=RELAY/python python3 -B kernel_check.py
"""
import os
import shlex
import pathlib
from runner import example
import time

from cetta import Engine, Symbol as S
from cetta.conversion import KernelReview

LEAN = pathlib.Path(os.environ["RELAY_LEAN_ROOT"]).resolve()


def setup(text):
    """The world and programs of evidence.metta without its questions."""
    keep, skip = [], False
    for line in text.splitlines():
        if line.startswith("; Controls"):
            break
        if not line.startswith("!(prove"):
            keep.append(line)
    return "\n".join(keep)


def article(e, call):
    """(Kernel DECLARATIONS (Has TERM CLAIM)) from the installed module."""
    e.eval(f"(bind! &e {call})")
    e.eval("(bind! &m (let (Evidence $a $doc $t $c) &e (module:install $doc)))")
    answer, = e.eval("(let (Evidence $a $doc $t $c) &e $a)").to_python()
    reply, = e.eval("(module:query &m (quote (type:declarations)))").to_python()
    question, = e.eval("(let (Evidence $a $doc $t $c) &e (quote (Has $t $c)))").to_python()
    return answer, (S("Kernel"), reply[1][0], question)


def swap(t, old, new):
    if t == old:
        return new
    return tuple(swap(x, old, new) for x in t) if isinstance(t, tuple) else t


if __name__ == "__main__":
    with Engine(language="relay") as e:
        e.run(setup(example("evidence")))
        e.eval("(import! &self observed-evidence (lawful-evidence subtype-evidence typed-evidence))")
        reader = KernelReview(e, [*shlex.split(os.environ.get("RELAY_LEAN_COMMAND", "lake env lean")),
                                  "--run", "scripts/relay_kernel.lean"], "kernel", cwd=LEAN)
        rows = []
        for call in ["(lawful-evidence (plans))",
                     "(typed-evidence (plans) careful Consented Consented)",
                     "(typed-evidence (plans) hurry (And Consented (Not Asks)) Consented)",
                     "(typed-evidence (plans) hurry Consented Consented)",
                     "(subtype-evidence (plans) Consented Asks)"]:
            answer, a = article(e, call)
            rows.append((call, answer, a, "KernelTranslated"))
        # Demand the receiver's full type and declaration environment.
        # The supplied proof is the only part spliced into this request.
        goals = [
            "(Pi x Value (Pi y Value (Pi p (Same x y) (Id State (Ref look x) (Ref look y)))))",
            "(Pi v Value (Pi h (Ref from (Ref look v)) (Ref into (Ref look (Ref run v)))))",
            "(Pi v Value (Pi h (Ref from (Ref look v)) (Ref into (Ref look (Ref run v)))))",
            "(Sigma v Value (Sigma yes (Ref from (Ref look v)) (Pi no (Ref into (Ref look (Ref run v))) Never)))",
            "(Sigma v Value (Sigma yes (Ref from (Ref look v)) (Pi no (Ref into (Ref look v)) Never)))",
        ]
        for (_, _, a, _), goal in zip(rows, goals, strict=True):
            expected, = e.eval(f"(quote {goal})").to_python()
            if a[2][2] != expected:
                raise ValueError(f"not the requested claim: {goal}, got {a[2][2]}")
        # Keep the conclusion's syntax, substitute a different world.
        # Replay against the requested from/into predicates, not the
        # environment that witnessed the exception in the other direction.
        _, reverse = article(e, "(subtype-evidence (plans) Asks Consented)")
        if reverse[2][2] != rows[4][2][2][2] or reverse[1] == rows[4][2][1]:
            raise ValueError("swapped world did not separate the statements")
        rows.append(("wrong environment", "forged",
                     (S("Kernel"), rows[4][2][1], reverse[2]), "Unresolved"))
        # The exception for hurry, claimed at a plan that is no exception.
        call, _, a, _ = rows[3]
        rows.append((call + " at `ask`", "forged",
                     (*a[:2], swap(a[2], (S("then"), S("ask"), S("act")), S("ask"))), "Unresolved"))
        # The proof about careful, claimed for a careful that hurries.
        ds = rows[1][2][1]
        pick, = [r for r in ds[1:] if r[1] == S("pick.then")]
        arm = lambda i: (S("Lam"), S("Value"), (S("Lam"), S("Value"), (S("idx"), i)))
        first = swap(pick, arm(0), arm(1))
        assert first != pick
        rows.append((rows[1][0] + ", always side by side", "forged",
                     (S("Kernel"), tuple(first if r == pick else r for r in ds), rows[1][2][2]),
                     "Unresolved"))
        start = time.time()
        result, = reader.verify(e, [r[2] for r in rows]).to_python()
        took = time.time() - start
        ok = True
        if not (isinstance(result, tuple) and result[0] == S("Audited")):
            raise SystemExit(f"no verdict: {str(result)[:300]}")
        for (call, answer, a, want), receipt in zip(rows, result[2], strict=True):
            got = receipt[2].name if isinstance(receipt, tuple) else str(receipt)
            ok &= got == want
            print(f"{'ok ' if got == want else 'BAD'} {got:17} {len(a[1]) - 1:3} declarations  {call}")
        print(f"{'all as expected' if ok else 'MISMATCH'}, {took:.1f} s in the Lean process")
        raise SystemExit(0 if ok else 1)
