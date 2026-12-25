"""Translate a slot among equal replies, with a direct list-index oracle."""
from itertools import product
from pathlib import Path
import subprocess

from check_sessions import nat

ROOT = Path(__file__).resolve().parents[2]


def word(xs):
    term = "(nil Nat)"
    for x in reversed(xs):
        term = f"(cons Nat {nat(x)} {term})"
    return term


def location(before, i, after):
    x = before[i]
    n = before[:i].count(x)
    hits = [j for j, v in enumerate(after) if v == x]
    return f"(At {hits[n]})" if n < len(hits) else f"(NoCandidate {nat(n)})"


def ranks(r):
    path = ROOT / "examples/relay/ranked_replies.metta"
    run = subprocess.run([r.binary, "--quiet", "--lang", "relay", str(path)],
                         text=True, capture_output=True, timeout=30, check=True)
    expected = ["(Answers ((Checked (Id Nat (succ zero) (succ zero)))))", "Rejected",
                "ChangedReply", "(At 2)", "zero", "(NoCandidate (succ zero))"]
    if run.stdout.splitlines() != [f"[{s}]" for s in expected]:
        raise AssertionError((run.stdout, run.stderr))
    r.count += len(expected)
    r.check("""
!(include "examples/relay/ranked_replies.metta")
!(let (Used $q $v $path) &event
    (rank:transfer &m &new (quote (Ref compare-nat)) (quote (Used $q (succ zero) $path))))
!(let (Used $q $v $path) &event
    (trail:by-position &m (quote (Used $q (succ zero) $path))))
!(let (Used $q $v $path) &event
    (rank:transfer &m (quote (Session Nat (fn i Unit) Nat (fn x Unit)
         (fn i (cons Unit () (nil Unit))) (Return (Access Nat) (fn i Unit) Nat zero) ()))
          (quote (Ref compare-nat)) &event))
""", "ChangedReply", "ChangedReply", "ChangedType", args=("--quiet",))
    setup = """!(import! &self lists (cons nil))
!(import-as! &self occurs hop)
!(import-as! &self mathematics math)
!(import! &self trail)
!(import! &self rank)
!(import! &self nat (compare-nat))
!(bind! &m (math:freeze))
(= (where-next $xs $v $index $ys)
   (let $old (hop:path Nat $v $xs $index)
     (case (rank:locate &m Nat (quote (Ref compare-nat)) $v $xs $old $ys)
       (((Mapped (Give $r $proof) $claim)
           (trail:by-position &m (quote (Used test $r $proof))))
        ($bad $bad)))))
"""
    menus = [xs for n in range(4) for xs in product((0, 1), repeat=n)]
    for xs in menus[1:]:
        forms = []
        want = []
        for i, x in enumerate(xs):
            for ys in menus:
                forms.append(f"!(where-next (quote {word(xs)}) (quote {nat(x)}) {i} (quote {word(ys)}))")
                want.append(location(xs, i, ys))
        r.check(setup + "\n".join(forms), *want, args=("--quiet",))
