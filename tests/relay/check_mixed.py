"""Cross the Relay / merged ATP boundary in both directions."""
from argparse import ArgumentParser
import json
from pathlib import Path
import random
import sys
import tempfile

from check_views import parse

from conformance import Relay

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/support"))
import check_atp_superposition as atp

HEADER = """!(import! &self relay (reverse))
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self saturation gc)
!(import! &self mixed)
!(bind! &sig (quote (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (r 1)))))
"""
QUIET = ("--quiet",)


def selected_answer(r):
    # Transport just the selected ground problem through the merged file
    # producer. No derivation, substitution or choice of answer in Python.
    source = (ROOT / "examples/relay/mixed_proof.metta").read_text().split("; The solver")[0]
    source += "\n!(bind! &selected (mixed:select &sig &roots &prefix (4 3 2)))\n"
    issued = r.execute(source + "!(let $q &selected $q)", "--quiet")
    issued.check_returncode()
    ticket = issued.stdout.splitlines()[-1]
    if not (ticket.startswith("[(Selection ") and ticket.endswith(")]")):
        raise AssertionError(ticket)
    _, _, ids, rows = parse(ticket[1:-1])
    if ids != (4, 3, 2):
        raise AssertionError(ids)

    def term(node):
        head, *args = node if isinstance(node, tuple) else (node,)
        if head not in {"a", "g", "p", "t"}:
            raise ValueError(head)
        return head + ("(" + ",".join(map(term, args)) + ")" if args else "")

    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "focus.p"
        clauses = []
        for i, (tag, width, row) in enumerate(rows):
            if (tag, width) != ("Contextual", 0):
                raise AssertionError(row)
            body = " | ".join({"Pos": "", "Neg": "~"}[sign] + term(atom) for sign, atom in row)
            clauses.append(f"cnf(row{i},axiom,({body})).")
        path.write_text("\n".join(clauses) + "\n")
        target = atp.certificate(Path(r.binary), path, "none none", 150)
        if target is None:
            raise AssertionError("no response to selected obligation")
    return source + f"!(bind! &answer (quote {atp.display(target)}))\n"


def handoff(r):
    code = selected_answer(r) + """
!(let (Imported $ls $end) (mixed:attach &sig &roots &prefix &selected &answer 5000000)
    (Joined (== (car-atom $ls) (car-atom &prefix)) $end (check:refutation &sig &roots $ls)
       (mixed:replay &sig &roots $ls $end (mixed:export &sig &roots $ls $end 5000000) 5000000)))
!(mixed:attach &sig &roots () &selected &answer 5000000)"""
    p = r.execute(code, "--quiet")
    p.check_returncode()
    if p.stdout.splitlines()[-2:] != ["[(Joined True 6 Accepted (Checked Superposition))]",
                                    "[(Rejected selection)]"]:
        raise AssertionError((p.stdout[-500:], p.stderr[:200]))
    r.count += 2


def exchange(r):
    """The ATP supplies a candidate, not the statement or a trusted verdict."""
    for name, policy in atp.INPUTS:
        path = ROOT / "tests/atp" / (name + ".p")
        target = atp.certificate(Path(r.binary), path, policy, 150)
        if target is None:
            raise AssertionError(f"search did not return a proof for {name}")
        # Relay reads the original TPTP separately. Preserve the submitted
        # occurrence order and variable scopes, including vanishing variables.
        src = f"""!(import-as! &self clause-check check)
!(import! &self mixed)
!(import! &self cnf)
!(import-as! &self lib_tptp tptp)
!(bind! &reader (tptp:open-reader strict))
!(bind! &problem (cnf:problem &reader {json.dumps(path.read_text())}))
!(bind! &query (quote {atp.display(target)}))
!(let (Problem $sig $roots) &problem
    (let (Imported $lines $end) (mixed:receive $sig $roots &query 30000000)
       (let $packet (mixed:export $sig $roots $lines $end 30000000)
          (Both (check:refutation $sig $roots $lines)
                (mixed:replay $sig $roots $lines $end $packet 30000000)))))
!(let (Problem $sig $roots) &problem
    (mixed:receive $sig $roots &query 0))
!(let (Problem $sig $roots) &problem
    (case (mixed:receive $sig (cons-atom () $roots) &query 30000000)
      (((Rejected $why) refused) ($other $other))))"""
        r.check(src, "(Both Accepted (Checked Superposition))", "(Pending budget)", "refused", args=QUIET)


def roundtrip(r, roots, rules):
    source = HEADER + f"!(bind! &roots (quote {roots}))\n"
    prior = "()"
    for j, rule in enumerate(rules):
        source += f"!(bind! &p{j} (let (Extended $xs $e) (mixed:submit &sig &roots {prior} {rule}) $xs))\n"
        prior = f"&p{j}"
    source += f"""
!(bind! &end (+ (size-atom &roots) {len(rules)-1}))
!(bind! &lines {prior})
!(bind! &packet (mixed:export &sig &roots &lines &end 5000000))
!(let (Imported $ls $end) (mixed:import &sig &roots decreasing &packet 5000000)
    (RoundTrip (== $ls &lines) (== $end &end) (check:refutation &sig &roots $ls)))
!(mixed:export &sig &roots &lines (- &end 1) 5000000)
!(mixed:replay &sig &roots &lines &end &packet 0)
!(let (Article $src $q (ByProof $site ($head $term) $fields)) &packet
     (let* (($cut (cons-atom (car-atom $term) (cdr-atom (cdr-atom $term))))
            ($bad (ByProof $site ($head $cut) $fields)))
        (mixed:replay &sig &roots &lines &end (Article $src $q $bad) 5000000)))
"""
    r.check(source, "(RoundTrip True True Accepted)", "Rejected", "(Pending budget)",
            "(Rejected article)", args=QUIET)

def families(r):
    for roots, rules in [
        ("(((Pos (p (f $x))) (Neg (p $x))) ((Pos (p a))) ((Neg (p (f (f a))))))",
         ["(Resolve 0 0 0 1)", "(Resolve 1 0 3 0)", "(Resolve 4 0 2 0)"]),
        ("(((Pos (p $x)) (Pos (t $y))) ((Neg (p $u))) ((Neg (t a))))",
         ["(Resolve 0 0 1 0)", "(Resolve 3 0 2 0)"]),
        ("(((Pos (p $x)) (Pos (p a))) ((Neg (p a))))",
         ["(Factor 0 0 0)", "(Resolve 2 0 1 0)"]),
        ("(((Neg (eq $x a))))",
         ["(Delete 0 0)"]),
        ("(((Pos (eq $x a)) (Pos (eq b a))) ((Neg (eq b a))))",
         ["(Merge 0 0 forward 0 forward)", "(Delete 2 0)", "(Resolve 3 0 1 0)"]),
        ("(((Pos (eq (f $x) $x))) ((Pos (q (g (f $x)) $x))) ((Neg (q (g a) a))))",
         ["(Super decreasing 0 0 forward 1 0 (1 1))", "(Resolve 3 0 2 0)"]),
    ]:
        roundtrip(r, roots, rules)



def semantic_cases(r):
    # Two distinct constants suffice to separate different ground uses.
    # Check every predicate assignment independently of unification.
    rng = random.Random(563)
    for first in ("p", "t"):
        second = "t" if first == "p" else "p"
        for a in range(2):
            for b in range(2):
                answers, queries = [], []
                for i in range(8):
                    x, y = "ab"[a], "ab"[b]
                    pos, other, flip = i & 1, (i >> 1) & 1, i >> 2
                    pair = ["Neg", "Pos"]
                    literals = [f"({pair[pos]} ({first} $v))", f"({pair[other]} ({second} $v))"]
                    if flip:
                        literals.reverse()
                    roots = (f"(({' '.join(literals)}) (({pair[1-pos]} ({first} {x}))) "
                             f"(({pair[1-other]} ({second} {y}))))")
                    step = f"0 {flip} 1 0" if rng.randrange(2) else f"1 0 0 {flip}"
                    proof = (f"((Line (Resolve {step}) (Contextual 0 (({pair[other]} ({second} {x}))))) "
                             "(Line (Resolve 3 0 2 0) (Contextual 0 ())))")
                    queries.append(f"!(check:refutation &sig (quote {roots}) (quote {proof}))")
                    sat = False
                    for mask in range(16):
                        p, q = [(mask >> j) & 1 for j in range(2)], [(mask >> j) & 1 for j in (2, 3)]
                        sat |= (p[a] != pos and q[b] != other and
                                all(p[j] == pos or q[j] == other for j in range(2)))
                    answers.append("Rejected" if sat else "Accepted")
                r.check(HEADER + "\n".join(queries), *answers, args=QUIET)


def edits(r):
    r.check(HEADER + """!(bind! &roots (quote (((Pos (p $x)) (Pos (p $x))) ((Neg (p a))))))
!(bind! &tail (quote (Line (Resolve 2 0 1 0) (Contextual 0 ()))))
!(bind! &first (quote (Line (Factor 0 0 0) (Contextual 1 (lam ((Pos (p (idx 0)))))))))
!(bind! &lines (&first &tail))
!(import-as! &self receipts proof)
!(bind! &r (proof:admit))
!(bind! &p (quote (Refl (succ zero))))
!(bind! &T (quote (Id Nat (succ zero) (succ zero))))
!(bind! &q (proof:request &p &T))
!(proof:replay &r &p &T &q)
!(mixed:replay &sig &roots &lines 3 &q 5000000)""",
            "(Accepted 7 3)", "(Rejected question)", args=QUIET)
    r.check(HEADER + """!(bind! &roots (quote (((Pos (p $x)) (Pos (p a))) ((Neg (p $x)) (Neg (p a))))))
!(bind! &a (quote (Line (Factor 0 0 0) (Contextual 0 ((Pos (p a)))))))
!(bind! &b (quote (Line (Factor 1 0 0) (Contextual 0 ((Neg (p a)))))))
!(bind! &c (quote (Line (Resolve 2 0 3 0) (Contextual 0 ()))))
!(bind! &p (mixed:export &sig &roots (&a &b &c) 4 5000000))
!(mixed:splice &sig &roots (&a &b) (&b &a) (0 1 2 3) (&c))
!(let (Revised $ls $ids ()) (mixed:splice &sig &roots (&a &b) (&b &a) (0 1 3 2) (&c))
    (Moved (index-atom $ls 2) (check:refutation &sig &roots $ls)
      (mixed:replay &sig &roots $ls 4 &p 5000000)))""",
            "(Rejected correspondence)",
            "(Moved (Line (Resolve 3 0 2 0) (Contextual 0 ())) Accepted (Rejected question))",
            args=QUIET)
    r.check(HEADER + """!(bind! &roots (quote (((Pos (p $x)) (Pos (p $x))) ((Neg (p a))))))
!(bind! &tail (quote (Line (Resolve 2 0 1 0) (Contextual 0 ()))))
!(bind! &first (quote (Line (Factor 0 0 0) (Contextual 1 (lam ((Pos (p (idx 0)))))))))
!(bind! &lines (&first &tail))
!(bind! &other ((Line (Factor 0 1 0) (index-atom &first 2)) &tail))
!(bind! &packet (mixed:export &sig &roots &lines 3 5000000))
!(check:refutation &sig &roots &other)
!(mixed:replay &sig &roots &other 3 &packet 5000000)
!(mixed:replay &sig &roots &lines 3 &packet 5000000)
!(mixed:replay &sig &roots (reverse &lines) 3 &packet 5000000)
!(mixed:replay &sig &roots &lines 2 &packet 5000000)
!(mixed:submit &sig &roots () (Resolve 0 0 5 0))
!(mixed:submit &sig &roots () (Resolve 5 0 1 0))
!(mixed:submit &sig &roots () (Factor 0 0 1))
!(mixed:revise &sig &roots &lines &roots (0 0))
!(mixed:ask &sig &roots () resolution (1 2) (Contextual 0 ()))
!(mixed:ask &sig &roots () resolution (0) (Contextual 1 (lam ())))
!(mixed:ask &sig &roots () resolution (0) (Contextual 0 ((Pos (p a b)))))
!(mixed:resume &sig &roots gc:oldest 2 (mixed:ask &sig &roots () resolution () (Contextual 0 ())))
!(let (Task $q (Frontier $m $s $a (Pool $h $j $l $d)))
    (mixed:ask &sig &roots () resolution (0) (Contextual 0 ()))
   (mixed:resume &sig &roots gc:oldest 1 (Task $q (Frontier $m $s (7) (Pool $h $j $l $d)))))
!(mixed:replay (Signature ((f 1) (g 1) (a 0) (b 0)) ((r 1) (q 2) (t 1) (p 1))) &roots &lines 3 &packet 5000000)
!(mixed:replay (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1) (q 2) (t 1) (s 1))) &roots &lines 3 &packet 5000000)
!(mixed:export (Signature ((f 1) (g 1) (a 0) (a 0)) ((p 1))) &roots &lines 3 5000000)
!(mixed:replay &sig &roots &lines 3 (Model 1 () ()) 5000000)""",
            "Accepted", "(Rejected question)", "(Checked Superposition)",
            "(Rejected input)", "(Rejected input)", *["(Rejected step)"] * 3,
            "(Rejected correspondence)", "InvalidSelection", "(Rejected prefix)",
            "(Rejected prefix)", "(Open (Contextual 0 ()))", "(Rejected frontier)",
            "(Rejected question)", "(Rejected question)", "Rejected", "(Rejected packet)",
            args=QUIET)
    r.check(HEADER + """!(bind! &roots (quote (((Pos (eq (f $x) $x))) ((Pos (p (g (f a))))) ((Neg (p (g a)))))))
!(bind! &one (quote (Line (Super decreasing 0 0 forward 1 0 (1 1)) (Contextual 0 ((Pos (p (g a))))))))
!(bind! &last (quote (Line (Resolve 3 0 2 0) (Contextual 0 ()))))
!(bind! &lines (&one &last))
!(bind! &packet (mixed:export &sig &roots &lines 4 5000000))
!(mixed:import &sig &roots either &packet 5000000)
!(mixed:replay &sig &roots ((Line (Super decreasing 0 0 backward 1 0 (1 1)) (index-atom &one 2)) &last) 4 &packet 5000000)
!(mixed:replay &sig &roots ((Line (Super decreasing 0 0 forward 1 0 (0)) (index-atom &one 2)) &last) 4 &packet 5000000)
!(mixed:replay &sig &roots ((Line (index-atom &one 1) (Contextual 0 ((Neg (p (g a)))))) &last) 4 &packet 5000000)
!(mixed:replay &sig &roots ((Line (index-atom &one 1) (Contextual 1 (lam ((Pos (p (g a))))))) &last) 4 &packet 5000000)
!(let (Article $src $question $receipt) &packet
     (mixed:replay &sig &roots &lines 4 (Article $src $question (derivation)) 5000000))""",
            "(Imported ((Line (Super either 0 0 forward 1 0 (1 1)) (Contextual 0 ((Pos (p (g a)))))) "
            "(Line (Resolve 3 0 2 0) (Contextual 0 ()))) 4)",
            *["(Rejected input)"] * 4, "(Rejected article)", args=QUIET)
    r.check("""!(import! &self mixed)
!(bind! &sig (quote (Signature ((f 1) (g 1) (a 0) (b 0)) ((p 1)))))
!(bind! &roots (quote (((Pos (p (g $x)))) ((Neg (p $x)) (Pos (p (f $x)))))))
!(bind! &prefix (let (Extended $p $c) (mixed:submit &sig &roots () (Resolve 0 0 1 0)) $p))
!(let $p &prefix $p)
!(mixed:branches &sig &roots &prefix (quote
   ((Branch (((Neg (p (f (g a)))))) ((Line (Resolve 2 0 3 0) (Contextual 0 ()))) 4)
    (Branch (((Neg (p (f (g b)))))) ((Line (Resolve 2 0 3 0) (Contextual 0 ()))) 4)
    (Branch (((Neg (p (f b))))) ((Line (Resolve 2 0 3 0) (Contextual 0 ()))) 4))))""",
            "((Line (Resolve 0 0 1 0) (Contextual 1 (lam ((Pos (p (f (g (idx 0))))))))))",
            "((Refuted 4) (Refuted 4) (Rejected step))", args=QUIET)


def example(r):
    source = (ROOT / "examples/relay/mixed_proof.metta").read_text() + """
!(fm:check &sig &new (Model 2 ((f (0 0)) (g (0 0)) (a (0)) (b (1)))
           ((p (False True)) (q (False False False False)) (t (True False)) (r (False False)))))
!(mixed:resume &sig &new gc:oldest 2 (let (Paused $task) &pause $task))
!(mixed:resume &sig &roots no-such-strategy 2 &ask)
!(mixed:export &sig &roots &lines 6 0)
!(let (Article $src $q $proof) &packet
     (mixed:replay &sig &roots &lines 6 (Article $src (refutes ("Start") ("Conclude" ("Z"))) $proof) 5000000))
"""
    r.check(source,
            "(Opening ((Line (Super decreasing 0 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a))) (Pos (t a)))))) (Contextual 0 (Instance ((Neg (p (g a))) (Pos (t a))) ((a) ()) (((Pos (clauses::eq (f a) (g a))) (Pos (t a))) ((Neg (p (f a))))))))",
            "Incomplete",
            "(Paused after-one)",
            "(Discharged (Contextual 0 ((Neg (p (g a))))) (Line (Resolve 4 1 3 0) (Contextual 0 ((Neg (p (g a)))))))",
            "Accepted",
            "(Checked Superposition)",
            "(Recovered 6 True)",
            "Accepted",
            "Accepted",
            "(Rejected question)",
            "(AfterInsertion (1 2 3 4 5 6 7) Accepted)",
            "(Revised ((Line (Super decreasing 0 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a))) (Pos (t a)))))) (0 1 2 Gone 4 Gone Gone) ((Missing 5 (3)) (Missing 6 (5))))",
            "Rejected",
            "(Revised ((Line (Super decreasing 0 0 forward 1 0 (1)) (Contextual 0 ((Neg (p (g a))) (Pos (t a)))))) (0 1 2 Gone 4 Gone Gone) ((Missing 5 (3)) (Missing 6 (5))))",
            "Accepted",
            "(Satisfies 5)",
            "(Falsified 1 5)",
            "(Reattached True (0 1 2 3 Gone 5 6) Accepted)",
            "(Generalized ((Line (Resolve 0 0 1 0) (Contextual 1 (lam ((Pos (t (idx 0)))))))) (Contextual 2 (lam (lam (Instance ((Pos (t (idx 1)))) (((idx 1) (idx 0)) ((idx 1) (idx 0))) (((Pos (q (idx 1) (idx 0))) (Pos (t (idx 1)))) ((Neg (q (idx 1) (idx 0))))))))))",
            "(Checked Superposition)", "(Falsified 1 5)", "(Rejected history)",
            "(InvalidSelection (no-such-strategy 0 ((Job 3 3) (Job 4 7))))",
            "(Pending budget)", "(Rejected question)", args=QUIET)


class Mixed(Relay):
    # A full round trip includes both native readers and the PeTTa producer.
    def execute(self, source, *args, timeout=180):
        return super().execute(source, *args, timeout=timeout)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "cetta")
    r = Mixed(parser.parse_args().binary)
    semantic_cases(r)
    edits(r)
    example(r)
    families(r)
    handoff(r)
    exchange(r)
    print(f"PASS: {len(atp.INPUTS)} ATP imports; {r.count} mixed proof observations")


if __name__ == "__main__":
    main()
