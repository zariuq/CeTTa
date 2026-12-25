"""Cross the operational, dependent and set readings in one Relay session."""
from itertools import product
from pathlib import Path
import random

from check_ambient import term

ROOT = Path(__file__).resolve().parents[2]


def notebook(r):
    r.check((ROOT / "examples/relay/trinity_readings.metta").read_text(),
            "(Append (Sequence (2 1 1 3 0)) Checked True True False)",
            "(Binary (Paused 2 16) (Explained 65 6) 6 True Rejected Checked)",
            "(Published 1 1 (1 1 1) (1 1 1))",
            "(Hop (1 1 2) (Position 0) (Position 1))",
            "(Revised (1 2) True (Withdrawn (0 0 1)) Rejected (Position 0))",
            "(Counter (Agrees 3) (Unobserved 3) (Window 10 (0 1 1)) (Page ((3 3) (4 4)) more))",
            "(Signals (UnequalAt 0) (Window 7 (4 0)) (Window 7 (4 1)) "
            "(AgreeThrough 6) (DifferentAt 7) (DifferentAt 7))",
            "(Enclosure (Checked HOTG) (UniverseIn UniverseClosed ClosedPower) "
            "Checked (Checked Dependent))",
            "(Reversal (Sequence (1 1 2)) True True Checked Rejected True)",
            args=("--quiet",))


def batch(r, source, pairs, stride=16):
    for start in range(0, len(pairs), stride):
        jobs, expected = zip(*pairs[start:start+stride])
        r.check(source + "\n".join(jobs), *expected, args=("--quiet",))


def lists(r):
    # All ordered tables of at most three rows on two indices and
    # two values. Use the mathematical relation, not the row order.
    header = """!(import! &self lists (append nil onto plain))
!(import! &self relation)
!(import-as! &self list-graph seq)
"""
    probes = []
    for n in range(4):
        for rows in product(list(product(range(2), repeat=2)), repeat=n):
            relation = set(rows)
            columns = dict(rows)
            valid = len(columns) == len(relation) and set(columns) == set(range(len(relation)))
            answer = term([columns[i] for i in range(len(columns))]) if valid else None
            expected = f"(Sequence {answer})" if valid else "(Outside initial-graph)"
            probes.append((f"!(seq:decode (relation:slice {term(rows)} 100))", expected))
    batch(r, header, probes)

    # A critical pair of independent implementations: the checked
    # list programs work on spines, the graph programs move labels.
    probes = []
    rng = random.Random(217)
    for n in range(7):
        a = [rng.randrange(4) for _ in range(n)]
        b = [rng.randrange(3) for _ in range((n+2) % 4)]
        probes.append((f"""!(let* (($x (seq:term {term(a)})) ($y (seq:term {term(b)}))
              ($p (seq:graph $x 200)) ($q (seq:graph $y 200))
              ($joined (seq:join $p $q 200)) ($rev (seq:mirror $p 200)))
          (Lists (seq:decode $joined) (seq:decode $rev)
             (seq:same $joined (seq:graph (Ref append Nat $x $y) 200))
             (seq:same $rev (seq:graph (Ref onto Nat $x (nil Nat)) 200))
             (seq:same $rev (seq:graph (Ref plain Nat $x) 200))
             (== $x (seq:recover (seq:mirror $rev 200)))))""",
                       f"(Lists (Sequence {term(a+b)}) (Sequence {term(a[::-1])}) True True True True)"))
    batch(r, header, probes, 3)


def binary(r):
    r.check((ROOT / "examples/relay/halving_revision.metta").read_text(),
            "True", "(Half 1 Checked Rejected)", "(Half 2 Rejected Checked)",
            "(Half 1 Checked Rejected)", "(Read (Native Checked) (Transform Evidence))",
            "(Read (Native Rejected) (Transform Rejected))",
            "(Read (Native Rejected) (Transform NotDerived))",
            "(Read (Native Checked) (Transform Evidence))",
            "(Read (Native Checked) (Transform Evidence))",
            "(Read (Native Checked) (Transform Evidence))",
            "(Read (Native Checked) (Transform Rejected))",
            "(Read (Native Checked) (Transform Evidence))",
            '"(depth::halve 1 1 (depth::halve 0 0 depth::small-one)) : (depth::Depth 3 2)"',
            '"(depth::halve 1 0 depth::small-one) : (depth::Depth 3 1)"', args=("--quiet",))
    r.check((ROOT / "examples/relay/measurement_revision.metta").read_text(),
            "(Scale one one (Root Checked) (OldChild Checked))",
            "(Scale one two (Root NotChecked) (OldChild Checked))",
            "(Scale two one (Root NotChecked) (OldChild NotChecked))",
            "(Scale two two (Root Checked) (OldChild NotChecked))", args=("--quiet",))
    # Reference: bit length on integers. Distribute pauses across
    # every halving boundary and test exact preservation of the proof.
    header = """!(import! &self nat)
!(import! &self course (at-limit recall))
!(import! &self depth)
!(import! &self depth (capped-log Depth depth-agrees depth-from-answer
                       depth-of floor-log log-explained start-log))
(= (pause-at $n $t $more)
   (let* (($x (nat:term $n)) ($limit (nat:term $t))
          ($early (depth:resume (depth:start $n) $t))
          ($last (case $early
                    (((Answer $a $b $p) $early)
                     ($w (depth:resume $w $more)))))
          ($complete (depth:resume (depth:start $n) (+ $t $more))))
     (Probe (depth:report $early) (depth:report $last)
            (== $last $complete)
            (nat:read (Ref capped-log $limit $x)))))
"""
    parts = []
    for n in [0, 1, 2, 3, 5, 6, 8, 15, 16, 17, 31, 32, 33, 65]:
        k = max(0, n.bit_length() - 1)
        for t in range(k + 2):
            end = f"(Explained {n} {k})"
            early = f"(Paused {t} {n >> t})" if t < k else end
            parts.append((f"!(pause-at {n} {t} {max(0,k-t)})",
                          f"(Probe {early} {end} True {min(k,t)})"))
    batch(r, header, parts, 8)
    r.check(header + """
!(car-atom (type:check (Ref depth-agrees)
    (Pi n Nat (Id Nat (Ref floor-log n) (Fst (Ref depth-of n))))))
!(car-atom (type:check (Ref log-explained) (Pi n Nat (Depth n zero))))
!(car-atom (type:normal (Ref depth-from-answer (succ (succ zero)) zero (Refl zero))))
!(car-atom (type:normal (Ref recall (fn i Nat) (succ zero) zero (at-limit zero) (Pair zero ()))))
!(car-atom (type:normal (Ref recall (fn i Nat) zero zero (at-limit zero) (Pair zero ()))))
!(depth:resume (depth:start 2) -1)
!(depth:start false-input)
!(depth:resume (Prefix zero zero (succ zero) (start-log zero)) 0)
""", "Checked", "Rejected", "Rejected", "Rejected", "Normal",
        "(Invalid budget)", "(Invalid input)",
        "(Rejected type-mismatch (type:check (depth::start-log zero) (depth::Halvings zero zero (succ zero))))",
        args=("--quiet",))


def signals(r):
    # For a stream with one head followed by a constant tail, these
    # finite membership tables close their own tails. Refine them
    # independently by the standard relation-deletion algorithm.
    from check_ambient import refinement

    def shape(x, y):
        rows = [list(range(v)) for v in range(max(x, y) + 1)]
        last = len(rows)
        rows.extend([[y], [y, last+3], [last, last+1], [last+2]])
        first = len(rows)
        rows.extend([[x], [x, last+3], [first, first+1], [first+2]])
        return first+3, rows

    header = """!(import! &self nat)
!(import! &self stream (Unfold))
!(import! &self set)
!(import! &self relation)
!(import-as! &self stream-view stream)
(= (emit $x $y)
   (let* (($i (nat:term $x)) ($j (nat:term $y)))
     (quote (Unfold Nat Nat $i (fn state (Pair state $j))))))
(= (see $x $y $d)
   (Results (stream:distinguish $x $y $d)
      (set:distinguish (Depth $d) (stream:perspective $x) (stream:perspective $y))
      (stream:window $x $d)))
"""
    probes = []
    rng = random.Random(7502)
    for i in range(28):
        x, y = rng.randrange(9), rng.randrange(6)
        a = x if i % 2 == 0 else rng.randrange(10)
        b = y if i % 4 == 0 else rng.randrange(6)
        diff = next((n for n, (agree, _) in enumerate(refinement(shape(x, y), shape(a, b)))
                     if not agree), None)
        for d in (0, 3, 5, 7, 12, 16):
            seen = [min(x if j == 0 else y, d-3*(j+1)) for j in range(max(0, d-1)//3)]
            result = f"(DifferentAt {diff})" if diff is not None and diff <= d else f"(AgreeThrough {d})"
            probes.append((f"!(see (emit {x} {y}) (emit {a} {b}) {d})",
                           f"(Results {result} {result} (Window {d} {term(seen)}))"))
    batch(r, header, probes, 12)

    r.check(header + """
!(import-as! &self list-graph seq)
!(bind! &s (quote (Unfold Nat Nat zero (fn state (Pair state (succ state))))))
!(bind! &partial (relation:slice ((0 0) (2 2)) 0))
!(bind! &slice (relation:resume &partial 25))
!(stream:review &s &partial 3)
!(relation:at &slice 1 1)
!(relation:at &slice 2 0)
!(stream:review &s &slice 3)
!(stream:review &s &slice 2)
!(stream:review &s (relation:slice ((2 2) (0 0) (2 2)) 100) 3)
!(stream:review &s (relation:slice ((2 2) (0 0) (2 1)) 100) 3)
!(stream:review &s (Slice ((1 1)) (Picture 0 (()))) 3)
!(seq:decode &slice)
!(seq:at (relation:slice ((0 1)) 100) 1 5)
!(seq:at (relation:slice ((0 1)) 100) 6 5)
!(stream:picture (Window 4 (2)))
!(stream:picture (Window 3 (0)))
!(stream:valid-window (Window 0 ()))
!(car-atom (set:observe (stream:perspective zero) 4))
!(set:project (set:observe (stream:perspective &s) 9) 1)
""", "(Pending relation 25)", "(Unobserved 1)", "False", "(Agrees 2)",
        "(Pending position 2)", "(Agrees 3)", "(Different 2 1 2)", "(Rejected table)",
        "(Outside initial-graph)", "(PastEnd 5)", "(Outside domain)",
        "(Invalid window)", "(Invalid window)", "True", "Unresolved", "(Shadow 1 (((0))))",
        args=("--quiet",))

    r.check(header + """
(= (countdown $n)
   (let $seed (nat:term $n)
    (quote (Unfold Nat Nat $seed
     (fn i (IndG Nat (Params) (fn k (Sigma value Nat Nat))
       (Cases (Case zero (Pair (succ zero) zero))
              (Case succ (fn j (fn earlier (Pair zero j)))))
       (Indices) i))))))
!(stream:distinguish (countdown 2) (countdown 3) 9)
!(stream:distinguish (countdown 2) (countdown 3) 10)
!(stream:distinguish (countdown 2) (countdown 3) 100000)
!(stream:distinguish (countdown 3) (countdown 3) 100000)
!(stream:distinguish (emit 10 0) (emit 11 0) 13)
!(stream:distinguish (emit 10 0) (emit 11 0) 100000)
!(stream:distinguish (emit 10 0) (emit 11 1) 100000)
!(stream:distinguish (emit 10 0) (emit 10 1) 100000)
!(stream:distinguish (emit 1 4) (emit 2 0) 100000)
""", "(AgreeThrough 9)", "(DifferentAt 10)", "(DifferentAt 10)", "(AgreeThrough 100000)",
        "(AgreeThrough 13)", "(DifferentAt 14)", "(DifferentAt 7)", "(DifferentAt 7)",
        "(DifferentAt 5)", args=("--quiet",))


def occurrences(r):
    r.check("""!(import-as! &self port-paths hop)
!(bind! &rows (Ports next ((0 1 1) (0 4 1) (0 5 2))))
!(bind! &p (hop:witness &rows 1))
!(let (Through $name $row $proof) &p
    (car-atom (hop:check &rows (Through next (0 1 1) $proof))))
!(hop:check (Ports other ((0 1 1) (0 4 1) (0 5 2))) &p)
!(hop:rebuild &rows (Ports next ((0 4 2))) &p)
!(hop:rebuild &rows (Ports next ((0 3 1))) &p)
!(let (Rebuilt $i $p2) (hop:rebuild &rows (Ports next ((0 4 1))) &p) $i)
!(hop:formed ((0 0 1) (0 0 1)))
!(hop:formed ((0 0 1) (1 0 1)))
!(hop:formed ((-1 0 1)))
!(hop:witness &rows 3)
""", "Rejected", "(Outside snapshot)", "(Withdrawn (0 4 1))", "(Withdrawn (0 4 1))",
        "0", "False", "True", "False", "(Outside occurrence)", args=("--quiet",))


def trinity_readings(r):
    notebook(r)
    lists(r)
    binary(r)
    signals(r)
    occurrences(r)
