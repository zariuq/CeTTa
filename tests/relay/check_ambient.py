"""Cross-check finite membership by deleting incompatible node pairs, not colouring."""
from itertools import product
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[2]


def term(x):
    return "(" + " ".join(map(term, x)) + ")" if isinstance(x, (list, tuple)) else str(x)


def refinement(left, right):
    i, xs = left
    j, ys = right
    relation = set(product(range(len(xs)), range(len(ys))))
    while True:
        yield (i, j) in relation, any((i, y) in relation for y in ys[j])
        bad = {(a, b) for a, b in relation if
               any(not any((x, y) in relation for y in ys[b]) for x in xs[a]) or
               any(not any((x, y) in relation for x in xs[a]) for y in ys[b])}
        if not bad:
            return
        relation -= bad


def compare(left, right):
    return list(refinement(left, right))[-1]


def accessible(graph):
    root, rows = graph

    def visit(i, ancestors):
        return i not in ancestors and all(visit(j, ancestors | {i}) for j in rows[i])

    return visit(root, set())


def source(graph):
    return f"(Picture {graph[0]} {term(graph[1])})"


def pictures(r):
    graphs = [(0, [[]]), (0, [[0]])]
    for mask in range(16):
        rows = [[j for j in range(2) if mask & (1 << (i*2+j))] for i in range(2)]
        graphs.extend([(0, rows), (1, rows)])
    rng = random.Random(90183)
    for _ in range(80):
        n = rng.randrange(1, 7)
        graphs.append((rng.randrange(n), [rng.choices(range(n), k=rng.randrange(5)) for _ in range(n)]))
    pairs = list(product(graphs[:2], graphs[:34])) + [(g, rng.choice(graphs)) for g in graphs]
    for off in range(0, len(pairs), 12):
        lines = ["""!(import! &self set)
            (= (inspect-set $p $q)
              (let* (($x (set:interpret $p aczel)) ($y (set:interpret $q aczel))
                     ($e (set:explain (Equal $x $y))) ($m (set:explain (Member $x $y))))
                (Results (set:answer $e) (set:answer $m)
                   (set:check Equal $x $y $e) (set:check Member $x $y $m)
                   (set:interpret $p foundation))))"""]
        expected = ["()"]
        for p, q in pairs[off:off+12]:
            lines.append(f"!(inspect-set {source(p)} {source(q)})")
            eq, mem = compare(p, q)
            wf = (f"(Material foundation {p[0]} {term(p[1])})" if accessible(p)
                  else "(Outside foundation cyclic)")
            expected.append(f"(Results {eq} {mem} True True {wf})")
            first = next((d for d, (same, _) in enumerate(refinement(p, q)) if not same), None)
            for d in (0, 1, 2, 8):
                lines.append(f"!(set:distinguish (Depth {d}) (set:interpret {source(p)} aczel) "
                             f"(set:interpret {source(q)} aczel))")
                expected.append(f"(DifferentAt {first})" if first is not None and first <= d
                                else f"(AgreeThrough {d})")
        r.check("\n".join(lines), *expected)

def mapped_bits(r):
    # Enumerate completions first. A bit is justified if all complete
    # images agree on it, including queries at and beyond the marker.
    last = "(Residual (reading 1))"
    partial = f"(Answers (False {last} {last} True True False))"
    constant = "(Answers (True True True True True False))"
    full = "(Answers (False False False True True False))"
    source = ROOT / "examples/relay/observations/mapped_bits.indent.metta"
    r.check(source.read_text(), *["()"] * 7, partial, constant, full, full, constant,
            args=("--syntax", "indent"))

    for n in range(5):
        positions = [*range(n + 2), 0, *reversed(range(n))]
        lines, want = ["!(import! &self set)"], ["()"]
        for bits in product([False, True, "Unknown"], repeat=n):
            choices = [(False, True) if b == "Unknown" else (b,) for b in bits]
            for body, fn in [("x", lambda b: b), ("False", lambda b: False),
                             ("(App (fn y Bool True) x)", lambda b: True)]:
                images = [{n} | {i for i, b in enumerate(xs) if fn(b)} for xs in product(*choices)]
                answers = []
                for i in positions:
                    seen = {i in image for image in images}
                    answers.append(seen.pop() if len(seen) == 1 else f"(Residual (reading {i}))")
                lines.append(f"!(set:mapped-bits (fn x {body}) {term(bits)} {term(positions)})")
                want.append(f"(Answers {term(answers)})")
        r.check("\n".join(lines), *want)
    r.check("""
        !(import! &self set)
        !(set:mapped-bits (fn x x) () ())
        !(set:mapped-bits (fn x x) (True $hole) (0))
        !(set:mapped-bits (fn x False) (Unknown zero) (0))
        !(set:mapped-bits (fn x x) (False) (-1))
        !(set:mapped-bits (fn x x) (False) (1.0))
        !(set:mapped-bits (fn x x) False (0))
        !(set:mapped-bits (fn x zero) (True) (0))
        !(set:mapped-bits (fn x (Ref missing)) (Unknown) (0))
    """, "()", "(Answers ())", "(Unresolved open observer)", "(Invalid reading)",
        "(Invalid position)", "(Invalid position)", "(Invalid inputs)",
        "(Rejected type-mismatch (type:check (Lam zero) (Pi Bool Bool)))",
        "(Residual unknown-definition (type:check (Lam (Ref missing)) (Pi Bool Bool)))")


def ambient(r):
    mapped_bits(r)
    pictures(r)
    r.check("""!(import! &self set)
        !(set:comprehend (quote $what))
        !(set:ask (quote (Member (Picture 0 (())) (CompactClass $x))))
        !(set:read (quote ($what 0 (()))))
        !(set:interpret (quote ($what 0 (()))) aczel)
        !(set:check Equal (set:empty) (set:empty) (quote (Yes ($h (0 0) (0)))))
        !(set:explain (quote ($op (Picture 0 (())) (Picture 0 (())))))""",
        "()", "(Unresolved open comprehension)", "(Unresolved open question)",
        "(Unresolved open picture)", "(Unresolved open picture)", "False",
        "(Unresolved open judgment)")
    r.check("""!(import! &self set)
        !(bind! &q (set:interpret (Picture 0 ((0))) aczel))
        !(bind! &r (set:interpret (Picture 0 ((1) (0))) aczel))
        !(set:equal &q &r)
        !(set:equal (set:union &q) &q)
        !(set:check Equal &q (set:empty) (Yes (Bisimulation (0 0) (0))))
        !(set:check Member &q &q (Yes (Bisimulation (0 0) (1))))
        !(set:check Equal &q &r (No (Separated 1 (0 0 1))))
        !(set:check Equal &q &r (Yes (Bisimulation (0) (0))))
        !(set:explain (Member &q (set:pair &q &r)))
        !(set:compare Equal &q (set:empty) 0)
        !(set:interpret (Picture 0 ((1))) aczel)
        !(set:interpret (Picture 1 (())) compact)
        !(set:interpret (Picture 0 ((0.0))) foundation)
        !(set:interpret (Picture 0 (())) unknown)
        !(set:equal &q (set:interpret (Picture 0 ((0))) compact))
        !(size-atom (set:occurrences (set:power (set:pair &q &r))))
        !(size-atom (set:occurrences (set:power (set:pair &q (set:empty)))))
        !(set:member &q (set:power &r))
        !(set:member &q (set:power (set:empty)))
        !(set:subset &q (set:empty))
        !(set:subset (set:empty) &q)""",
        "()", "()", "()", "True", "True", *["False"]*4,
        "(Yes (Bisimulation (0 0 0 0 0) (0 1)))", "(Open 0 (0 0))",
        *["(Invalid picture)"]*3, "(Unresolved interpretation unknown)",
        "(Unresolved comparison (aczel compact))", "2", "4", "True", "False", "False", "True")
    examples = ROOT / "examples/relay"
    r.check((examples / "symbolic_classes.metta").read_text(),
            *["()"] * 5, "True", "True", "True", "False", "False", "True",
            "True", "False", "True", "False", "False",
            "True", "True", "False", "True", "True", "Included", "()",
            "(Separated (Material compact 2 (() (0) (2 1))) True False)")
    r.check((examples / "revise_views.metta").read_text(),
            *["()"]*4, "(Test True True False (DifferentAt 3))", "(Excluded 3)",
            "()", *["1"] * 7, "()", "(Retained 3)", "()", "(Retained 3)",
            "()", "(Changed 3)", "1", "(Retained 3)", "()", "1", "(Retained 3)",
            "()", "1", "(Rebuild role)", "()", "1", "1", "(Rebuild vertices)",
            "()", *["1"] * 7, "(Rebuild vertices)", "(Retained 3)", "(Changed 3)",
            *["(Invalid map)"] * 3)
    r.check((examples / "futures.metta").read_text(),
            "()", "()", "True", "True", "(Exact 3)", "()",
            "(Page ((Ranked 0 (Shadow 2 (((0)) (())))) (Ranked 1 (Shadow 2 (((0)) ((0)))))) more)",
            "(Page ((Ranked 2 (Shadow 2 (((0 1)) (() (0)))))) complete)",
            "()", "True", "True", "((Shadow 1 ((()))) (Shadow 1 (((0)))))",
            "((Established 1) (Possible 1))", "(Unresolved horizon 1)",
            "(Alternatives (Shadow 2 (((0)) (()))) (Shadow 2 (((0)) ((0)))))",
            "(Determined (Shadow 2 ((()))))", "()", "(MoreThan 1000)",
            f"(Exact {(1 << 127) - 1})", "True")
    r.check("""!(import! &self set)
        (= (lost $n) (if (== $n 2) (Picture 0 ((9))) (Picture 0 (()))))
        !(bind! &trial (set:investigate (Perspectives lost) (Perspectives lost)))
        !(take &trial 5)
        !(set:observe (quote (Perspectives $x)) 1)
        !(set:equal (set:observe (set:empty) 1) (set:empty))""",
        "()", "()", "(Page ((AgreeThrough 0) (AgreeThrough 1) "
        "(UnavailableStage 2 (Invalid picture))) complete)",
        "(Unresolved open observer)", "(Unresolved horizon 1)")
    r.check((examples / "ambient_scientist.metta").read_text(),
            *["()"]*4, *["1"]*9, "()", "()", "(Confirmed True)", "(Changed interpretation)",
            "(Outside foundation cyclic)", "warm", "cold", "()", "(Changed sources)", "()", "True",
            "()", "True", "False", "False",
            "(Normal (vectors::Vec Bool (succ (succ zero))) (vectors::Cons Bool (succ zero) True (vectors::Cons Bool zero False (vectors::Nil Bool))))",
            "()", "()", "()", "revoked", "revoked", "()", "unauthorized", "()",
            "(Committed ((Reported (vectors::Cons Bool (succ zero) True (vectors::Cons Bool zero False (vectors::Nil Bool))))))",
            "spent", "((Reported (vectors::Cons Bool (succ zero) True (vectors::Cons Bool zero False (vectors::Nil Bool)))))")
    r.check((examples / "ambient_search.metta").read_text(),
            *["()"]*4, "(Page ((AgreeThrough 0) (AgreeThrough 1) (AgreeThrough 2)) more)",
            "(Page ((AgreeThrough 3) (AgreeThrough 4)) more)", "()", "False", "True", "()",
            "(Page ((AgreeThrough 0) (AgreeThrough 1) (IncompatibleStage 2)) complete)",
            "(Different 0 True False)", "(Open 1)", "(EventuallyEqual 1 2)",
            "(RecurringDifference 1 2 1)", "True", "False",
            "(Possible 0)", "(Established 1)", "(Possible 4)", "(Possible 4)", "(Excluded 1)")

    r.check("""!(import! &self set)
        !(bind! &u (set:comprehend All))
        !(set:ask (Member &u &u))
        !(set:comprehend (Not Self))
        !(bind! &q (set:interpret (Picture 0 ((0))) compact))
        !(set:ask (Member &q (set:comprehend (Both Self (Contains &q)))))
        !(set:ask (Member (set:empty) (set:comprehend Self)))
        !(set:ask (Member (set:empty) (set:comprehend (Either Self (Is (set:empty))))))
        !(set:ask (Member (set:empty) (Power (set:empty))))
        !(set:ask (Member &q (Power (set:empty))))
        !(set:ask (Member &u (CompactClass Self)))
        !(set:ask (Member &q (CompactClass (Not Self))))""",
        "()", "()", "True", "(Outside compact comprehension)", "()", "True", "False",
        "True", "True", "False", "True", "(Outside compact comprehension)")

    # Distinct spellings: permutations of row order, repeated edges,
    # an unreachable cycle. Decode by material tests, not by shape.
    for n in range(5):
        lines = ["!(import! &self set)", "!(import! &self vmap (vmap))"]
        want = ["()", "()"]
        for bits in product([False, True], repeat=n):
            body, k = "(vectors::Nil Bool)", "zero"
            for b in reversed(bits):
                body, k = f"(vectors::Cons Bool {k} {b} {body})", f"(succ {k})"
            rows = [list(range(i)) for i in range(n+1)]
            members = [i for i in range(n) if bits[i]]
            code = source((n+1, rows + [[n] + members]))
            variant = source((n+1, rows + [members + [n, n], [n+2]]))
            lines.extend([f"!(set:encode-vector {body})",
                          f"!(set:decode-vector {variant} {n})",
                          f"!(set:in-vector {variant} {n+1})"])
            want.extend([code, f"(Normal (vectors::Vec Bool {k}) {body})", "False"])
            for f, on in [("x", members), ("False", []), ("(App (fn y Bool True) x)", list(range(n)))]:
                lines.append(f"!(set:encode-vector (Ref vmap Bool Bool (fn x {f}) {k} {body}))")
                want.append(source((n+1, rows + [[n] + on])))
        r.check("\n".join(lines), *want)
    r.check("""!(import! &self vectors (Cons Nil))
!(import! &self set)
        !(set:encode-vector (Cons Bool zero True (Cons Bool zero False (Nil Bool))))
        !(set:decode-vector (Picture 0 ((0))) 0)
        !(set:decode-vector (Picture 0 (())) 0)""",
        "()", "()", "(Rejected type-mismatch (type:normal (vectors::Cons Bool zero True (vectors::Cons Bool zero False (vectors::Nil Bool)))))",
        "(Outside common cyclic)", "(Outside vector 0)")
