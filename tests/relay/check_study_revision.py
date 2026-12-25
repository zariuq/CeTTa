"""Independently enumerate prunings and check the revised articles."""
from itertools import product
from pathlib import Path
import subprocess

from check_adaptive import LEFT, RIGHT, ROWS, table, ticket


def spell(t):
    if isinstance(t, int):
        return f"(Identified {t})"
    if len(t) == 2:
        return f"(Either {spell(t[0])} {spell(t[1])})"
    return f"(Probe {t[0]} {spell(t[1])} {spell(t[2])})"


def trims(t, path=()):
    """Track original positions independently of residual syntax."""
    here = frozenset([path])
    if isinstance(t, int):
        yield here, spell(t)
        return
    a = list(trims(t[-2], path + (0,)))
    b = list(trims(t[-1], path + (1,)))
    if len(t) == 2:
        for keep, text in a:
            yield here | keep, f"(Via {LEFT} {text})"
        for keep, text in b:
            yield here | keep, f"(Via {RIGHT} {text})"
    op = "Either" if len(t) == 2 else f"Probe {t[0]}"
    for (l, left), (r, right) in product(a, b):
        yield here | l | r, f"({op} {left} {right})"


def results(t, kept, row, budget, path=()):
    if isinstance(t, int):
        return [t]
    if len(t) == 2:
        return [x for i in [0, 1] if path + (i,) in kept
                for x in results(t[i], kept, row, budget, path + (i,))]
    if not budget or t[0] >= len(row):
        return [None]
    b = int(row[t[0]])
    return results(t[b+1], kept, row, budget - 1, path + (b,))


def greatest(t, rows, n):
    valid = []
    for kept, name in trims(t):
        if all(all(x == target for x in results(t, kept, row, n))
               for target, row in enumerate(rows)):
            valid.append((kept, name))
    if not valid:
        return "NoPruning"
    # No preference for left or right. Every safe occurrence must survive.
    union = frozenset().union(*(s for s, _ in valid))
    best, = [name for s, name in valid if s == union]
    return best


def exhaustive(r):
    # Bits might be unobservable, observed before the first choice, or
    # available only after choosing. Duplicates are independent positions.
    trees = [
        (0, 1),
        (0, (0, 1), (0, 1)),
        ((0, 0, 1), (1, 0, 1)),
        ((0, 0, 1), ((0, 0, 1), (1, 1, 0))),
        (0, (0, (1, 0, 1)), ((1, 1, 0), 1)),
        ((0, (0, 0), (1, 1, 1)), (1, 1, (0, 1, 0))),
        (1, ((0, 0), (1, 1)), ((0, 1), (0, 0))),
        (2, 0, (1, 0, 1)),
    ]
    for t in trees:
        src = f"!(import! &self repair)\n!(bind! &t (quote {spell(t)}))\n"
        want = ["()"]*2
        for rows in product(("00", "01", "10", "11"), repeat=2):
            for depth in range(3):
                src += f"!(repair:keep &t (quote {table(rows)}) (quote (0 1)) 2 {depth})\n"
                want.append(greatest(t, rows, depth))
        r.check(src, *want)

FIRST = (0, (1, 0, 1), (2, 2, 3))
SECOND = (0, (3, 1, 0), (2, 2, 3))
START = (0, (FIRST[1], SECOND[1]), FIRST[2])
CHANGED = ("0010", "0110", "1101", "1111")


def revisions(r):
    exhaustive(r)
    demo = Path(__file__).resolve().parents[2] / "examples/relay/revise_study.metta"
    actual = subprocess.run([r.binary, "--lang", "relay", str(demo)], text=True,
                            timeout=30, check=True, capture_output=True)
    mask = "((0 0 Free 1) (0 1 Free 0) (1 Free 0 Free) (1 Free 1 Free))"
    replan = (0, ((1, 1, 0), (3, 0, 1)), (2, 2, 3))
    expected = [*["()"]*12, mask, *["()"]*5, f"(Specialized {spell(START)})",
                "(Explained (succ zero))", "()", "(Replayed (succ zero))", "NoCoverageWitness",
                "()", f"(Projected {spell(FIRST)})",
                f"(NotReplayed (ExpectedReading {ticket(1, 1)} (Chose 1 {LEFT})))",
                "()", "()", f"(Asked {ticket(0, 0)} Initial)", "()", "1", "1",
                "()", f"(Asked {ticket(1, 1)} Initial)", "()", "1", "1",
                "()", "()", "(Explained (succ zero))", f"(ExpectedChoice 1 {ticket(1, 1)})",
                f"(Redesigned {spell(replan)})", "Unresolved"]
    if actual.stdout.splitlines() != [f"[{x}]" for x in expected]:
        raise AssertionError((expected, actual.stdout))
    r.count += len(expected)

    # Discover and install from the original client. Never trust a
    # displayed mask: apply the law at each proposed concrete type.
    start = f"""!(import-as! &self mathematics math)
!(import! &self diagnose)
!(import! &self report)
!(import! &self report (certified))
!(import! &self repair)
!(import! &self repair (mask:declaration mask:instance mask:prepare
                        mask:prove))
        !(bind! &m (math:freeze))
        !(bind! &rows (quote {table(ROWS)}))
        !(bind! &design (quote {spell(START)}))
        !(bind! &source (diagnose:program &design))
        !(bind! &law (mask:prepare &m &rows &source 2))
        !(let (Reusable $bits $claim) &law $bits)
        !(let $d (mask:declaration &law stable) (add-atom &self $d))
        !(bind! &live (math:freeze))
        (= (apply-law $xs)
           (case (repair:check &live $xs &design 2 Specialized
                     (mask:instance (quote (Named stable)) $xs))
             (((Adapted $why $d $p $h) $why)
              ($bad $bad))))
    """
    header = ["()"]*11 + [mask, "()", "()"]
    fixed = {(i, j) for i in range(4) for j in ([0, 1, 3] if i < 2 else [0, 2])}
    free = sorted(set(product(range(4), repeat=2)) - fixed)
    src, want = start, header.copy()
    for vals in product("01", repeat=len(free)):
        rows = [list(s) for s in ROWS]
        for (i, j), value in zip(free, vals, strict=True):
            rows[i][j] = value
        src += f"!(apply-law (quote {table(rows)}))\n"
        want.append("Specialized")
    for i, j in sorted(fixed):
        rows = [list(s) for s in ROWS]
        rows[i][j] = str(1-int(rows[i][j]))
        src += f"!(apply-law (quote {table(rows)}))\n"
        want.append("(NotCertified type-mismatch)")
    r.check(src, *want)

    # Reject overly general statements, regardless of cached metadata.
    r.check(start + f"!(bind! &bad (quote {table(CHANGED)}))\n" + """
!(let* (((CandidateProof (certified $xs $p $n $body)) (report:derive &m &rows &source 2))
         ($free (quote ((0 0 Free Free) (0 1 Free 0) (1 Free 0 Free) (1 Free 1 Free)))))
   (mask:prove &m $free $p $n $body))
!(let (Reusable $bits (Has $h $T)) &law
    (case (repair:revise &m &design (quote (Reusable Free (Has $h $T))) &bad 2)
       (((Adapted $why $d $p $h) $why) ($bad $bad))))
!(let (Reusable $bits (Has $h $T)) &law
    (case (repair:revise &live &design (quote (Named stable)) &rows 3)
      (((Adapted $why $d $p $h) $why) ($bad $bad))))
        !(repair:revise &m &design &law (quote ((0) (0 1))) 2)
        !(repair:revise &m (quote (Probe -1 (Identified 1) (Identified 0))) &law &rows 2)
        !(repair:revise &m &design &law &rows 1)
        !(repair:revise &m &design &law &rows -1)
        !(let (Reusable $bits (Has $h $T)) &law
           (case (repair:check &m &bad &design 2 Specialized
                     (mask:instance (quote (Reusable Free (Has $h $T))) &bad))
             (((Adapted $why $d $p $h) $why) ($bad $bad))))
    """, *header, "()", "(NotGeneral type-mismatch)", "Projected", "Reproved",
            "BadMatrix", "InvalidPlan", "Unresolved", "BadInput", "(NotCertified type-mismatch)")

    r.check(start + """
        !(case (repair:revise &live &design (quote (Named stable))
                     (quote ((0 1 0 1) (0 1 0 0) (1 0 0 0) (1 0 1 0))) 2)
           (((Adapted $why $d $p $h) ($why $d)) ($bad $bad)))
    """, *header, f"(Projected {spell(SECOND)})")

    # The edited bit selects a previously unvisited proof shape.
    # Projection cannot supply it; actually recheck the new program.
    r.check("""!(import-as! &self mathematics math)
!(import! &self diagnose)
!(import! &self repair)
!(import! &self repair (mask:prepare))
!(bind! &m (math:freeze))
!(bind! &t (quote (Probe 0 (Identified 0) (Either (Identified 0) (Identified 1)))))
!(bind! &law (mask:prepare &m (quote ((0))) (diagnose:program &t) 1))
!(case (repair:revise &m &t &law (quote ((1))) 1)
    (((Adapted $why $d $p $h) ($why $d)) ($other $other)))""",
            *["()"]*7, "(Pruned (Probe 0 (Identified 0) (Identified 0)))")

    # Membership in a checked family is not checking one concrete
    # certificate. Every cell gets an independent slot on every reuse.
    batch = f"""!(import-as! &self mathematics math)
!(import! &self diagnose)
!(import! &self report)
!(import! &self repair)
!(import! &self repair (mask:series))
        !(bind! &rows (quote {table(ROWS)}))
        !(bind! &tree (quote {spell(START)}))
        !(bind! &p (diagnose:program &tree))
        !(bind! &m (math:freeze))
        !(bind! &prior (report:derive &m &rows &p 2))
        (= (check-body $r)
           (case (repair:recheck &m $r &tree 2 &prior)
             (((Adapted $method $t $prog $proof) $method)
              ($bad $bad))))
    """
    group = []
    for vals in product("01", repeat=len(free)):
        rows = [list(s) for s in ROWS]
        for (i, j), value in zip(free, vals, strict=True):
            rows[i][j] = value
        group.append(table(rows))
    group += [table(CHANGED), table(ROWS), "((0) (0 1))", "((0))", "()", table(ROWS)]
    batch += f"""
        !(let (Series $law $results)
            (mask:series &m &rows &p 2 (quote ({" ".join(group)}))) $results)
        !(check-body (quote {group[63]}))
        !(check-body (quote {table(CHANGED)}))
        !(repair:recheck &m &rows &tree 2 (quote (CandidateProof (Ref unknown))))
    """
    verdicts = " ".join(["Fits"]*64 + ["Outside", "Fits", "BadMatrix", "Outside", "NoCandidates", "Fits"])
    r.check(batch, *["()"]*10, f"({verdicts})", "Rechecked", "(NotCertified endpoints)", "NeedBody")
