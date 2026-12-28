"""Cross-check scope revisions against exhaustive context sets on small signatures."""
import argparse
from itertools import product
from pathlib import Path
import random
import sys

from check_together import run

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from gslt2parse_schema_v1 import StringLiteral, Symbol, parse_sexprs


def decode(x):
    if isinstance(x, tuple):
        return tuple(map(decode, x))
    return x.text if isinstance(x, StringLiteral) else x


def fixtures():
    # A constructor cycle without a base, a usable local, and a mixed
    # revision with an uninhabited field on only one affected constructor.
    for binders in [(), ("K",), ("K", "K")]:
        yield {"Lock": ("E", [(binders, "K"), ((), "E")]),
               "Roll": ("K", [((), "K")])}, [("Lock", 0)]
    yield {"Good": ("E", [(("K",), "A"), ((), "E")]),
           "Via": ("A", [((), "K")]),
           "Bad": ("E", [((), "K"), ((), "E")])}, [("Good", 0), ("Bad", 0)]
    # The second reset must invalidate the chain via the local K.
    yield {"Hold": ("E", [(("K",), "A"), ((), "E")]),
           "Forget": ("A", [((), "K")])}, [("Hold", 0), ("Forget", 0)]
    rng = random.Random(391)
    for _ in range(60):
        laws = {}
        cuts = []
        for i in range(5):
            s = rng.choice("ABC")
            children = []
            for j in range(rng.randint(0 if i else 2, 3)):
                children.append((tuple(rng.choices("ABC", k=rng.randrange(3))), rng.choice("ABC")))
                if (not i and not j) or (i and rng.randrange(3) == 1):
                    cuts.append((f"F{i}", j))
            laws[f"F{i}"] = (s, children)
        yield laws, cuts


def signature(laws):
    rows = []
    for op, (s, fields) in laws.items():
        rows.append(f'(result-sort "{op}" "{s}")')
        for i, (bs, t) in enumerate(fields):
            ty = f'"{t}"'
            for b in reversed(bs):
                ty = f'(Arrow "{b}" {ty})'
            body = f' (body "{bs[0]}")' if bs else ""
            rows.append(f'(congruence "{op}" {i} {ty}{body})')
    return "(Vocabulary (" + " ".join(rows) + "))"


def render(keys):
    return "(" + " ".join(f'("{op}" {i})' for op, i in keys) + ")"


def children(laws, old, op, env):
    return [(s, frozenset(bs) if (op, j) in old else env.union(bs))
            for j, (bs, s) in enumerate(laws[op][1])]


def exhaustive(laws, old):
    sorts = sorted({s for s, _ in laws.values()} |
                   {s for _, args in laws.values() for bs, t in args for s in (*bs, t)})
    contexts = [frozenset(s for s, bit in zip(sorts, mask) if bit)
                for mask in product([False, True], repeat=len(sorts))]
    known = {(s, env) for env in contexts for s in env}
    while True:
        before = len(known)
        for env in contexts:
            for op, (s, _) in laws.items():
                if known.issuperset(children(laws, old, op, env)):
                    known.add((s, env))
        if before == len(known):
            break
    return known


def question(q):
    tag, t, env = q
    if tag != Symbol("Body") or len(set(env)) != len(env):
        raise AssertionError(q)
    return t, frozenset(env)


def validate(proof, laws, old, known):
    tag, seeds, built, blocked = proof
    if tag != Symbol("Bodies"):
        raise AssertionError(proof)
    ground = set()
    for mark, s, op, args in seeds:
        result, ports = laws[op]
        if (mark != Symbol("Seed") or result != s or tuple(t for _, t in ports) != args
                or not ground.issuperset(args)):
            raise AssertionError((s, op, args))
        ground.add(s)
    solved = set()
    for mark, row, by, args in built:
        t, env = question(row)
        if by == Symbol("Local"):
            valid = t in env and not args
        elif by == Symbol("Ground"):
            valid = t in ground and not args
        else:
            sub = list(map(question, args))
            valid = (t == laws[by][0] and sub == children(laws, old, by, env)
                     and solved.issuperset(sub))
        if not valid or mark != Symbol("Built") or (t, env) not in known or (t, env) in solved:
            raise AssertionError((row, by, args))
        solved.add((t, env))
    bad = set(map(question, blocked))
    for t, env in bad:
        if (t, env) in known or t in env or any(
                s == t and bad.isdisjoint(children(laws, old, op, env))
                for op, (s, _) in laws.items()):
            raise AssertionError((t, env, bad))
    for op, i in old:
        bs, t = laws[op][1][i]
        if (t, frozenset(bs)) not in solved | bad:
            raise AssertionError((op, i, proof))
    return len(solved), len(bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True)
    binary = parser.parse_args().binary
    losses = kept = made = blocked = 0
    for laws, old in fixtures():
        all_keys = [(op, i) for op, (_, args) in laws.items() for i in range(len(args))]
        known = exhaustive(laws, old)
        live = {op for op, (_, args) in laws.items()
                if all((t, frozenset(bs)) in known for i, (bs, t) in enumerate(args)
                       if (op, i) in old)}
        expected = tuple(k for k in all_keys if k not in old and k[0] in live)
        source = f"""!(import! &self syntax)
!(bind! &v (quote {signature(laws)}))
!(bind! &old (quote {render(old)}))
!(syntax:bodies &v &old)
!(syntax:revision &v &old (quote {render(all_keys)}))
"""
        rows = run(binary, source)
        (bodies,), (verdict,) = [list(map(decode, parse_sexprs(row[1:-1]))) for row in rows]
        m, b = validate(bodies, laws, old, known)
        made += m
        blocked += b
        if expected:
            if verdict[:2] != (Symbol("LosesScopes"), expected):
                raise AssertionError((source, expected, verdict))
            losses += 1
        else:
            if verdict != Symbol("PreservesScopes"):
                raise AssertionError((source, expected, verdict))
            kept += 1
    if not all((losses, kept, made, blocked)):
        raise AssertionError((losses, kept, made, blocked))
    print(f"PASS: {losses} losses, {kept} preservations, {made} body constructions, {blocked} obstructions")


if __name__ == "__main__":
    main()
