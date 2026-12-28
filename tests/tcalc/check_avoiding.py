"""State-restricted proof discovery versus reachability with a rewrite counter."""
import argparse
from pathlib import Path
import random
import subprocess


def run(binary, page, goal, *, refusal=False):
    p = subprocess.run([binary, "--lang", "tcalc", "/dev/stdin"], input=page + "\n" + goal,
                       capture_output=True, text=True, timeout=12)
    if refusal:
        if p.returncode == 0 or "error:" not in p.stderr:
            raise AssertionError((goal, p))
    elif p.returncode or p.stderr:
        raise AssertionError((page, goal, p))
    return p.stdout.splitlines()


def possible(edges, source, target, rel, forbidden):
    if source in forbidden:
        return False
    todo, seen = [(source, False)], set()
    while todo:
        v, used = todo.pop()
        if (v, used) in seen:
            continue
        seen.add((v, used))
        if v == target and (rel != "~>" or used):
            return True
        for a, b, step in edges:
            if step and (rel == "=" or rel == "~>" and used):
                continue
            if a == v and b not in forbidden:
                todo.append((b, step or used))
            if not step and b == v and a not in forbidden:
                todo.append((a, used))
    return False


def compare(binary, edges, source, target, rel, forbidden):
    nodes = set(range(6))
    page = "(step one)\n" + "".join(f"(result-sort N{k} T)\n" for k in sorted(nodes))
    for i, (a, b, step) in enumerate(edges):
        kind, op = ("rewrite", "~>") if step else ("equation", "=")
        page += f"({kind} r{i} (at T (N{a}) {op} (N{b})))\n"
    ask = f"prove T (N{source}) {rel} (N{target})"
    cuts = " ".join(f"(at T (N{i}))" for i in sorted(forbidden))
    result = run(binary, page, f"({ask} (avoiding {cuts}))")
    good = possible(edges, source, target, rel, forbidden)
    want = "proved" if good else "refused"
    if not result or not result[-1].startswith(f"(proof {want} "):
        raise AssertionError((page, ask, cuts, want, result))
    if good:
        witness, _ = result
        if any(f"(N{i})" in witness for i in forbidden):
            raise AssertionError((ask, cuts, witness))
        replay = run(binary, page, f"(check-proof ({ask} {witness}))")
        if not replay[-1].startswith("(proof checked "):
            raise AssertionError((page, ask, witness, replay))
    return good


def controls(binary):
    page = """(step one)
(result-sort A T)
(result-sort B T)
(result-sort C T)
(result-sort D T)
(rewrite ab (at T (A) ~> (B)))
(rewrite bc (at T (B) ~> (C)))
"""
    goal = "prove T (A) ~>* (C)"
    questions = [
        (f"({goal} (avoiding (at T (B))))", "refused"),
        (f"({goal} (avoiding (at U (B))))", "proved"),
        (f"(check-proof ({goal} (avoiding (at T (B)))))", "invalid-witness"),
        ("(prove T (A) = (A) (avoiding (at T (A))))", "refused"),
    ]
    for q, expected in questions:
        rows = run(binary, page, q)
        if not rows[-1].startswith(f"(proof {expected} "):
            raise AssertionError((q, rows))
    for bad in ["(at T $x)", "(at T ^0)", "(at T)", "(other T (A))"]:
        run(binary, page, f"({goal} (avoiding {bad}))", refusal=True)
    # The condition can still visit B. It is not on the outer path.
    conditional = page + "(rewrite guarded (at T (A) ~> (D) (when (step T (B) (C)))))"
    rows = run(binary, conditional, "(prove T (A) ~> (D) (avoiding (at T (B))))")
    if len(rows) != 2 or not rows[-1].startswith("(proof proved ") or '"guarded"' not in rows[0]:
        raise AssertionError(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    controls(binary)
    rng = random.Random(3492)
    yes = no = 0
    for _ in range(72):
        edges = [(rng.randrange(6), rng.randrange(6), bool(rng.randrange(2)))
                 for _ in range(rng.randrange(3, 14))]
        start, end = rng.randrange(6), rng.randrange(6)
        cuts = {i for i in range(6) if rng.randrange(5) == 0}
        for rel in ["=", "~>", "~>*"]:
            if compare(binary, edges, start, end, rel, cuts):
                yes += 1
            else:
                no += 1
    if not yes or not no:
        raise AssertionError((yes, no))
    print(f"PASS: omitted states, {yes} proofs replayed, {no} refusals, premise and formation controls")


if __name__ == "__main__":
    main()
