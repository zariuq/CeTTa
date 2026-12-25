#!/usr/bin/env python3
"""Random theories: what a long session answers is what is answered alone.

usage: check_random_questions.py PROGRAM FIRST COUNT OUT [--against OTHER] [--events N] [--jobs N] [--values]

PROGRAM is tcalc_random_questions.c, linked with the calculus. The theories FIRST ... FIRST+COUNT-1 come from
random_theories.py; the claims in their answers are then asked again, some of them altered. With --against, a
second build of the program must print the same, byte for byte. A theory that is not read counts apart. What
differs is kept in OUT."""
import argparse
import collections
import concurrent.futures
import pathlib
import random
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent


def run(program, seed, events, folder):
    files = [folder / name for name in ("theory.tcalc", "other.tcalc", "extra.tcalc", "questions.txt")]
    try:
        done = subprocess.run([program, str(seed), str(events), *map(str, files)], capture_output=True, timeout=300)
    except subprocess.TimeoutExpired:
        return "timeout", b""
    return done.returncode, done.stdout + done.stderr


def tree(text):
    """The nested lists of a text."""
    stack = [[]]
    for token in re.findall(r'"(?:[^"\\\\]|\\\\.)*"|[()]|[^\s()"]+', text):
        if token == "(":
            stack.append([])
        elif token == ")":
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(token)
    return stack[0]


def text_of(node):
    return node if isinstance(node, str) else "(" + " ".join(map(text_of, node)) + ")"


def places(node, path=()):
    yield path
    if not isinstance(node, str):
        for i, part in enumerate(node):
            yield from places(part, path + (i,))


def replaced(node, path, new):
    if not path:
        return new
    return [replaced(part, path[1:], new) if i == path[0] else part for i, part in enumerate(node)]


def at(node, path):
    for i in path:
        node = node[i]
    return node


def altered(rng, claim, claims):
    """A claim with one part exchanged, a number changed, or a step of its evidence left out."""
    spots = [p for p in places(claim) if p]
    path = rng.choice(spots)
    part = at(claim, path)
    if isinstance(part, str) and re.fullmatch(r"\d+", part):
        return replaced(claim, path, str(int(part) + rng.choice([-1, 1])))
    if not isinstance(part, str) and len(part) > 1 and rng.random() < 0.3:
        out = rng.randrange(1, len(part))
        return replaced(claim, path, part[:out] + part[out + 1:])
    other = rng.choice(claims)
    same = [p for p in places(other) if isinstance(at(other, p), str) == isinstance(part, str)]
    return replaced(claim, path, at(other, rng.choice(same)))


def presented(rng, claim):
    """The same claim with the members of some lists in another order, or a member written twice. For a bag or a set
    this can be the same term."""
    for _ in range(rng.randint(1, 3)):
        spots = [p for p in places(claim) if not isinstance(at(claim, p), str) and len(at(claim, p)) > 2]
        if not spots:
            break
        path = rng.choice(spots)
        head, *members = at(claim, path)
        if rng.random() < 0.8:
            rng.shuffle(members)
        else:
            members.insert(rng.randrange(len(members) + 1), rng.choice(members))
        claim = replaced(claim, path, [head, *members])
    return claim


def claims_of(output, seed, count):
    """Questions about the claims that the answers contain: whether they hold, how they read, and altered ones."""
    rng = random.Random(seed)
    found = {}
    for line in output.decode().split("\n"):
        if line.startswith(("(edge (", "(reached (")):
            found[line] = None
    read = [tree(line) for line in found]
    claims = [forms[0][1] for forms in read if forms]  # a text with a line break in it is printed on two lines
    if not claims:
        return []
    out = []
    for _ in range(count):
        claim = rng.choice(claims)
        if rng.random() < 0.3:
            claim = presented(rng, claim)
        elif rng.random() < 0.5:
            claim = altered(rng, claim, claims)
            if isinstance(claim, str):
                continue
        written = text_of(claim)
        kind = rng.random()
        out.append(f"(check-proof {written})" if kind < 0.7 else f"(read-proof {written})" if kind < 0.85 else
                   f"(read-proof {written} (citations occurrences selections))")
    return out


def compare(options, seed, folder, counts):
    old = run(options.program, seed, options.events, folder)
    if old[0] == 3:
        return old, old
    new = run(options.against, seed, options.events, folder) if options.against else old
    for found, number in collections.Counter(re.findall(
            rb"\((\w+(?:-\w+)*) (yes|no|unfinished|failed) \(work|\((formed|normal) (yes|no|unfinished)|"
            rb"rule \d+: (yes|no|unfinished)", old[1])).items():
        parts = [p.decode() for p in found if p]
        counts[" ".join(parts) if len(parts) > 1 else "contract " + parts[0]] += number
    counts["session answers"] += int((re.findall(rb"session: (\d+) answers", old[1]) or [b"0"])[0])
    counts["at the limit in one of the two"] += int((re.findall(rb"different, (\d+) at the limit", old[1]) or [b"0"])[0])
    return old, new


def one(options, seed):
    folder = pathlib.Path(tempfile.mkdtemp(prefix=f"seed{seed}.", dir=options.work))
    try:
        subprocess.run([sys.executable, HERE / "random_theories.py", str(seed), folder, *["values"] * options.values], check=True)
        counts = collections.Counter()
        old, new = compare(options, seed, folder, counts)
        if old[0] == 3:
            return seed, "not read", counts
        if old == new and old[0] == 0:
            claims = claims_of(old[1], seed, options.claims)
            if claims:
                counts["claims"] += len(claims)
                (folder / "questions.txt").write_text("\n".join(claims) + "\n")
                old, new = compare(options, seed, folder, counts)
            if old == new and old[0] == 0:
                return seed, "same", counts
        kept = options.keep / str(seed)
        shutil.rmtree(kept, ignore_errors=True)
        shutil.copytree(folder, kept)
        (kept / "old.out").write_bytes(old[1])
        (kept / "new.out").write_bytes(new[1])
        return seed, f"DIFFERENT exit {old[0]}/{new[0]}", counts
    finally:
        shutil.rmtree(folder, ignore_errors=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("program", type=pathlib.Path)
    parser.add_argument("first", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("work", type=pathlib.Path)
    parser.add_argument("--against", type=pathlib.Path, help="another build of the program")
    parser.add_argument("--events", type=int, default=150)
    parser.add_argument("--claims", type=int, default=16)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--values", action="store_true", help="also rules whose result names a value of its own")
    options = parser.parse_args()
    options.program = str(options.program.resolve())
    options.against = str(options.against.resolve()) if options.against else None
    options.keep = options.work / "different"
    options.keep.mkdir(parents=True, exist_ok=True)
    verdicts, totals = collections.Counter(), collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(options.jobs) as pool:
        for seed, verdict, counts in pool.map(lambda s: one(options, s), range(options.first, options.first + options.count)):
            verdicts[verdict.split()[0] if verdict.startswith("DIFF") else verdict] += 1
            totals.update(counts)
            if verdict.startswith("DIFF"):
                print(seed, verdict, flush=True)
    print(dict(verdicts))
    print(", ".join(f"{name}: {number}" for name, number in sorted(totals.items())))
    return 1 if verdicts["DIFFERENT"] else 0


if __name__ == "__main__":
    sys.exit(main())
