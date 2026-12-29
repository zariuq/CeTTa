"""Measure distinct local contradictions with a reusable universal derivation."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
import tempfile

DEPTH = 8
INTRO = """!(import! &self relay (reverse))
!(import! &self mixed)
!(import-as! &self clauses cl)
!(import-as! &self superposition sp)
!(import-as! &self clause-check check)
!(bind! &sig (quote (Signature ((f 1) (g 1) (a 0)) ((p 1)))))
!(bind! &roots (quote (((Pos (p (g $x)))) ((Neg (p $x)) (Pos (p (f $x)))))))
"""


def nest(n, t):
    return "(f " * n + t + ")" * n


def argument(i):
    term = "a"
    for b in f"{i:07b}":
        term = f"({'fg'[int(b)]} {term})"
    return term


def prefix(offset):
    lines = []
    for i in range(DEPTH):
        parent = 0 if i == 0 else i + 1 + offset
        claim = nest(i + 1, "(g (idx 0))")
        lines.append(f"(Line (Resolve {parent} 0 1 0) (Contextual 1 (lam ((Pos (p {claim}))))))")
    return " ".join(lines)


def local(i, bad=False):
    arg = "a" if bad else f"(g {argument(i)})"
    return f"((Neg (p {nest(DEPTH, arg)})))"


def inputs(n, edit):
    return [f"(Branch ({local(i, edit and i == n//2)}) "
            f"((Line (Resolve {DEPTH+1} 0 {DEPTH+2} 0) (Contextual 0 ()))) {DEPTH+3})"
            for i in range(n)]


def run(binary, lang, src, measure=True):
    with tempfile.TemporaryDirectory(prefix="mixed-") as directory:
        path = Path(directory) / ("run." + lang)
        path.write_text(src + "\n")
        profile = ["--profile", "budget=30000000"] if lang == "tcalc" else []
        cmd = [binary, "--quiet", "--lang", lang, *profile, path]
        if measure:
            cmd = ["perf", "stat", "-x", ";", "-e", "instructions:u",
                   "/usr/bin/time", "-f", "rss=%M", *cmd]
        run = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, LC_ALL="C"))
    if run.returncode:
        raise RuntimeError(run.stderr[-400:] + run.stdout[-240:])
    if not measure:
        return run.stdout.strip()
    lines = run.stderr.splitlines()
    rss, = [int(x[4:]) for x in lines if x.startswith("rss=")]
    cost, = [int(x.split(";")[0]) for x in lines if ";instructions:u;" in x]
    return run.stdout.strip(), cost, rss


def addressed(binary, n, shared, op):
    edit = op == "edit"
    cases = inputs(n, edit)
    common = f"({prefix(0)})"
    source = INTRO + f"""!(bind! &prefix (quote {common}))
!(bind! &cases (quote ({" ".join(cases)})))
"""
    if op == "construct":
        # Generate the scoped frames for the supplied addresses. Require
        # their computed lines to be exactly the fixture, including order.
        source += """
(= (bench:make $base $program)
    (let $steps (mixed:steps &sig $base $program)
       (cl:append $base (map-atom $steps $s (index-atom (index-atom $s 1) 2)))))
(= (bench:finish $stock (Branch $local $tail $end))
    (let $rows (bench:make (cl:append $stock (cl:pack $local)) $tail)
       (if (== (index-atom $rows $end) (Contextual 0 ())) (Refuted $end) Wrong)))
!(bind! &rows (cl:pack &roots))
"""
        if shared:
            source += """!(bind! &history (bench:make &rows &prefix))
!(map-atom &cases $q (bench:finish &history $q))"""
        else:
            source += "!(map-atom &cases $q (bench:finish (bench:make &rows &prefix) $q))"
    elif shared:
        source += "!(mixed:branches &sig &roots &prefix &cases)"
    else:
        # Give the flat reader the validated roots once too. Only the
        # prefix is replayed per case, not signature and closure checks.
        source += """!(bind! &rows (if (and (check:valid-input &sig &roots) (sp:closed &prefix))
                       (cl:pack &roots) Invalid))
!(map-atom &cases $q
    (let $h (check:trace &sig &rows &prefix)
      (if (== $h Invalid) (Rejected prefix) (mixed:branch &sig (reverse $h) $q))))"""
    reply, cost, rss = run(binary, "relay", source)
    expected = ["(Rejected step)" if edit and i == n//2 else f"(Refuted {DEPTH+3})"
                for i in range(n)]
    if reply != "[(" + " ".join(expected) + ")]":
        raise AssertionError(reply[:300])
    copies = 1 if shared else n
    nodes = DEPTH * copies + n
    print(n, "ports" if shared else "flat", op,
          nodes, 2 * nodes, DEPTH + 2 + n, len(common)*copies + sum(map(len, cases)), cost, rss)


def challenge(binary, i):
    end = DEPTH + 3
    src = INTRO + f"""!(bind! &inputs (cl:append &roots (quote ({local(i)}))))
!(bind! &lines (quote ({prefix(1)}
    (Line (Resolve {end-1} 0 2 0) (Contextual 0 ())))))
!(let (Question $q) (mixed:question &sig &inputs &lines {end}) $q)"""
    text = run(binary, "relay", src, False)
    if not text.startswith("[(refutes ") or not text.endswith(")]"):
        raise AssertionError(text[:240])
    return text[1:-1]


def native(binary, goal, shared):
    imports = """!(import! &self theory)
!(import! &self refute)
"""
    mode = "Shared" if shared else "Plain"
    source = imports + f"""!(let (Evidence Superposition $q $proof $fields)
   (theory:inquire Superposition (refute:program) (quote {goal}) Explain 30000000)
   (theory:store-proof {mode} $proof))"""
    trace, cost, rss = run(binary, "relay", source)
    if not trace.startswith("[(QDag " if shared else "[(ByProof ") or not trace.endswith(")]"):
        raise AssertionError(trace[:150])
    proof = trace[1:-1]
    reread = imports + f"""!(theory:review-in Superposition (refute:program)
    (quote {goal}) (quote {proof}) 30000000 Check)"""
    ans, r_cost, r_rss = run(binary, "relay", reread)
    if ans != "[(Checked Superposition)]":
        raise AssertionError(ans[:100])
    return len(proof.encode()), cost, rss, r_cost, r_rss


def main():
    global DEPTH
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("cetta"))
    parser.add_argument("--sizes", nargs="+", type=int, default=[1, 2, 8, 32, 128])
    parser.add_argument("--native", action="store_true", help="also measure both Transform formats")
    parser.add_argument("--depth", type=int, default=DEPTH)
    opts = parser.parse_args()
    DEPTH = opts.depth
    if DEPTH < 1 or min(opts.sizes) < 1:
        parser.error("depth and sizes must be positive")
    binary = opts.binary.resolve(strict=True)
    totals = [[], []]
    print("depth", DEPTH)
    print("uses format operation nodes reads distinct bytes instructions peak_KiB")
    for n in sorted(opts.sizes):
        for shared in (False, True):
            for op in ("construct", "replay", "edit"):
                addressed(binary, n, shared, op)
        if opts.native:
            # One request per original local context, as supported natively.
            # Aggregate the first n measured requests; compare native formats
            # only to each other, not cold processes to one Relay batch.
            for i in range(len(totals[0]), n):
                goal = challenge(binary, i)
                for fmt in (0, 1):
                    totals[fmt].append(native(binary, goal, fmt == 1))
            for fmt, name in enumerate(("tree", "qdag")):
                sizes, costs, memories, checks, peaks = zip(*totals[fmt])
                nodes = (DEPTH + 1) * n
                for op, work, mem in [("construct", costs, memories), ("replay", checks, peaks)]:
                    print(n, name, op, nodes, 2 * nodes, DEPTH + n + 2, sum(sizes), sum(work), max(mem))


if __name__ == "__main__":
    main()
