#!/usr/bin/env python3
"""Replay connection proofs in native GSLT binders and check Relay finite models."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/tcalc"))
from check_authored_judgments import query
from guest_derivations import compile_source, display, forms
from check_contextual_gslt import run

BASE = ROOT / "examples/atp"
IMPORTS = "".join(f'!(import! &self {json.dumps(str(BASE / f))})\n'
                  for f in ("connection_tptp.metta", "connection_query.metta"))


def execute(binary, work, source):
    file = work / "article.metta"
    file.write_text(IMPORTS + source)
    result = subprocess.run([binary, "--lang", "petta", file], text=True, capture_output=True,
                            check=True, cwd=ROOT)
    if result.stderr:
        raise RuntimeError(result.stderr[:240])
    head, second, *values = forms(result.stdout)
    if head != "true" or second != "true":
        raise RuntimeError(result.stdout[:160])
    return values


def verify(binary, work, theory, cases):
    calls = [display(data) for data, _ in cases]
    answers, _ = query(binary, work, "connections", theory, *calls)
    expected = [f"(queried connection {'answered' if good else 'refused'})" for _, good in cases]
    if not calls or answers != expected:
        raise AssertionError((expected, answers))


def check_connections(binary, work, theory):
    values = execute(binary, work, r"""
(= (setup $goal)
   (let* (($m (new-space))
          ($_a (add-atom $m (row root (pos p))))
          ($_b (add-atom $m (row mixed (And (pos q) (Or (neg p) (Or (neg p) (pos q)))))))
          ($_c (add-atom $m (row goal $goal))))
      $m))
!(let* (($live (setup (neg q))) ($stale (setup (pos q))))
    (collapse
      (let $proof (cx:search $live root 4)
        (Pair (mc:query $live $proof) (mc:query $stale $proof)))))
!(let* (($m (new-space))
        ($_a (add-atom $m (row goal (Or (neg (p a)) (neg (p b))))))
        ($_b (add-atom $m (row rule (pos (p $x)))))
        ((Evidence $article $args) (cx:find $m (goal) 0 3)))
    (Instances (mc:query $m (Evidence $article $args))
               (mc:query $m (Evidence $article (() (a) (a))))
               (mc:query $m (Evidence $article (() (a) (b c))))))
!(let* (($m (new-space))
        ($_a (add-atom $m (row both (Or (pos (p $x)) (pos (q $x))))))
        ($_b (add-atom $m (row a (neg (p a)))))
        ($_c (add-atom $m (row b (neg (q b))))))
    (mc:query $m (Evidence (Connection both (Split (Extend a ()) (Extend b ()))) ((a) () ()))))
""")
    pairs, (tag, real, copied, extra), split = values
    if not pairs or tag != "Instances" or not any('"Reduce"' in display(a) for _, a, _ in pairs):
        raise AssertionError(values)
    cases = []
    for name, live, stale in pairs:
        if name != "Pair":
            raise ValueError(name)
        cases.extend([(live, True), (stale, False)])
    verify(binary, work, theory, cases + [(real, True), (copied, False), (extra, False), (split, False)])
    print(f"PASS: {len(pairs)} nested connection articles, stale sources and first-order instances")


def check_file(binary, work, theory, path, library, limit):
    root = f"(TPTP:LibraryRoot {json.dumps(str(library))})" if library else "TPTP:NoLibraryRoot"
    args = f"{json.dumps(str(path))} {root}"
    [value] = execute(binary, work, f"""
!(let (Matrix $_digest $source $starts) (cx:problem {args})
   (case (cx:solve $source $starts {limit})
      (((Refuted $proof) (Check (mc:query $source $proof)))
       ($miss $miss))))
""")
    if value == ("NoProofWithin", str(limit)):
        return None
    if value[0] != "Check" or len(value) != 2:
        raise ValueError((path.name, str(value)[:240]))
    verify(binary, work, theory, [(value[1], True)])
    actions, article = 0, value[1][-1]
    while article != ('"Halt"',):
        if not isinstance(article, tuple) or len(article) < 2 or actions >= limit:
            raise AssertionError((path, actions, limit))
        actions, article = actions + 1, article[-1]
    return actions


def check_reader(binary, work, theory):
    axioms = work / "Axioms"
    axioms.mkdir()
    rules = axioms / "bridge.ax"
    rules.write_text("fof(arrow,axiom, ! [X]: (p(X) => q(f(X)))).\nfof(base,axiom,p(a)).\n")
    goal, twin, bad = (work / f"{n}.p" for n in ("goal", "twin", "bad"))
    goal.write_text("include('Axioms/bridge.ax').\nfof(goal,conjecture,q(f(a))).\n")
    twin.write_text(goal.read_text().replace("f(a)", "f(b)"))
    bad.write_text("fof(goal,conjecture,q(f(a)).\n")
    root = f"(TPTP:LibraryRoot {json.dumps(str(work))})"
    source = f"{json.dumps(str(goal))} {root}"
    article, refusal = execute(binary, work, f"""
!(cx:prove {source} 7)
!(cx:prove {json.dumps(str(bad))} {root} 7)
""")
    if article[0] != "ClausalCertificate" or refusal[0] != "NoCertificate":
        raise AssertionError((article, refusal))
    saved = display(article)
    [check, query_data] = execute(binary, work, f"""
!(cx:recheck {source} {saved})
!(let (Matrix $_digest $s $_starts) (cx:problem {source})
    (mc:query $s {display(article[2])}))
""")
    if check != "Verified" or check_file(binary, work, theory, twin, work, 7) is not None:
        raise AssertionError("incorrect replay or satisfiable FOF twin")
    verify(binary, work, theory, [(query_data, True)])
    # Keep the root file, paths and earlier rows unchanged. An edit in an
    # included file must invalidate the certificate's source digest.
    with rules.open("a") as out:
        out.write("fof(extra,axiom,r(a)).\n")
    if execute(binary, work, f"!(cx:recheck {source} {saved})") != ["Rejected"]:
        raise AssertionError("stale include accepted")
    print("PASS: clausified FOF, saved proof, include edit, failed parse and satisfiable twin")


def offline(binary, work, theory):
    check_connections(binary, work, theory)
    examples = ROOT / "tests/atp/problems"
    check_reader(binary, work, theory)
    for name, expected in (("renaming_two_steps", True), ("renaming_two_steps_satisfiable", False),
                           ("factoring_two_clauses", True), ("factoring_two_clauses_satisfiable", False)):
        actions = check_file(binary, work, theory, examples / (name + ".p"), None, 7)
        if (actions is not None) != expected:
            raise AssertionError(name)
    print("PASS: clausal inputs, repeated literals and satisfiable controls")
    finite = run(binary, "--quiet", "--lang", "relay", ROOT / "examples/relay/finite_decision.metta")
    if finite.splitlines() != ["[(Paused 2 2)]", "[(NoModel 5)]", "[Rejected]",
                               "[(Satisfies 1)]", "[(Paused 1 0)]", "[(NoModel 1)]",
                               "[OutsideFragment]", "[Rejected]", "[Rejected]"]:
        raise AssertionError(finite)
    print("PASS: checked finite covers, models, partial search, stale inputs and forged covers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--tptp", type=Path, help="also check the held-out TPTP clause sets")
    parser.add_argument("--limit", type=int, default=7, help="maximum proof actions")
    args = parser.parse_args()
    binary = args.binary.resolve()
    with tempfile.TemporaryDirectory(prefix="atp-matrix-") as directory:
        work = Path(directory)
        theory = compile_source(binary, BASE / "Matrix.module", work)
        offline(binary, work, theory)
        if args.tptp:
            library = args.tptp.resolve()
            manifest = ROOT / "benchmarks/atp/cnf.txt"
            for line in manifest.read_text().splitlines():
                if line.startswith("test "):
                    name = line.split()[1]
                    path = library / "Problems" / name[:3] / (name + ".p")
                    n = check_file(binary, work, theory, path, library, args.limit)
                    print(name, f"checked in {n}" if n is not None else f"no proof within {args.limit}",
                          flush=True)


if __name__ == "__main__":
    main()
