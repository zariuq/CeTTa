"""Observe named call sites in the original SWI-PeTTa evaluator."""

from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
import petta_corpus_manifest as corpus
from petta_examples import observe, outcome


# Git counts the files that it writes only when that takes a while.
GIT_COUNTS = re.compile(r"^[A-Z][a-z]+ [a-z]+: +\d+% \(\d+/\d+\)(, done\.)?\n", re.MULTILINE)


def classify(name, reference, candidate, same_stdout, verdict):
    # The reference halts after the scripted REPL expression. The native
    # run must still be live when its supervisor observes that prefix.
    if (name == "repl.metta" and reference.exit == 0 and
            candidate.exit == corpus.PREFIX_SEEN and same_stdout and
            reference.stderr == candidate.stderr):
        return "PREFIX"
    if (reference.exit == candidate.exit == 0 and same_stdout and
            reference.stderr == candidate.stderr):
        return "MATCH"
    if name == "callquoteevalreduce.metta" and reference.exit == 0 and verdict == "DIFF":
        return "DIFF"
    # Git omits the final progress line on some local transports.
    if (name == "git_import2.metta" and reference.exit == candidate.exit == 0 and
            same_stdout and not candidate.stderr and GIT_COUNTS.sub("", reference.stderr) in (
                corpus.LOCAL_CLONE_PROGRESS, corpus.LOCAL_CLONE_PROGRESS.removesuffix("done.\n"))):
        return "GIT_DIAGNOSTICS"
    if (name in {"python.metta", "python_import.metta", "remove_atom_result.metta"}
            and reference.exit == 1 and candidate.exit == 0 and verdict == "PASS"
            and "❌" in reference.stdout and reference.stderr == candidate.stderr):
        return "REFERENCE_FAILURE"
    return "FAIL"


def compare_native(native, base, work, name, entry, check, reference, start, end):
    path = corpus.golden_file(corpus.DEFAULT_GOLDEN_DIR, name)
    golden = path.read_text() if path.is_file() else None
    before = time.time()
    candidate = corpus.run_example(
        "cetta", native, work / "native", name, entry["timeout"],
        fixture=corpus.CONTROLLED_CASES.get(name), overlay=check.overlays.get(name),
        scratch=work, clone_root=base, expected_prefix=golden,
        arguments=("--profile", "extended"))
    after = time.time()
    left = observe(name, reference, start, end)
    right = observe(name, candidate, before, after)
    same = corpus.stdout_observation_equal(
        left, right, entry.get("observation", corpus.STDOUT_EXACT_STREAM))
    try:
        verdict = outcome(entry, candidate, golden)
        status = classify(name, reference, candidate, same, verdict)
    except ValueError as error:
        print(name, error, flush=True)
        status = "FAIL"
    result = dict(status=status, reference_exit=reference.exit, native_exit=candidate.exit,
                  stdout=same, stderr=reference.stderr == candidate.stderr)
    return candidate, result


def prolog_path(path):
    return "'" + str(path.resolve()).replace("\\", "\\\\").replace("'", "''") + "'"


def check_space_projections(swipl, base, native, work):
    """Compare the original space with the same rows as native clauses."""
    facts = ["U,U", "leaf,[box,leaf]", "V,V"]
    # A rejected projection drops only that proof. A later conjunct
    # sees each surviving proof, including both copies of a row.
    cases = [
        (["X,[box,X]"], "ok", "[ok,ok,ok]"),
        (["X,[box,X]"], "X", "[leaf]"),
        (["X,X"], "ok", "[ok,ok]"),
        (["a,b"], "no", "[]"),
        (["X,[box,X]", "a,a"], "ok", "[ok,ok,ok,ok,ok,ok]"),
        (["X,[box,X]", "a,a"], "X", "[leaf,leaf]"),
    ]
    reference = [f"add_sexp('&probe',[edge,{row}])" for row in facts]
    clauses = work / "projection.pl"
    clauses.write_text("".join(f"edge({row}).\n" for row in facts))
    queries = []
    for i, (patterns, value, _) in enumerate(cases):
        goals = ",".join(f"edge({p}),acyclic_term({value})" for p in patterns)
        rows = ",".join(f"[edge,{p}]" for p in patterns)
        pattern = rows if len(patterns) == 1 else f"[',',{rows}]"
        reference.append(f"findall(A,match('&probe',{pattern},{value},A),R{i}),write(R{i}),nl")
        queries.append(f"findall({value},({goals}),R{i}),write(R{i}),nl")
    expected = "".join(row + "\n" for _, _, row in cases)

    def check(label, command, expected=expected):
        run = subprocess.run(command, text=True, capture_output=True, timeout=30)
        if (run.returncode, run.stdout, run.stderr) != (0, expected, ""):
            raise SystemExit(f"{label} projections returned {run.returncode}, "
                             f"{run.stdout!r}, {run.stderr!r}, expected {expected!r}")

    check("SWI-PeTTa", [swipl, "-q", "-f", "none", "-s", base / "src/spaces.pl",
                        "-g", ",".join(reference), "-t", "halt"])
    check("native SWI-PeTTa", [native, "--lang", "prolog", "--profile", "swi", "--query",
                               ",".join(reference) + ",halt.", base / "src/spaces.pl"])
    for profile in ("iso", "iso-strict"):
        check(profile, [native, "--lang", "prolog", "--profile", profile, "--query",
                        ",".join(queries) + ",halt.", clauses])
    print(f"PASS: {len(cases)} SWI-PeTTa space projections with native spaces.pl and both ISO projections")

    # A variable parsed twice in a row must still be one slot after
    # installation, lookup and a subsequent removal of the other rows.
    path = work / "flow.pl"
    files = ("ext_points.pl", "parser.pl", "filereader.pl", "spaces.pl")
    joined = ",".join(prolog_path(base / "src" / name) for name in files)
    path.write_text(":- ensure_loaded([" + joined + "]).\n" + """
load_line(Line) :- sread(Line, T), 'add-atom'(kb, T, true).
check :-
    load_line("(edge $x $x)"),
    findall(K, match(kb,[edge,jane,X],X,K), Reflexive),
    findall(no, match(kb,[edge,rain,snow],no,_), Impossible),
    load_line("(edge jane alex)"), load_line("(edge jane alex)"),
    load_line("(friend alex)"),
    findall(Y, match(kb,[',',[edge,jane,Z],[friend,Z]],Z,Y), Proofs),
    'remove-atom'(kb,[edge,jane,alex],Removed),
    findall(Y, match(kb,[edge,jane,Z],Z,Y), After),
    writeq([Reflexive,Impossible,Proofs,Removed,After]), nl.
""", encoding="utf-8")
    result = "[[jane],[],[alex,alex],true,[jane]]\n"
    check("SWI reader and space", [swipl, "-q", "-f", "none", "-s", path, "-g", "check,halt"], result)
    check("native reader and space", [native, "--lang", "prolog", "--profile", "swi",
                                      "--query", "check,halt.", path], result)
    print("PASS: original PeTTa reader, insertion, repeated variable, join and removal")


def check_reader(swipl, base, native, work, entries):
    """Run the same two original PeTTa files on every source, before translation."""
    paths = [base / "examples" / e["name"] for e in entries]
    program = "".join(f":- ensure_loaded({prolog_path(base / 'src' / name)}).\n"
                      for name in ("parser.pl", "filereader.pl"))
    program += "".join(f"example({i},{prolog_path(path)}).\n" for i, path in enumerate(paths))
    # Keep every original string, classification and variable occurrence.
    # Comparing a whole file also checks that variables in different forms
    # were freshened independently. The harness does no MeTTa parsing.
    program += """
parse_all([], []).
parse_all([F|Fs], [T|Ts]) :- parse_form(F,T), parse_all(Fs,Ts).
parsed_file(Path, Parsed) :-
    read_file_to_string(Path, Source, []), string_codes(Source, Cs),
    strip(Cs,0,Codes), phrase(top_forms(Forms,1),Codes), parse_all(Forms,Parsed).
"""
    oracle_program = program + """
reference :-
    example(I,Path), once(parsed_file(Path,Actual)), length(Actual,Count),
    write_term(want(I,Count,Actual), [quoted(true),ignore_ops(true)]), write('.'), nl,
    fail.
reference.
"""
    probe = work / "reader.pl"
    probe.write_text(oracle_program, encoding="utf-8")
    oracle = subprocess.run([swipl, "-q", "-f", "none", "-s", probe,
                             "-g", "reference", "-t", "halt"],
                            text=True, capture_output=True, timeout=90)
    rows = oracle.stdout.splitlines()
    if (oracle.returncode or oracle.stderr or len(rows) != len(paths) or
            any(not row.startswith(f"want({i},") for i, row in enumerate(rows))):
        raise SystemExit(f"SWI reader failed after {len(rows)} files, {oracle.stderr[:500]}")
    counts = [int(row.split(",", 2)[1]) for row in rows]
    probe.write_text(program + oracle.stdout + """
check :-
    example(I,Path), want(I,Count,Expected), once(parsed_file(Path,Actual)),
    Actual =@= Expected, writeq(got(I,Count,Actual)), write('.'), nl, fail.
check.

% Read the native terms as data. A second comparison in the reference
% catches distinctions lost by both the native reader and its matcher.
reverse_check :-
    forall(want(I,N,Expected),
           (read_term(user_input,T,[]), T =@= got(I,N,Expected))),
    read_term(user_input,end_of_file,[]).
""", encoding="utf-8")
    run = subprocess.run([native, "--lang", "prolog", "--profile", "swi", "--query",
                          "check,halt.", probe], text=True, capture_output=True, timeout=120)
    actual = run.stdout.splitlines()
    if (run.returncode or run.stderr or len(actual) != len(paths)):
        got = {row.split(",", 1)[0] for row in actual}
        missing = [p.name for i, p in enumerate(paths) if f"got({i}" not in got]
        raise SystemExit(f"native reader disagreement {missing[:8]}, {run.stderr[:500]}")
    back = subprocess.run([swipl, "-q", "-f", "none", "-s", probe,
                           "-g", "reverse_check", "-t", "halt"],
                          input=run.stdout, text=True, capture_output=True, timeout=90)
    if back.returncode or back.stderr or back.stdout:
        raise SystemExit(f"SWI could not confirm the native reader output, {back.stderr[:500]}")
    print(f"PASS: native SWI reader in both directions, {sum(counts)} forms in "
          f"{len(paths)} original examples")
    return program, counts


def check_translator(swipl, base, native, work, reader_program, file_count):
    """Check the compiler and publication of each file's non-runnable forms."""
    files = ("ext_points.pl", "spaces.pl", "translator.pl")
    joined = ",".join(prolog_path(base / "src" / name) for name in files)
    program = reader_program + ":- ensure_loaded([" + joined + "]).\n" + r"""
:- use_module(library(apply)).
:- use_module(library(occurs), [sub_term/2]).
:- use_module(library(yall), except([(/)/3])).
:- use_module(library(error), [is_of_type/2]).
:- dynamic fun/1, arity/2, translator_rule/1.

% The surrounding application owns these registries.
install(Line, Ref) :-
    sread(Line, Term),
    translate_equation(Term, Clause),
    assertz(Clause, Ref).

check :-
    nb_linkval(petta_translation, outer),
    install("(= (pl_identity $x) $x)", I),
    install("(= (pl_first (cons $x $xs)) $x)", F),
    install("(= (pl_choose $x) (superpose ($x $x b)))", C),
    install("(= (pl_group $x) (collapse (superpose (c $x $x))))", G),
    nb_getval(petta_translation, outer),
    findall(X, pl_identity(atom, X), Id),
    findall(X, pl_first([start, tail], X), First),
    findall(X, pl_first([], X), Missing),
    findall(X, pl_choose(a, X), Many),
    findall(X, pl_group(d, X), All),
    writeq([Id,First,Missing,Many,All]), nl,
    erase(I), erase(F), erase(C), erase(G),
    \+ pl_choose(a,_),
    findall(Vs,group_arg_chains([k(_)-one,q-two,k(_)-three,k(_,_)-four],_,Vs),Buckets),
    X1=f(X1), X2=f(f(X2)),
    findall(Vs,group_arg_chains([X1-one,q-two,X2-three],_,Vs),Cycles),
    unique_chains([], [a(U),b,a(_),a(_,_),b], [a(W),b,a(_,_)]), U==W,
    writeq([Buckets,Cycles]), nl.

check_space :-
    retractall(silent(_)), assertz(silent(true)),
    process_metta_string("(edge $x $x)\n(= (id $x) $x)\n(edge a b)", Results, test_space, space_only),
    findall(Z,match(test_space, [edge,a,Y],Y,Z), Edges),
    findall(Z,match(test_space, [=,[id,a],Y],Y,Z), Rules),
    writeq([Results,Edges,Rules]), nl.

prepare(isolated, _, _).
prepare(signatures, _, Forms) :-
    forall(retract(without_equations(_,_,Ref)), erase(Ref)),
    retractall(fun(_)), retractall(arity(_,_)), retractall(not_called(_,_)),
    register_file_functions(Forms).

equation(Mode, row(I, Text, Clause, Uses)) :-
    example(I, Path), once(parsed_file(Path, Forms)), prepare(Mode, I, Forms),
    member(parsed(function, Text, Term), Forms),
    (Mode == isolated -> retractall(arity(_,_)) ; true),
    Term = [=,[Name|_],_],
    retractall(not_called(_,Name)),
    translate_equation(Term, Clause),
    findall(Target,not_called(Target,Name),Uses).

inventory(Forms, Count, Definitions) :-
    findall(Kind, (member(parsed(Kind,_,_),Forms),Kind \== runnable), Kinds),
    length(Kinds, Count), findall(1,member(function,Kinds),Equations), length(Equations,Definitions).
inventory :-
    example(_, Path), once(parsed_file(Path, Forms)), inventory(Forms, N, K),
    write(N), write(' '), write(K), nl, fail.
inventory.

emit(Row) :- write_term(Row,[quoted(true),ignore_ops(true)]), write('.'), nl.
reference(Mode) :- equation(Mode, Row), emit(Row), fail.
reference(_).

compare_rows(Mode) :-
    equation(Mode, Row), read_term(user_input, Expected, []),
    ( Row =@= Expected -> emit(Row) ; throw(mismatch(Row, Expected)) ), fail.
compare_rows(_) :- read_term(user_input, End, []), End == end_of_file.
"""
    program += Path(__file__).with_name("petta_registration.pl").read_text(encoding="utf-8")
    probe = work / "translator_test.pl"
    probe.write_text(program, encoding="utf-8")

    def run(engine, goal, data=""):
        if engine == swipl:
            args = [swipl, "-q", "-f", "none", "-s", probe, "-g", goal, "-t", "halt"]
        else:
            args = [native, "--lang", "prolog", "--profile", "swi", "--query",
                    goal + ",halt.", probe]
        result = subprocess.run([*args, "--", "--silent"], input=data,
                                capture_output=True, text=True, timeout=120)
        if result.returncode or result.stderr:
            raise SystemExit(f"translator {engine} {goal} failed after "
                             f"{len(result.stdout.splitlines())} rows, {result.stderr[:500]}")
        return result.stdout

    expected = ("[[atom],[start],[],[a,a,b],[[c,d,d]]]\n"
                "[[[one,three],[two],[four]],[[one,three],[two]]]\n"
                "[[],[a,b],[a]]\n")
    for engine in (swipl, native):
        observed = run(engine, "check,check_space")
        if observed != expected:
            raise SystemExit(f"translator execution disagreed on {engine}: {observed!r}")
        observed = run(engine, "check_atomic,check_refresh")
        if observed != "ok\n[[[pl_late,v]],[v],true,[[pl_late,v]]]\n":
            raise SystemExit(f"PeTTa registration or recompilation failed on {engine}: {observed!r}")
    print("PASS: original PeTTa translation, atomic registration, retries, refresh and erasure")

    counts = [tuple(map(int, row.split())) for row in run(swipl, "inventory").splitlines()]
    if len(counts) != file_count or not all(len(pair) == 2 for pair in counts):
        raise SystemExit("incomplete reference form inventory")
    # Each engine reads the other one's output. This also observes the
    # sharing between the compiled head, body and recorded dependencies.
    for mode in ("isolated", "signatures"):
        rows = run(swipl, f"reference({mode})")
        lines = rows.splitlines()
        sources = {line.split(",", 1)[0] for line in lines}
        if any(not row.startswith("row(") for row in lines):
            raise SystemExit(f"unexpected output in {mode} translation")
        per_file = Counter(int(row[4:].split(",", 1)[0]) for row in lines)
        if per_file != Counter({i: k for i, (_, k) in enumerate(counts) if k}):
            raise SystemExit(f"missing or extra equations in {mode} translation")
        compare = f"compare_rows({mode})"
        observed = run(native, compare, rows)
        if (len(observed.splitlines()) != len(lines) or
                len(run(swipl, compare, observed).splitlines()) != len(lines)):
            raise SystemExit(f"SWI could not confirm the {mode} equation sequence")
        print(f"PASS: {len(lines)} equations from {len(sources)} original PeTTa examples ({mode})")

    forms = clauses = exact = 0
    for i in range(file_count):
        rows = run(native, f"emit_file({i})")
        summary = run(swipl, f"check_file({i})", rows)
        n, installed, direct = map(int, summary.split())
        if (n, installed) != counts[i]:
            raise SystemExit(f"file {i}: expected {counts[i]} forms and definitions, got {n, installed}")
        forms += n
        clauses += installed
        exact += direct
    print(f"PASS: {file_count} files, {forms} non-runnable forms, {clauses} installed clauses "
          f"({exact} direct variants, {clauses-exact} after reference recompilation)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--petta-dir", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native", type=Path, help="Compare the SWI-free PeTTa evaluator")
    args = parser.parse_args()
    base, out = args.petta_dir.resolve(), args.out.resolve()
    check = corpus.check_corpus(base, corpus.DEFAULT_MANIFEST, corpus.DEFAULT_OVERLAY_DIR,
                                corpus.DEFAULT_GOLDEN_DIR, True)
    revision = corpus.parse_base(check.manifest["base"])[1]
    if corpus.git_head(base)[1] != revision:
        raise SystemExit(f"expected PeTTa at {revision}")
    if check.problems or check.entry_problems:
        raise SystemExit(str(check.problems or check.entry_problems))
    swipl = shutil.which("swipl")
    if not swipl:
        raise SystemExit("use the patched SWI-PeTTa reference installation")
    out.mkdir(parents=True, exist_ok=True)
    sites = defaultdict(set)
    exits = Counter()
    failures = []
    compared = {}
    with tempfile.TemporaryDirectory(dir=out) as directory:
        work = Path(directory)
        root = work / "base"
        corpus.copy_base(base, root)
        if args.native:
            corpus.copy_base(base, work / "native")
            args.native = args.native.resolve()
            check_space_projections(swipl, base, args.native, work)
            program, _ = check_reader(swipl, base, args.native, work, check.manifest["entries"])
            check_translator(swipl, base, args.native, work, program, len(check.manifest["entries"]))
            os.environ["CETTA_PETTA_SEARCH_MACHINE"] = "1"
        # Keep the original run.sh flags, paths and optional libraries.
        # The temporary launcher adds one goal before initialization(main).
        launcher = work / "swipl"
        launcher.write_text("""#!/bin/sh
exec "$PETTA_REFERENCE_SWIPL" -g 'getenv(petta_probe,File),use_module(File,[]),petta_coverage:start' "$@"
""")
        launcher.chmod(0o700)
        for entry in check.manifest["entries"]:
            name = entry["name"]
            path = work / (name + ".tsv")
            fixture = corpus.CONTROLLED_CASES.get(name)
            if fixture and fixture.get("mode") == "prefix":
                # A supervisor normally stops the live REPL. End it explicitly
                # after the same expression so SWI runs the at_halt observer.
                fixture = dict(fixture, mode="complete",
                               stdin=fixture["stdin"] + "(callPredicate (Predicate (halt 0)))\n")
            env = corpus.fixture_environment(corpus.REPO_ROOT, fixture)
            env.update(PETTA_REFERENCE_SWIPL=swipl, PETTA_COVERAGE_OUTPUT=str(path),
                       petta_probe=str(Path(__file__).with_suffix(".pl").resolve()),
                       PATH=str(work) + os.pathsep + env["PATH"])
            start = time.time()
            run = corpus.run_example(
                "swi", None, root, name, entry["timeout"], fixture=fixture,
                overlay=check.overlays.get(name), scratch=work, clone_root=base,
                environment=env)
            end = time.time()
            corpus.write_run_outputs(out, name, run)
            exits[run.exit] += 1
            if run.exit not in (0, 1) or not path.is_file() or not path.stat().st_size:
                failures.append(name)
                continue
            if name == "repl.metta":
                golden = corpus.golden_file(corpus.DEFAULT_GOLDEN_DIR, name)
                if run.stdout != golden.read_text():
                    failures.append(name)
                    continue
            if args.native:
                candidate, result = compare_native(
                    args.native, base, work, name, entry, check, run, start, end)
                corpus.write_run_outputs(out / "native", name, candidate)
                compared[name] = result
                if result["status"] == "FAIL":
                    failures.append(name)
                if result["status"] != "MATCH":
                    print(f"{name} {result}", flush=True)
            for line in path.read_text().splitlines():
                file, kind, predicate = line.split("\t")
                sites[file, kind, predicate].add(name)
    with (out / "observed.tsv").open("w") as stream:
        print("file\tkind\tindicator\tcount\texamples", file=stream)
        for (file, kind, pred), examples in sorted(sites.items()):
            print(file, kind, pred, len(examples), ",".join(sorted(examples)),
                  sep="\t", file=stream)
    print(f"Reference exits {dict(exits)}, observed {len(sites)} file/indicator pairs")
    if args.native:
        (out / "comparison.json").write_text(json.dumps({
            "base": check.manifest["base"], "examples": compared
        }, sort_keys=True, indent=2) + "\n")
        print("Independent SWI-PeTTa comparison", dict(Counter(
            v["status"] for v in compared.values())))
    if failures:
        raise SystemExit(f"incomplete coverage or unexpected results for {failures}")
    if not sites:
        raise SystemExit("the reference produced no coverage observations")


if __name__ == "__main__":
    main()
