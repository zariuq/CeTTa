#!/usr/bin/env python3
"""Replay a retained compiled program through lang:run and lang:resume."""

import argparse
import csv
import json
import os
from pathlib import Path
import sys

from check_mixed_calls import FACTS, PROGRAM
from rulec_compare import METTAPEDIA, ROOT, read_program, run

sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(ROOT / "tools/rulec"))
sys.path.insert(0, str(ROOT / "tests/support"))
from build_datalog_source_execution import build
from build_lean_source_compilers import call_provider
from check_lang_library import raw
from library_spelling import read_forms


ORDERED_PROJECTION = """
.decl Link(x:number, k:number)
.input Link
.decl LinkValue(k:number, y:number)
.input LinkValue
.decl OrderedPair(x:number, y:number)
.output OrderedPair
OrderedPair(X,Y) :- Link(X,K), LinkValue(K,Y).
"""


def build_package(cetta, compiler, rulec, lean_root, source, package, output):
    ordinary = output / "SourceCompiler.module"
    reply = call_provider(compiler, "package", os.path.relpath(compiler, output))
    if not reply["ok"]:
        raise ValueError(reply["message"])
    ordinary.write_text(reply["value"]["module"])
    wire, _ = read_program(cetta, source, output, 240, package=ordinary)
    build(rulec, wire, compiler, output / "DatalogExecution.so", package, lean_root)


def checkpoint_control(package, additions, program):
    source = raw(program)
    path = json.dumps(str(package.resolve()))
    facts = additions.replace("&input", "&stable")
    inert = "\n".join(f"!(add-atom &stable (Left {index} 9 10))" for index in range(1000, 1512))
    return '''
!(bind! &stable (new-space))
!(bind! &before (new-space))
!(bind! &warm (new-space))
!(bind! &cold (new-space))
!(add-atom &stable (Left 0 42 42))
!(add-atom &stable (Link 5 1))
!(add-atom &stable (Link 4 2))
!(add-atom &stable (Link 5 3))
!(add-atom &stable (LinkValue 2 7))
!(add-atom &stable (LinkValue 3 7))
(= (check:native-cuts $value $cuts $left)
   (case $value
     (((LangPendingV1 $cursor)
        (case (langdef:source-cursor-state $cursor)
          (((LangCursorStateV1 (LangNativeExecutionV1 $run $sink $capture))
             (if (> $left 0)
               (check:native-cuts (lang:resume $value 16) (+ $cuts 1) (- $left 1))
               CheckpointExhaustedV2))
           ($other (CheckpointMeasuredV2 $cuts (check:finish $value 10000))))))
      ($other (CheckpointMeasuredV2 $cuts $other)))))
(= (check:measure (ReadyV1 $pending)) (check:native-cuts $pending 0 1000))
(= (check:input-refusal (LangSourceErrorV1 (SourceDiagnosticV1 $source $reason))) $reason)
''' + inert + '\n' + facts + f'''
!(let* (($language (lang:load {path}))
         ($initial (check:measure
           (check:await-native (lang:run $language &stable &before 0 {source}) 1000)))
         ($_ (add-atom &stable (First 42 10)))
         ($_ (add-atom &stable (Right 7 -17)))
         ($_ (add-atom &stable (Right 7 100)))
         ($_ (add-atom &stable (LinkValue 1 7)))
         ($warm (check:measure
           (check:await-native (lang:run $language &stable &warm 0 {source}) 1000)))
         ($fresh (lang:load {path}))
         ($cold (check:measure
           (check:await-native (lang:run $fresh &stable &cold 0 {source}) 1000))))
   (let* (($published-warm (collapse (get-atoms &warm)))
           ($published-cold (collapse (get-atoms &cold)))
           ($_ (add-atom &stable (Right 404 invalid)))
           ($invalid-warm (check:input-refusal (check:finish (lang:eval $language &stable 0 {source}) 10000)))
           ($invalid-cold (check:input-refusal (check:finish (lang:eval $fresh &stable 0 {source}) 10000))))
     (println! (CheckpointV2 $initial $warm $cold $published-warm $published-cold
       $invalid-warm $invalid-cold))))
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("cetta", "package", "souffle", "output"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--compiler", type=Path, help="build PACKAGE using this checked source provider")
    parser.add_argument("--rulec", type=Path, help="compile the native image when building PACKAGE")
    parser.add_argument("--lean-root", type=Path, default=METTAPEDIA / "lean/mettapedia")
    args = parser.parse_args()
    if bool(args.compiler) != bool(args.rulec):
        parser.error("--compiler and --rulec are required together")
    output = args.output.resolve()
    output.mkdir(parents=True)
    program = PROGRAM
    if args.compiler:
        program = program.replace("A != B.", "A != B, Y <= 99.") + ORDERED_PROJECTION
    source = output / "program.dl"
    source.write_text(program)
    if args.compiler:
        build_package(args.cetta.resolve(), args.compiler.resolve(), args.rulec.resolve(),
                      args.lean_root.resolve(), source, args.package.resolve(), output)
    facts, observed = output / "facts", output / "souffle"
    facts.mkdir()
    observed.mkdir()
    for relation, rows in FACTS.items():
        (facts / f"{relation}.facts").write_text("".join(
            "\t".join(map(str, row)) + "\n" for row in rows))
    if args.compiler:
        for empty in ("Link.facts", "LinkValue.facts"):
            (facts / empty).touch()
    run([args.souffle.resolve(), "-F", facts, "-D", observed, source], ROOT, 60)
    with (observed / "Answer.csv").open(newline="") as answer:
        expected = set(map(tuple, csv.reader(answer, delimiter="\t")))

    additions = "\n".join(f"!(add-atom &input ({relation} {' '.join(map(str, row))}))"
        for relation, rows in FACTS.items() for row in rows)
    fallback = raw(".decl Fallback(x:number)\n.output Fallback\nFallback(77).")
    driver = output / "public.metta"
    driver.write_text('''!(import! &self lang)
!(bind! &input (new-space))
!(bind! &output (new-space))
(= (check:await-native $value $left)
   (case $value
     (((LangPendingV1 $cursor)
       (case (langdef:source-cursor-state $cursor)
         (((LangCursorStateV1 (LangNativeExecutionV1 $run $sink $capture)) (ReadyV1 $value))
          ($other (if (> $left 0)
             (check:await-native (lang:resume $value 1) (- $left 1))
             (StillWaitingV1 $value))))))
      ($other (NativeNotSelectedV1 $other)))))
(= (check:finish $value $left)
   (case $value
     (((LangPendingV1 $cursor)
       (if (> $left 0) (check:finish (lang:resume $value 7) (- $left 1)) $value))
      ($other $other))))
(= (check:fallback $value $left)
   (case $value
     (((LangPendingV1 $cursor)
       (case (langdef:source-cursor-state $cursor)
         (((LangCursorStateV1 (LangNativeExecutionV1 $run $sink $capture)) IncorrectNativeSelectionV1)
          ($other (if (> $left 0) (check:fallback (lang:resume $value 1) (- $left 1)) $value)))))
      ($other $other))))
(= (check:publish (ReadyV1 $pending))
   (let* (($cut (lang:resume $pending 2))
          ($_ (println! (NativeCutV1 (case $cut (((LangPendingV1 $cursor) Pending) ($other $other))))))
          ($_ (println! (BeforeResumeV1 (size-atom (collapse (match &output (Answer $x $y) yes))))))
          ($_ (remove-atom &input (Edge 11 12)))
          ($_ (add-atom &input (Last 11 9)))
          ($_ (add-atom &input (Right 9 22)))
          ($done (check:finish $cut 10000))
          ($same (lang:resume $pending 10000)))
     (println! (PublicExecutionV1 $done $same (collapse (match &output (Answer $x $y) (Answer $x $y)))))))
''' + additions + f'''
!(let $language (lang:load {json.dumps(str(args.package.resolve()))})
   (check:publish (check:await-native (lang:run $language &input &output 0 {raw(program)}) 1000)))
!(let $language (lang:load {json.dumps(str(args.package.resolve()))})
   (println! (FallbackExecutionV1 (check:fallback
     (lang:eval $language &input 0 {fallback}) 10000))))
''')
    if args.compiler:
        with driver.open("a") as stream:
            stream.write(checkpoint_control(args.package, additions, program))
    proof, _ = run([args.cetta.resolve(), "--lang", "petta", "--profile", "extended", driver], ROOT, 240)
    (output / "stdout.txt").write_text(proof.stdout)
    (output / "stderr.txt").write_text(proof.stderr)
    assert not proof.stderr, proof.stderr
    keyed = {}
    for line in proof.stdout.splitlines():
        if line.startswith(("(NativeCutV1 ", "(BeforeResumeV1 ", "(PublicExecutionV1 ", "(FallbackExecutionV1 ",
                            "(CheckpointV2 ")):
            form = read_forms(line)[0]
            keyed[str(form[0])] = form[1:]
    needed = {"NativeCutV1", "BeforeResumeV1", "PublicExecutionV1", "FallbackExecutionV1"}
    if args.compiler:
        needed.add("CheckpointV2")
    if set(keyed) != needed:
        raise ValueError(f"missing public execution controls {needed - set(keyed)}\n{proof.stdout[-3000:]}")
    assert keyed["NativeCutV1"] == ["Pending"] and keyed["BeforeResumeV1"] == ["0"], keyed
    done, again, published = keyed["PublicExecutionV1"]
    assert done[0] == "LangCompleteV1" and done == again, keyed
    for values in (done[1], published):
        assert all(atom[0] == "Answer" for atom in values), values
        assert len(values) == len(expected) and {tuple(map(str, atom[1:])) for atom in values} == expected, values
    assert keyed["FallbackExecutionV1"] == [["LangCompleteV1", [["Fallback", "77"]]]], keyed
    print("Public retained execution, completion aliases, and a different program's fallback passed.")
    if args.compiler:
        initial, warm, cold, warm_publication, cold_publication, invalid_warm, invalid_cold = keyed["CheckpointV2"]
        assert all(record[0] == "CheckpointMeasuredV2" for record in (initial, warm, cold)), keyed
        assert initial[2][0] == "LangCompleteV1" and warm[2][0] == "LangCompleteV1", keyed
        assert warm[2] == cold[2] and warm_publication == cold_publication, keyed
        assert int(warm[1]) < int(cold[1]), keyed
        extra = {("0", "99"), ("0", "13"), ("0", "-17"), ("1", "-17"), ("4", "-17")}
        assert {(str(x), str(y)) for name, x, y in warm[2][1] if name == "Answer"} == expected | extra, keyed
        formerly = [str(x) for name, x, _ in initial[2][1] if name == "OrderedPair"]
        recently = [str(x) for name, x, _ in warm[2][1] if name == "OrderedPair"]
        assert formerly == ["4", "5"] and recently == ["5", "4"], keyed
        assert invalid_warm == invalid_cold == [
            "NonPrimitiveInputV1", '"Right"', ["SourceInputFieldsErrorV1", "Symbol"]
        ], keyed
        print(f"Public append checkpoint preserved results, order, and refusals "
              f"with {warm[1]} native work cuts versus {cold[1]} on a fresh compiler.")


if __name__ == "__main__":
    main()
