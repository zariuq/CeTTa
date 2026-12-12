RuleC on positive Datalog
=========================

Supply a Datalog source file, its tab-separated input facts, and a fresh
output directory. Use a CeTTa image with the checked Datalog language installed.

  python3 benchmarks/datalog/rulec_compare.py PROGRAM FACTS OUTPUT \
    --cetta CETTA --rulec RULEC --souffle SOUFFLE

The checked GSLT front end supplies the source program. The emitter turns
its typed clauses into premised Transform rules. RuleC compiles the calls
and their returns to native code. The loader supplies one immutable fact
snapshot.

The default match strategy delegates eligible conjunctions to CeTTa.
This uses the native Space objects from a built test-space-path-index
configuration. Each consecutive group of input-only reads runs as one
premise when it contains at least two reads. It takes the bindings available
at that point and returns the new bindings needed by later premises or the
conclusion. A relation with a deriving clause uses the compiled call table,
including when it also accepts input facts.
If no conjunction qualifies, the emitted program uses the bound strategy
throughout.

The match route requests ordinary Space postings over bound columns. The
same postings serve ordinary matches. Projection preserves the order and
multiplicity of matching occurrences. The compiled Datalog consumer collects
a set of projected bindings.

Pass --strategy match --strategy bound to compare the two routes. The bound
strategy uses fields already bound by a head or earlier premise as call
inputs. The scan strategy asks for all answers to each relation. Each strategy
compares the complete output with Soufflé and reports input loading, solving,
whole-process time and attempted work ticks. A pending observation includes
the tick refused at its work limit.

Pass --baseline-include ROOT to compare with a second runtime header and
--strategy scan or --strategy bound to select an individual strategy.
Use --payload OUTPUT/program.metta to reuse an admitted source program.
Use --packet PACKET to recheck a selected result from the exported Datalog
GSLT parser against the source. The direct grammar can be exported from
the MeTTapedia Lean package.

  lake env lean --run ../../metta/gslt/tools/export_datalog_reader.lean --direct GRAMMAR

The generated program and C layout can be reused with a new input.txt
from the same source and strategy. Its companion layout.json decodes the
snapshot's scalar codes. The executable accepts input.txt and an optional
work allowance. The shared scalar matcher charges each candidate scan
step, including failed matches and the end of a scan. Exit status 3 reports
pending and produces no fact set. A native client can retain the match
cursor and its captured Space to continue at that point. The benchmark
executable frees its caller when it exits.

Pass --quantum after input.txt and its optional total work allowance to
exercise the retained caller. For example, candidate input.txt --quantum 1
runs one paid step per slice. The compiled caller keeps its active rule,
the captured reply positions, and the same table across slices. Input
scans also keep their position and provisional replies. A completed
output can share producers with the next output in the same invocation.

The route covers the complete output-set observation of typed, positive,
function-free programs over symbols and signed or unsigned integers.

The mixed-call control checks a recursive relation between two shared joins.
Its source also tests a duplicate input, a repeated variable, a comparison,
and a recursive relation that accepts input facts. It runs the same compiled
query after replacing the live input Space, using the capture made before
the replacement. A second input has many candidates and zero matches. It
checks the work cutoff against that scan and compares the completed answers
with Soufflé. The retained route also replaces the live Space during a
paused input scan.

  python3 benchmarks/datalog/check_mixed_calls.py OUTPUT \
    --cetta CETTA --rulec RULEC --souffle SOUFFLE

An application that already holds an input view can project a conjunction
using the same Space matcher.

  (langdef:input-view-match $view ((Edge $a $b) (Tag $b $c)) ($a $c))

The result is SourceInputMatchesV1 with its tuples in occurrence order,
including duplicates. SourceInputMatchDeclinedV1 lets the reader use the
ordinary captured-occurrence path for an unsupported pattern or store.

Public language execution
=========================

To install a native implementation of a checked source program, pass the
program.wire emitted by emit_datalog_rulec.lean and the ordinary source
compiler to the artifact builder. The builder derives the rules and layout
from that wire in one run:

  python3 tools/rulec/build_datalog_source_execution.py RULEC PROGRAM_WIRE \
    DATALOG_COMPILER DATALOG_IMAGE DATALOG_PACKAGE

The package can be loaded with lang:load and run with lang:run or lang:eval.
Its checked program wire selects the image. LangPendingV1 resumes using
lang:resume and retains the original input Space across slices. Publication
uses the declared set of output facts. Other programs and input realizations
can use the ordinary source compiler and closure.

The image uses the emitter's typed integer and symbol plans and the shared
scalar projection. It borrows the capture while building the term dictionary
and reads facts through the Space matcher. The validation run can be repeated
with benchmarks/datalog/check_public_execution.py.

Resident triangle
=================

The resident probe uses the ordinary CeTTa Space objects from a built
core image, the checked GSLT triangle source, and the same RuleC emitter.

  python3 benchmarks/datalog/run_resident.py OUTPUT --cetta CETTA --rulec RULEC

The probe also accepts a selected source packet for resident_triangle.dl.
It streams from existing resident Space postings, compares with ordinary
matching and the private input provider, then resumes after an insertion
batch. The eligible plan has three distinct binary symbol inputs and
returns the full triangle. The last changed premise owns each new result.
Destructive edits invalidate a captured prefix.

The output includes cold admission, full matching and compiled-call times,
and resume times after the same update. The Lean results live in
Mettapedia/GSLT/Dynamics/ResumedTriangle.lean in the MeTTapedia Lean package.
