Closure and path observations
=============================

The benchmark uses the problem definitions, seeds and answer hashes from
https://github.com/alienlang/alien/tree/5b1269ae06e839da9b4d816f4f29e9a495506fb0/bench/datalog
The generators and reference algorithms here run with the Python standard
library. The CeTTa runs require the extended HE or PeTTa profile.

  make test-closure-benchmarks
  python3 benchmarks/datalog/closure.py --scale published --lang he --cetta ./cetta
  python3 benchmarks/datalog/closure.py --route equations --lang petta --cetta ./cetta
  python3 benchmarks/datalog/closure.py --scale medium --emit FIXTURES
  python3 benchmarks/datalog/edge_delta.py --scan --cetta ./cetta --lang he-dtt

Choose --workload tc, andersen or sg for transitive closure, points-to
analysis or same-generation recursion. Without a filter all three run.
The small and medium fixtures exercise the same generators at reduced
scales. The published scale also checks the SHA-256 digest of every
reference relation collection. Rows sort by predicate and integer fields,
with single spaces between fields and one newline per row.

The default Transform route uses positive set saturation. The equations
route repeats ordinary match and insertion until the set stops growing.
For sg, absence is tested separately after the positive fixed point.
Each route must complete and return every expected row exactly once.
A set can be visited in a different order after a change of join plan.
The optional --souffle and --alien arguments take paths to the respective
Soufflé and datalog_alien executables. The --emit directory receives
the MeTTa source, expected output, .dat file, .dl program and .facts files
for each case. Reported CeTTa time includes loading and printing the rows.

On the published DAG, the withdrawal case removes 115 -> 128. All 125510
reachable pairs remain. A path through the removed edge consists of a
prefix, that edge and a suffix. The edge_delta runner checks every changed
pair against a full recount and times two MeTTa expressions for the total.
One sums products over the join, the other multiplies two sums. Both
receive the same coefficients. Factor construction is timed separately.
This comparison uses explicit expressions. It measures the opportunity
for a compiler that can establish independence and exact arithmetic.

In PeTTa, the runner also imports lib_transform and edits a maintained
view. The slice contains all edges between the selected endpoints in
topological order, so it includes every path between them. The runner
checks reachability, the number of paths and the current support before
withdrawal, after withdrawal and after restoration. Any justified final
witness is accepted.

Use --edge U V to choose another edge. With --scan, a forward sweep and
a backward sweep give the loss for every possible single deletion. The
runner compares each with a separate recomputation and finds the largest
loss among deletions preserving reachability.

The same scan withdraws all 141 individually redundant edges together.
Adding the individual losses would count a path once for every withdrawn
edge it used. Charge each lost path to its first withdrawn edge instead.
At a cut u -> v the allowed prefix into u uses surviving edges only.
Every original suffix out of v is still eligible. Each side includes the
empty path at its endpoint. The product counts exactly the paths charged
to that cut. This is the ordered stream calculation in the Mettapedia
BatchContribution development.

All 125510 reachable pairs survive this batch. Of those, 112082 change
multiplicity. The total path count falls from 94992300700489662990 to
1065830835585598937. The runner verifies replacement paths in the final
graph and recomputes both closures. With --cetta the emitted batch.metta
receives only the two traversal orders and the edit mask. It computes
both sweeps, the total loss and the ordered per-edge charges. The small
graph gate checks all 59049 ways to mark the ten possible forward edges
on five vertices as absent, retained or withdrawn against path enumeration.

RuleC on positive Datalog
=========================

The following comparison is parked while the RuleC emitter lacks the
exported entry points and symbol prefixes required by rulec_compare.py.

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
