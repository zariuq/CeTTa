Inference-cost axes: synthetic rows that separate the principal per-inference costs.

Run commands from the repository root after building CeTTa. A direct invocation
is ./cetta --lang petta benchmarks/inference_cost_axes/A_single_equation.metta.
Each axis isolates a cost rather than representing a complete application.
Use the standing panel below for application-level regression checks and keep
the selected binary, dialect, profile and observation policy with every result.

Query helpers
-------------

  python3 benchmarks/inference_cost_axes/gen_query_helper_family.py helper --visits 257

Compare inline, helper, let, let-star, nested, wrapped, pattern and split
with identical row counts. With eight rows each visit returns 4 through 9.
The split variant uses a field from a literal tuple. The return variant
is specific to HE and HE-DTT. It delivers comparison syntax through an
equation. PeTTa gives that syntax a different reading.

Subtract the cost of a single visit from 257 visits and divide by 256 to
estimate incremental work. In a statistics build compare bindings-version-fork
and open-equation-activation. On HE check he-case-summary-rigid and
he-query-closure-reuse. A shared result shape does not determine the
number of times the guard can succeed.

Use --unused 256 to measure the cost of registering unvisited equations.
Compare the same input with CETTA_EQUATION_PREPARATION_REFERENCE=1 to
prepare all bodies eagerly. Check the ordered results before comparing
petta-equation-template-c0-admission-attempt counts. The first call should
prepare the requested bodies regardless of the number of unused equations.
Separate the cost of parsing and indexing those additional declarations
from the cost of building their executable plans.

Use --edits row, unrelated, wildcard or equation to alternate insertion
and withdrawal between visits. For eight rows, row and wildcard append 12
to the even visits, equation appends -1 and unrelated leaves all visits
unchanged. Check the update results separately from the query answers.

CETTA_HE_LIVE_QUERY_REFERENCE=1 repeats the full HE admission walk. In
a statistics build compare he-live-application-reuse and he-live-head-reuse
against he-live-leg-validated. The application and compiled head have
separate obligations. Inserting a wildcard should increase
he-live-receiver-decline. Changing an equation should increase
he-live-program-stale. A hit always enumerates current occurrences.

Index candidates and fallback
-----------------------------

  python3 benchmarks/inference_cost_axes/check_position_candidates.py ./cetta

Each coordinate of a square grid selects a stripe. The two together
select one cell, stored twice. The open fixtures add two compatible
rows and one whose shared variable would have to take two different
values. The nested form also requires the same value in two subterms.
The default Space is a bag. Check every answer with its multiplicity
in HE, HE-DTT and PeTTa, and count visits with results in a different
order from the declarations. Exercise queue and stack under extended
HE and PeTTa and require the exact oldest-first and newest-first orders
respectively. The reference run sets CETTA_NATIVE_QUERY_REFERENCE=1.
Use --baseline BINARY to require byte-identical output on each route,
including bag enumeration order.

Use --width and --visits to vary the stripe length and the number of
queries independently. With a statistics binary, --stats reports
process totals. Candidate counts include every attempted route. Loop
and cursor reads can therefore include overlapping work. A candidate
list only narrows the search. Even after an index hit the caller still
needs the full unifier, including variable correlations.

Contextual key selection
------------------------

  python3 benchmarks/inference_cost_axes/contextual_keys.py nested --width 256 --visits 48
  python3 benchmarks/inference_cost_axes/contextual_keys.py joined --visits 12 --check ./cetta
  python3 benchmarks/inference_cost_axes/contextual_keys.py compound --visits 5 --edits related --check ./cetta
  python3 benchmarks/inference_cost_axes/contextual_keys.py rigid --edits related --check ./cetta

Without --check the generator writes an ordinary MeTTa program to stdout.
With --check it verifies every answer in HE, HE-DTT and PeTTa, or just
the requested --profile. Add --stats with a statistics build. The JSON
includes the exact input digest. Zero visits measures setup. One visit
includes a cold lookup. Compare larger visit counts with a single visit
to estimate the marginal cost of repeated reads. Use --edits related or
--edits unrelated to alternate insertion and withdrawal between visits.
The generated facts and expected counts are independent of the indexes.

The nested query binds a leading scalar and a field inside another
argument. Excess work on broad reads pays for a second posting. After
that the query can choose the shorter posting, including open rows.
Compare match-nested-lead-build and match-nested-lead-chosen with
match-position-index-build-occurrence and match-position-index-candidate.
The joined query reads a binding from an earlier leg. An open row can
meet every enabled occurrence. The compound query binds a predicate term
and uses it under the opposite polarity. Its partner contains a variable
of its own. The native-open-bound-probe counter records selectors built
from known scalar and closed compound bindings. The original patterns and
their shared frame still determine which rows unify. Effect-producing legs
retain their existing scan order.

The rigid query asks for an exact tree, while many stored trees contain
variables. When open rows dominate, the matcher checks a bounded prefix
of their constructors during the posting merge. An unknown position
cannot exclude a row. A remaining alias check can still reject it.

Set CETTA_NESTED_LEAD_REFERENCE=1, CETTA_OPEN_QUERY_KEYS_REFERENCE=1
or CETTA_RIGID_PATH_REFERENCE=1 to disable each selection independently.
Use CETTA_NATIVE_QUERY_REFERENCE=1 for the ordinary query route.
make test-contextual-keys compares answer multisets across edits and
checks repeated variables in shared subterms. With ENABLE_RUNTIME_STATS=1 it also checks which routes ran.
Eager relation storage can already serve some probes without a path index.

make test-count-preflight checks that a count-only consumer never
licenses execution of the receiver during preparation or erasure of
a pending argument. CETTA_MATCH_COUNT_REFERENCE=1 disables the shortcut
for collapsed matches. An invalid receiver cannot authorize reading the
program Space. Known callable templates can skip a speculative scan.
The corresponding Lean developments in Mettapedia.Machines.Specialization
are ScopedCandidateChoice, ScopedRigidPaths and CountPreflight.

Transform over complementary literals
-------------------------------------

  python3 benchmarks/inference_cost_axes/gen_transform_join_family.py count --pairs 1024 | ./cetta --lang petta /dev/stdin

For N pairs, match and stream emit one resolvent for each i from 0 to N-1.
Its expected value is (new res i j ((pos (q i bi)))) with j = N+i and bi
the symbol formed by appending i to b. The collect mode returns the bag
as a tuple. The count mode returns N. Both dest and wrap add those N rows
to the output space and emit one 1 per firing. The latter calls a helper.

Use zero visits to measure setup, one for a cold call, and four to include
three more calls to the same space. The destination keeps growing across
visits. Measure the index and output space separately.

Given-clause inference and certificate checking
----------------------------------------------

Generate a workload at the repository root and read it on standard input.

  python3 benchmarks/inference_cost_axes/gen_atp_growth.py candidates 32 | ./cetta --lang petta /dev/stdin
  python3 benchmarks/inference_cost_axes/gen_atp_growth.py certificate 8 | ./cetta --lang he /dev/stdin

Measure clauses, candidates and inferences at the same size N. Each loads
the same 2N complementary unit clauses. After import the answers must be
2N, N and N respectively. Each positive unit meets one negative unit and
there is one resolution in that orientation. The certificate workload
instead supplies N resolution steps over N + 1 input clauses directly to
the independent checker. Expect (FOCheck.Verified). Repeat at doubled
sizes and check each answer before comparing work. The measurements include
reading and constructing the input.

Ordinary equation admission
---------------------------

  make test-equation-admission
  python3 benchmarks/inference_cost_axes/check_equation_admission.py BINARY --stats

The last command takes a statistics binary. Each JSON line records the
whole run of a small program under one dialect. An attempted entry is
different from a committed call. The open equation machine, the prepared
call and answer producer, and the single-equation loop can all participate
in one run. A loop-view-eligible count is only a head check. Precheck
counts describe rejected attempts, including attempts on nested calls.
The test compares exact outputs, repeated occurrences and diagnostics
against independent expectations and the ordinary evaluator. Add
--baseline BINARY to require the previous executable to agree as well.
If both executables have runtime statistics, add --baseline-stats to
include their counters side by side. Missing historical counters are
omitted. Arena totals and peaks describe the process, including startup.

To check other deterministic programs, supply --dialect he, he-dtt or
petta and one or more --program FILE arguments. The runner passes the
filename to the evaluator so relative imports work. Each file runs once
on each route, so use repeatable inputs without external side effects.

  python3 benchmarks/inference_cost_axes/check_equation_admission.py BINARY --stats \
    --dialect he --program examples/wmpln/wmpln_opencog_classic_intensional_port.metta


Use --emit DIR --depth 640 --visits 100 to write inputs without running
the comparison. The repeat program sums every answer and must return
64100 at this size. The walk program must return 641.

The named-loop, declared-loop and inline-loop programs count the same tests.
With --emit DIR --visits 2000 each must report 1998. The caller contains
a comparison, two lexical bindings, a branch and a recursive call. In HE
a single prepared entry should cover the caller, including the version
with a helper. The comparison result justifies a branch only in its own
scope. An additional equation can change the number of results. An Empty
producer must never pass its continuation a literal placeholder.

The development laws are in Mettapedia.Languages.MeTTa.HE.StructuralRead
and ScalarCallAdmission in the same namespace, together with
Mettapedia.Machines.Specialization.ComparisonDelivery. They establish
the projection, revision and conditional delivery rules under their stated
premises. The native guard checks use independent executable tests.

The declared loop gives its predicate the type (-> Number Bool).
The HE-DTT entry requires one visible arrow over Number, String or Bool.
Its arguments must already be values. A computed operand, dependent
formal or additional declaration returns control to the ordinary evaluator.
Use CETTA_HE_SCALAR_REFERENCE=1 to disable the new scalar paths. The
he-dtt-scalar-head counter records construction of a typed head, even
in a plan that later declines. he-dtt-scalar-operand-refused counts
call sites needing the written operand check. For a live edit example run

  python3 benchmarks/inference_cost_axes/check_equation_admission.py BINARY --stats \
    --dialect he-dtt --program tests/he/module_import_v1/scalar_client.metta

A generic HE program with a typed operation over a computed operand and
a possible empty result retains ordinary evaluation. Earlier argument
errors must survive that empty result. The compiler can reuse its refusal
for the same result demand and program revision. CETTA_HE_RECHECK_CONFLICTS=1
repeats preparation. The test compares errors and post-edit answers with
and without that reuse.

A missing bit in the per-cache head mask skips the refusal lookup.
A present bit still requires the full key and authority checks. The
mixed test runs 65 distinct helpers of each kind twice, so at least two
heads share a bit. It checks both the answers and whether the compiler
actually used the refusal and execution paths.

HE reads the kind of an operand as written. A variable therefore needs
its activation slot, while the outer kind of an expression can be known
before the call. A tail produced by decons-atom may itself call a function.
The prepared reader checks all possible suffix heads at entry and keeps
a collected tail distinct from a completed value. The live edit controls
give a formerly inactive suffix an equation and then remove it.
CETTA_HE_STRUCTURAL_REFERENCE=1 disables the additional HE structural
admissions. CETTA_PREPARED_PURE_CODE_REFERENCE=1 runs the node interpreter
in place of register code. PeTTa keeps its own operand evaluation policy.

Repeated calls with fresh results
---------------------------------

  ./cetta --lang petta benchmarks/inference_cost_axes/record_cells.metta

Each of 250 iterations creates two records. In each record the last two
columns refer to its own second and first cells. Writes to one record
must leave the other independent. The expected answer is done.

This is a refusal control. A computed operator interrupts recording.
In a statistics build expect one petta-result-observe, one
petta-result-path-decline and no petta-result-reuse. All 500 records
still execute. Compare against CETTA_PETTA_RESULT_TEMPLATE_REFERENCE=1
to disable recording. The positive nested-binder and cache replacement
controls in make test-petta-result-templates exercise fresh instantiation,
including when collection moves the surrounding computation. Build with
ENABLE_RUNTIME_STATS=1 to check the admission counters as well.

  ./cetta --lang he benchmarks/inference_cost_axes/literal_tails.metta

A countdown builds a list of grounded integers. Appending and reversing
it exercise a tuple made by the program, a projected tail and the empty
tuple. The same file runs in PeTTa. The expected lengths are 2002 and 60.
The smaller calls expose the order of the fields and both unit laws.

  ./cetta --lang petta benchmarks/inference_cost_axes/fresh_rows.metta

Four calls decorate the same three colors. Each item has two references
to one fresh cell. The twelve cells in the four rows are distinct.
The two projections in let* are independent. Probing for reuse of the
second projection across alternatives used to interrupt observation of
the entire call, even on a deterministic path. The result-template test
compares the answers and counts actual recursive calls in the evaluator
with result reuse enabled and disabled.

Pinned scan retirement
----------------------

The match regression in make test-petta-match-retirement runs a moving
clock in a Space, reading the current value and replacing it on every
iteration. CETTA_PETTA_MATCH_RETIRE_REFERENCE=1 retains the pinned scan
until backtracking requests another occurrence. With ENABLE_RUNTIME_STATS=1
the test also checks the maximum choice depth. The ordinary machine is
selected for this measurement. Metered readers retain their scheduling
boundaries. The controls include a failed final branch with an older
alternative and an edit during a read with unconsumed occurrences.

Scoped lookup
-------------

  ./cetta --lang petta benchmarks/inference_cost_axes/scoped_lookup.metta

Each round creates a fresh environment with two keys referring to the
same open value. The caller looks up the last key, binds the returned
variable and looks up the earlier alias. The result must be done. Compare
with CETTA_PETTA_ACTIVATION_STRUCTURAL_READER_REFERENCE=1 to measure the
cost of ordinary structural evaluation within the same recursive calls.

Runtime unification-attempt counts admitted matcher invocations, including nested
comparisons of bound values and the linear-plan and encoded-term matchers.
Every counted invocation ends in success, repeated-variable failure,
head-failure with no net binding-row growth, or failure after binding-row growth.
The head-fail name is historical; it does not certify a constructor-only test.
An after-bind failure is not an equation-body failure. Candidate attempts and
queries use the query/selection counters separately. Counts from binaries
which omitted linear or encoded matching are not comparable denominators.

A_single_equation
            one-equation prepared counting loop: arithmetic/control floor
A_head_disjoint
            two equations with distinguishable heads: generic equation selection without a
            retained same-head fallback at every recursive level
A_dispatch  two identical heads, one productive recursive equation, and one guarded-empty
            fallback: equation selection plus a retained doomed alternative per level
B_heads     150k ground calls selecting one of three deep axiom-shaped heads: head
            matching cost on top of the A baseline
C_binding   150k calls of a 7-variable deep extraction: binding creation on top of A
D_choice    2^17 trivial-body answers: choice-point/bag machinery in isolation
E_open_body four simultaneously matchable deep heads with one productive lane and
            three ordinary failing lanes: deterministic body scaffolding separated
            by open relation calls, isolating candidate-local control around an
            authored nondeterministic boundary
F_nonlinear_refutation
            32 repeated-variable heads that survive structural indexing but are all
            rejected by exact matching: isolated pre-verification selectivity
H_scalar_tree_segment
            a candidate-local arithmetic/comparison/Boolean tree between an
            open occurrence and recursive suspension: isolates source-derived
            scalar-segment execution from relation-head and bag-width costs
J1_open_nonlinear_head
            open goal against a non-linear open head: repeated $x bound to
            independently built large spines (ladder 512, 2048, 8192). Isolates
            consistency walking of large subterms.
J2_growing_instantiation
            J1's head, with the goal growing by wrapping across recursive
            calls (ladder 512, 2048, 8192). Isolates instantiation growth.
J3_budget_head_fail
            budget-split inner relation with several open heads; most attempts
            fail at the first constructor (ladder 256, 1024, 4096). Isolates
            head-failure volume.
J4_modus_ponens_letstar
            modus-ponens shape: two recursive calls sharing bindings through
            let*. Isolates the mp/let* binding split.
K0_open_dest_interned_mp
            leftover dest `$p` against interned `(: ax T)` and interned
            `(: (mp $f $x) T)` with no recursion. J1–J4 never bind a leftover
            dest to interned `(mp $f $x)`.
K1_open_mp_letstar
            J4's let* with an *open* proof dest `(: $p T)`. Nested mp of
            size 5 exercises the Loowoz open-destination axis: let* observes
            a dest bound to interned `(mp $f $x)`.
K2_open_colon_formula
            open dest against interned colon-tagged `→` type, then mp.
K3_loowoz_open_mp
            Loowoz s19: open dest, three colon-tagged axioms, interned mp,
            occurs-check. A broken matcher returned only the occurs-check
            flag and lost all three proofs; J1–J4 and K1 do not catch it.
G1..G8_guard_admission
            if-guard empty-branch admission: else-empty hit/miss, then-empty
            hit/miss, neither-empty, second-argument budget, `none` is not
            empty, mp sibling of ax, repeated lhs variable, let-bound
            skeleton.  A false prune drops an authored value.
I1..I5_checkpoint_regions
            five independent matcher-write geometries: wide linear slots,
            nonlinear success/refutation, deep constructors, caller/rule
            aliases, and cycle rejection with rollback.  Together they test
            whether observer-delimited checkpoint coalescing transfers beyond
            any one application or head shape while preserving exact fallback.
gen_scalar_tree_family.sh MODE ITERATIONS [LAYERS]
            emits five independently scalable scalar-segment families:
            arithmetic, conjunction, mixed numeric, structural equality, and
            disjunction/numeric equality.  Each keeps the same open-occurrence
            boundary and recursive continuation while changing the local
            operator algebra, so transfer is measured without changing the
            runtime implementation or privileging a benchmark relation name.
            LAYERS grows the local expression past small backend capacities
            while leaving those semantic boundaries unchanged.
gen_support_reachability.sh WIDTH ITERATIONS [ROUNDS]
            generates a two-candidate recursive relation whose open structured
            patterns have exactly WIDTH support variables.  Sweep WIDTH to measure
            direct finite-support cycle admission and its fail-closed wide-source
            boundary independently of any application relation.  ROUNDS repeats a
            bounded-depth query to increase timing resolution without changing its
            maximum live recursive depth.
gen_match_region_hole_family.sh MODE ITERATIONS
            emits five source-independent scalar families with four simultaneously
            matchable occurrences.  It isolates composition of one exact match,
            one deterministic Region, and one preserved open Hole.  The ordinary
            and force-off routes must both emit done followed by three never rows.
gen_binding_region_hole_family.sh MODE ITERATIONS
            emits six source-independent binding-sequence families: linear,
            nested structural, dependent, repeated-variable, anonymous, and wide.
            Every recursive step alternates one or more open producer Holes with
            deterministic binding Regions before the final body Region.  The
            compiled-card and dynamic-validation routes must both emit done.
gen_rule_slot_view_family.sh MODE ITERATIONS
            emits six nonlinear pattern families with different repeated-variable
            geometries, including a high-fanout adversary.  The authoritative
            binding store receives every write; the optimized route may reuse only
            positive occurrence-local slot projections.  Default and force-off
            routes must preserve exact order, multiplicity, and the done/never
            result bag.
gen_source_write_buffer_family.sh MODE ITERATIONS
            emits seven unrelated transaction geometries for one generic
            observer-free source-write realization: shallow/deep/wide/long
            rigid failure, a repeated-variable observer flush, successful
            publication, and a pre-bound negative control.  No mode changes
            runtime admission.  Default and reference routes must both emit
            done; instrumented runs additionally require exact write-buffer
            accounting and a non-vacuous counters-alive sentinel.
bench_match_decision_prefix_observation.c [DEPTH] [ITERATIONS] [MODE] [GEOMETRY] [WIDTH]
            standalone selector adversary: 64 ordered patterns expose 16 independently
            discriminating leaves beneath a configurable shared expression prefix.
            MODE is conjunctive (default) or deep. Conjunctive selection returns
            two distinct occurrences of the same pattern; deep selection returns
            a conservative 32-occurrence superset. Each run checks every source
            reference, including duplicate provenance. This isolates query-
            prefix observation from matching, body, bag, and evaluator-transition
            costs when comparing proposed selector realizations. GEOMETRY is all
            (default), closed, shallow-open, middle-open, deep-open, unready,
            absent, or parts. WIDTH ranges from 6 to 256 (default 16). Measure
            geometries separately: combined timing can conceal an adverse case.
            These wildcard-free patterns also expose the overhead of an
            observation-skipping check when its lower bound cannot skip anything.
Run each on cetta --lang petta and SWI-PeTTa; report wall, RSS, per-iteration cost.
Optimizations are steered here and validated on the OBC/set.mm rows.

Standing binding panel
----------------------
make test-binding-standing-panel runs the PeTTa examples, G/J/K axes, Loowoz s19
twice, translated HE Loowoz s15, HE guard contracts, and nested space mutation.
standing_panel.json retains the output pins and historical performance references.
The runner records the exact binary hash, per-process wall time, and peak RSS.
Pass --check-reference to scripts/check_binding_panel.py at performance close to
enforce the recorded wall/RSS references; instruction counts are measured separately.
PeTTa examples default to the sibling PeTTa checkout; --petta-examples can override it.
