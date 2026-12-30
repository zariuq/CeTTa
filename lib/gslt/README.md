# From a GSLT to a running Transform program

Start with [TwoVisits.module](../../examples/TwoVisits.module). The question
is whether *both* occurrences of a request can finish under two binders
and whether a ground instance satisfies the judgment `finish`. Run the
following commands at the root of CeTTa.

```sh
./cetta --lang petta examples/tcalc_family.metta examples/TwoVisits.module Visits before 0 0 150000
./cetta --lang petta examples/tcalc_family.metta examples/TwoVisits.module Visits after 0 0 150000
./cetta --lang petta examples/tcalc_family.metta examples/TwoVisits.module Visits reindexed 0 0 150000
```

The first query searches A alone. A finite `not-yet` leaves the question open.
The second searches the square below. The third starts with the original
index and supplies its leg into the square. Both later questions have a joint
answer at D.

```
                         Call maps to Admit then Release
                 +------------------------------------------+
                 |                                          v
  A -----------> B                                          C -------> D
    add Wake     |                                          ^   Other maps
    and Open     +------------------------------------------+   to Spare
                         same path, Other maps to Spare
```

In B the path for one request is `Request = Job → Done`. In C it is
`Request = Job → Waiting → Done`. The two parallel arrows agree on that
path. They differ elsewhere, so C alone cannot serve as the tip of
this cone. The final arrow makes the two interpretations agree.

## Starting from MeTTa

Import one of the files below, relative to the calling program. Each public
file loads its prerequisites and the clauses it contributes. Files inside
`gslt/` implement those interfaces. Several files may contribute distinct
patterns to one operation. For example, the modal and family entry points
load a common set of equations because transporting a modal question can
itself require interpreting a family. A repeated variable in a MeTTa
pattern expresses equality. Use different names for ignored fields, since
HE treats two occurrences of `$_` as one variable. The last branch of a
nested `case` needs a new name as well. A variable that already has a value
compares, and every other answer is lost.

| Public file in `lib/` | First call | Result |
| --- | --- | --- |
| [tcalc_gslt_read.metta](../tcalc_gslt_read.metta) | `(gslt:read-module PATH)` | Entry theory with declaration origins, or a diagnostic for malformed input |
| [tcalc_gslt_transform.metta](../tcalc_gslt_transform.metta) | `(gslt:compile-transform PATH THEORY LIBRARY)` | Space transforms for goals, higher-order contexts and reactions |
| [tcalc_gslt_transform.metta](../tcalc_gslt_transform.metta) | `(gslt:compile-inferences PATH THEORY LIBRARY)` | Declarations for `query`, `derive`, `prove` and replay by declaration position |
| [tcalc_gslt.metta](../tcalc_gslt.metta) | `(tcalc:gslt-clauses PATH THEORY SUPPLY)` | Clauses for demand-driven evaluation |
| [tcalc_gslt_family.metta](../tcalc_gslt_family.metta) | `(gslt:run-family PATH FAMILY QUERY LIBRARY (rounds FIRST LAST WORK))` | Search across the listed stages |
| [tcalc_gslt_proofs.metta](../tcalc_gslt_proofs.metta) | `(gslt:compile-with-proofs PATH THEORY LIBRARY)` | Program that checks proofs of the page's judgments |
| [tcalc_gslt_computed.metta](../tcalc_gslt_computed.metta) | `(gslt:compile-computing PATH THEORY LIBRARY STRATEGY)` | Program that decides what the page's inferences conclude, with a second page computing their premises |
| [tcalc_gslt_texts.metta](../tcalc_gslt_texts.metta) | `(gslt:compile-texts SYNTAX)` | Program that derives the trees of a page's texts from their characters |

Use `""` for the default theory and `LNil` for an empty library or supply.
The [module compiler](compilation/steps.metta) produces a program of
`transform` declarations. A caller supplies `goal` or `focus` atoms
with continuations, or the initial rows of a reaction space. See
[compiling a module](../../docs/tcalc.md#11-compiling-a-gslt-module-to-space-transforms)
for the command-line example.

For a proof that cites numbered inferences, use the declaration view of
the same checked theory. This example asks which kind the rules assign
to a name that the table does not list.

```sh
mkdir -p runtime
./cetta --no-results --lang petta tools/compile_module.metta \
  runtime/names.tcalc tests/tcalc/absent_judgments.module Table --inferences
printf '\n(query kindOf ("C"))\n' >> runtime/names.tcalc
./cetta --lang tcalc runtime/names.tcalc
```

The answer includes `("Other")`. When transporting such a receipt, use
`gslt:compile-inference-route` for a theory extension or
`gslt:check-inference-map` for an interpretation. Each end rechecks
the receipt against its own declarations. A successful test on a fresh
name alone cannot justify applying a rule to every name.

For claims written in the source language, `gslt:compile-claims` builds
Transform requests and `gslt:compile-inference-claims` builds declaration
queries. Both take the file, theory, library and claims in that order.
They infer the same sorts and keep the possible readings of each claim
together. An open group may gain more readings when a sort is added.

For a diagram, `gslt:derive-transform-image` records a proof tree.
`gslt:derive-inference-image` returns the numbered premises of the
same judgment. Both can be sent with `gslt:transport-transform-image`.
The receiver checks the claim at its own stage and validates the whole
provider table, including columns the interpretation drops.

## Checking a file

`make proof-checkers` builds two interfaces for the computed judgments
of Lean, Dedukti and Megalodon. The files are in `runtime/checkers`.

| Program | What runs |
| --- | --- |
| `NAME.tcalc` with `NAME.tcalc.signature` | Higher-order Transform clauses handle the request and its continuation. The table describes term constructors and judgment ports. |
| `NAME.inferences.tcalc` | The judgment service searches the declarations and can use arithmetic operations specified in the theory's strategy. |

For example, to check a Dedukti file and then exercise the typed images
and their session controls, run

```sh
./cetta --no-results --lang petta tools/check_dedukti.metta \
  runtime/checkers/dedukti.inferences.tcalc tests/dedukti/computed_kernel/first.dk
make test-proof-checkers
```

The file name selects the interface. A missing signature is an error.
`--reader transform` selects the grammar used to read the input text.
It leaves the choice of proof program unchanged.

With `--inferences STRATEGY` the compiler emits `(first supplied)` for a
first-answer query. Its first pass uses inputs already available from
the question and earlier premises. If a branch needs an unknown input,
it remains open. A retry with `(budget N (again M))` can search for
the missing values within the remaining budget. An unfinished branch
cannot justify a proof of absence. Plain `(first)` keeps its usual order.

### What the Lean checks cover

The [computed kernel tests](../../tests/lean/computed_kernel/lean_computed_kernel.metta)
check accepted declarations, changes to their inputs and the point at
which a declaration becomes available. The [source comparison](../../tests/tcalc/check_lean_gslt.py)
also takes declarations from Lean and replays proofs with altered types.

These are finite checks. In particular, they do not prove that the
arithmetic bounds in [LeanComputation](../../langdef/lean/LeanComputation.module)
or the call, field and equality rules in [LeanReduction](../../langdef/lean/LeanReduction.module)
preserve Lean typing for all inputs. A proof about these rules in
isolation would still need a separate argument connecting the compiler
and execution to their semantics.

## Reading the result

An unrecognized request remains unevaluated. A malformed declaration
can return `(gslt:invalid REASON DETAIL)`. A bounded search can run out
of work before reaching an answer. Keep these cases separate when
checking coverage. Only count an executable program after checking
its forms and loading it. Check the answers independently. A page
that only declares syntax can legitimately have no rules.

A page can use the main module grammar or the finite declaration
[builder grammar](../../langdef/parsers/module_core_v1.cf). If the main
grammar cannot parse the source, the [builder reader](presentation/builders.metta)
uses the module assembler with the supplied catalog. An invalid judgment
in a parsed page keeps its own diagnostic. A caller can use the same
theory selectors with both grammars, including nested applications.

For example, the following request applies a builder to its declared
argument. The zero rule of addition and its successor rule are executable
in the resulting program.

```metta
!(import! &self "lib/tcalc_gslt_transform.metta")
!(gslt:compile-transform "tests/module_values/RewriteBundles.module"
   ("Arithmetic" "Naturals") LNil)
```

The [portable reader](presentation/portable.metta) also accepts checked
declarations. In a rule binding specification each premise reference
identifies a written premise, a depth of member quantifiers, an operand
and a path. Call scheduling translates that address before matching the
metavariable against the specified binder arguments. Computed displays
belong to the presentation and do not supply executable steps.

The proof compiler derives the producer and the checker from the same
page. Use `gslt:compile-recording` to produce a judgment proof and
`gslt:compile-with-proofs` at the receiver. The ordinary compiler
keeps no proof log. For a stage path, `record=steps` saves the selected
firings. The receiver replays them at the requested endpoints, using
its own language and relation providers. With a selection such as
`first=answer`, append a prefix `(steps ...)` and use `extend=steps`
to inspect one more step. Each extension gives a successor number, a
rule name and a member number. Equal successors can have distinct
members. Only a finished enumeration establishes that no further
member is available.
HE and PeTTa share the compiler. Use `tcalc_gslt_cases` for structural
pattern matching in either dialect. The CEK machine and local strategies
use that same library. Publishing to live spaces through
`tcalc_gslt_dispatch`, `_dispatch_world`, `_logic`, `_profile` or `_resolve`
also needs PeTTa's transactional `lib_tcalc_control`. The
[Transform manual](../../docs/tcalc.md) describes the program formats and
execution options.

The direct and demand compilers share [one Transform import](execution/transform.metta).
This matters when reading `Visits`. Admitting the `mark` provider requires
one rule-class table. Registering the operation twice in HE produces two
tables. Load the common import through the compiler entry points so that
the provider sees one result even if the program uses both compilers.

## The layers

A file uses its own layer and the ones below it. `make test-tcalc-compiler-layers`
checks this, that every operation the compiler uses is defined, that no call
stands where HE would keep it as data, that the last branch of a `case` catches
every other answer, and that both dialects write the same program.

| Layer | Components | Holds |
| --- | --- | --- |
| 6 | `families`, `observations` | Stages, cones and searches across them. Modal, behavioral and event questions |
| 5 | `interpretation` | Images of operators, rules, equations, providers and scheduled firings. Proof transport |
| 4 | `execution` | Strategies, CEK machines, dispatch, and observations of one run |
| 3 | `compilation` | Scoped rules, demand clauses, judgment proofs, binding specifications and text readers |
| 2 | `binding`, `presentation`, `formation` | Scopes, module trees, notation, signatures and sorts |
| 1 | `syntax` | Grammar, identifiers and sequences |

Reading a module interleaves the second layer. Notation expands by substitution,
and an implicit sort argument needs the signatures declared so far. The top layer
is shared because a question about a family can itself be an observation.

## Following one request

1. **Syntax and binding.** [The grammar reader](syntax/grammar.metta)
   and [notation](presentation/notation.metta) read `Under(^x.Under(^y.…))`.
   [Scoped editing](binding/substitution.metta) keeps the occurrence of
   `x` one slot farther away than `y`. A lambda extends the body, a telescope
   extends by its arity, a dependent product extends its result, and a
   substitution extends its body only. [Pattern queries](binding/patterns.metta)
   use `lib_ast`. The compiler retains named collection tails, including
   repeated tails, and knows about instantiated heads and indexed sorts.
2. **Presentation and formation.** [Applications](presentation/applications.metta)
   instantiate `Enabled(A())`. [The reader](presentation/reader.metta) preserves
   the origins of inherited declarations. [Signatures](formation/signatures.metta)
   and [term formation](formation/terms.metta) determine that the result of
   `mark(Zero(), t)` has type `Ticket Zero()`. The stage supplies `mark`
   by a step from `Nat` to that particular fiber.
3. **Operational semantics and compilation.** At A, `Closed` supplies red.
   B adds `Open` for green and `Wake` for the equation between `Request` and
   `Job`. Now `Call` can fire. [Direct lowering](compilation/scoped_rules.metta)
   uses `Inside`, `First` and `Second` to specify which position may change.
   The two equal requests occupy different positions. Changing one leaves
   the other in place. [The demand compiler](compilation/demand_rules.metta)
   separately generates requests and answers for relation calls. Its run
   policy consumes a current state and publishes a successor. These are
   different execution strategies with different interfaces.
4. **Execution and observations.** [Strategies](execution/strategy.metta)
   guide the search. [Live control](execution/control.metta) handles resource
   operations. [Modal](observations/modal.metta) and
   [behavioral](observations/behavior.metta) questions inspect the transition
   relation. `finish` asks for a path. Asking for an immediate successor
   would distinguish a single `Call` from two actions through `Waiting`.
5. **Interpretation and families.** [Rule images](interpretation/rewrite_images.metta)
   give `Call` the path `Admit` followed by `Release`, using the premise on
   the first step. [Family declarations](families/declarations.metta)
   specify two maps B → C. Only one sends `Other` to `Spare`. Although the
   query mentions neither operator, the [diagram](families/diagrams.metta)
   needs agreement on both. C → D sends `Other` to `Spare` and the composites
   agree. The cone brings both questions to the same receiver. For an
   indexed supply, [stage search](families/stage_search.metta) and
   [diagonal enumeration](families/diagonal.metta) also consider later choices.
   [Equal routes](families/equal_routes.metta) checks when equations
   suffice for a path or step. A batch that includes `finish` still
   requires both routes to agree on the judgment.

## Where to add a binding operation

[The AST library](../lib_ast.metta) owns the traversal. `ast:fold-scoped`
combines child results in the current scope. `ast:fold-extended` lets the
compiler handle additional nodes, including logic variables and dependent
products. `ast:fold-addressed` also supplies an operand or member position.
All three use the same recursion. `ast:cata` ignores scope. Use the
accumulator interface when visiting a field changes the state needed for
its next sibling.

[The scoped editor](binding/substitution.metta) applies a transformation
to one node at a time. It enters a dependent product only on the result
side. Opening a substitution can insert a term with free indices. Raising
those indices by the current depth prevents capture. A negative shift
that would cross the cutoff fails.

[Occurrence analysis](binding/sites.metta) uses the field positions to
tell the two requests of `TwoVisits` apart. The name view records the
surrounding telescope and the depth view counts slots. A collection tail
occupies the next position after the last member. An explicitly applied
head supplies its own arguments. Its operands can still require ordinary
implicit arguments. The same file finds all places of a name in a rule,
also those in the answers of its premises, and the binders that a
freshness test takes away. The binder of a written substitution has a name
only while the rule is loaded, so its variables get their arguments there.

Some recursions carry other information. For example, formation uses the
expected sort to select a collection carrier before reading its members.
Unification must thread new assignments and eigenvariable levels from one
field to the next. The declaration reader, the scope algebra and the
serializer consequently have different jobs.

The `ast:oracle-*` operations run the reference equations from
[AstOperationsV1](../../langdef/ast/ast_operations_v1.metta). Explicit
admission uses [AstCoreV1](../../langdef/ast/ast_core_v1.metta).
The compiler calls the ordinary structural operations directly.

## Representation boundaries

* The grammar produces `LCons` and `LNil`. [Sequence adapters](syntax/sequences.metta)
  preserve the caller's equality and convert to host tuples at library boundaries.
  [Field constructors](syntax/fields.metta) build a tagged expression from
  its ordered fields. For example, both dialects must pass the actual
  `finish` arguments to Transform. HE takes the operands of `cons-atom`,
  `format-args`, `repr`, `unique-atom` and the other tuple operations as
  data, so a call written there stays in the result. Use `gslt:tagged` for a
  structural list, `gslt:prepend-field` for a computed tuple,
  `gslt:formatted` and `gslt:written` for text, `gslt:distinct` for the
  distinct fields and `gslt:rebind` when rebuilding a named binder.
  Read syntax with `(case (gslt:as-data X) ...)`, since HE's `case` sees the
  `quote` that PeTTa drops. Compare guest terms with `gslt:same`. HE types
  both sides of `==` and rejects two terms of different shapes, and two symbols
  with different declared types. An `Error` in an answer ends the HE call that
  holds it, so declare an operand that can hold one as `Atom`. Read the rest of
  a tuple with `ast:tuple->list`, since it can start with the name of an operation.
  [The immutable multimap](presentation/multimap.metta) retains source order
  and duplicate values for each string key. [The term index](presentation/term_index.metta)
  handles instantiated heads as well. A search branch can share an immutable
  index without communicating writes to another branch.
* A record that comes from outside can hold a call. HE evaluates arguments, so
  that call would run and could add equations to the space of the checker. The
  checkers therefore take a receipt, a formula or a proof unevaluated and
  check that it contains only data (`gslt:given-data`). A map, a listing, a point or a
  question may be the value of a function, and HE evaluates it before the checker
  starts. If it comes from outside, ask `gslt:closed-data` first:

      (let $map (parse $text)
        (if (gslt:closed-data $map)
            (gslt:check-transform-map $from $to LNil $map $profile)
            (gslt:invalid "expected a closed map" $text)))

  A formula can hold `and`, `or` and `not`, which are operations of HE; ask
  `modal:closed-formula` about it.
* HE also applies equations of the program to data of the library when both are
  in one space, for example when the program defines a function `claim`. Put the
  library, and the functions that it calls by name, into a file of their own,
  import that file into a space, `(import! &gslt FILE)`, and ask there:
  `(metta QUESTION %Undefined% &gslt)`.
* [Scoped syntax](compilation/syntax.metta) builds trees of tokens and forms.
  Type interpretation consumes the tree directly. [Demand rendering](compilation/render.metta)
  uses the AST library's rule forms, keeping repeated variables shared.
  [Direct output](compilation/direct_output.metta) renders a declaration
  when it enters the output stream. Interpretation and scheduling both
  inspect the same `ContextPort` data to decide where a step is permitted.
  The native forms interface
  also serializes internally.
* The matching Lean development starts at
  `Mettapedia.GSLT.LanguageDef.ModuleSource` and
  `Mettapedia.GSLT.Compilation.Correctness`. Its family theorems require
  rule images, preservation of equations and coherence of the diagram.
  A path image alone gives no authority for a one-step or universal observation.


## Checking the interfaces

`make test-tcalc-compiler-layers` checks the generated PeTTa spelling,
the AST library and the public import boundaries. Each import runs in
a fresh evaluator. The compiler tests include the entire program for
`GuardedPermutingRule.module`, where the two binders exchange positions
and a free parameter must still reach a premise. The native corpus tests
exercise the family behavior of `TwoVisits.module` separately.

The [selection inventory](../../tests/tcalc/check_compiler_coverage.py)
checks each emitted program with the standalone loader. Keep headers,
missing selections, declarations that fail formation and bounded runs in
their own columns. The [builder](../../tests/tcalc/check_builder_readings.py)
and [portable scope](../../tests/tcalc/check_portable_bindings.py) probes
also execute the programs. They check whether changing the binder order
changes exactly the intended answers.

### Absence in a bag reaction

`examples/IterPoll.module` describes a polling step. Given the poll,
freshness and phase rows, a task in the room enables the human request
and blocks each of the three fallback reactions. With no task, a notice
allows the matching fallback and stays in the room.

The compiler emits source constructor names as strings when their
spelling could be read as Transform syntax or a generated binder.
For example, the ordinary source constructors in `"@"("*"("B"))`
produce `("@" ("*" (B)))`. The two heads remain data.

The space compiler recognizes a negative membership question from its
declaration and its single unconditional membership clause. The question
must mention the whole input, including the rows being consumed, their
multiplicities and the same remaining bag. A question about the remaining
bag alone would miss a blocker selected by the reaction itself.

The direct reaction optimization uses a distinct flat bag sort whose
members cannot contain a room. It opens the input before matching.
When the framing conditions fail, the ordinary compiler uses the
scoped presentation with a focus on the whole subject. Renaming a
binder preserves the test. Swapping which binder a body refers to can
change it.

An absence test must also agree on equivalent members. For example, an
equation identifying `Q(D(n))` with `n` lets the same blocker be written
as `D(Q(D(n)))` or `D(n)`. Syntactic membership alone can distinguish
those spellings. An equation that can affect a test prevents that
optimization. The ordinary compiler retains the equation and the
premise. An unrelated constant can still use the direct test.
