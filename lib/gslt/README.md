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
| [gslt_petta.metta](../gslt_petta.metta) | `(gslt:to-metta PATH THEORY LIBRARY)` | Equations in PeTTa or HE that run the judgments and rewrites, one for each inference |
| [gslt_petta.metta](../gslt_petta.metta) | `(gslt:checker-in-metta PATH THEORY LIBRARY)` | Equations that check proofs of the page's judgments |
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

## A definition as equations

An inference becomes one equation. The inputs of its judgment stand on the
left, its premises follow one after the other, and its outputs are the value.

```
IfThen . | value(c, (True)), value(a, v) |- value((If c a b), v);
IfElse . | value(c, u), [Term] u /= (True), value(b, v) |- value((If c a b), v);
```

```metta
(= (Small:value ("If" $c $a $b))
   (case (Small:value $c) ((("True") (Small:value $a)) ($u (Small:value $b)))))
```

Inferences that ask the same question first share its answer. A rewrite is an
inference of the judgment `step`. A premise `[S] a ~> b` asks for a step, one with
`~>*` for any number of them, and the condition of a rewrite can ask a judgment.
A judgment without inferences has no answers until the program that uses the
definition adds an equation for it, so that is the place for what comes from
outside, as a file or a clock. A bound variable has no name in a value, so
two terms that differ only in such names are equal; see
[binding.metta](../binding.metta). In a checker the proof is the only input.
It has to be a term of the sort of proofs, which one more judgment decides.

`not J`, `once J` and `collect(xs, x, J)` read the answers of one question. In
PeTTa `once` stops at its answer. HE works out all of them first, so there a
search that never ends keeps `once` from answering.

As transforms the three watch the search of that question. `once` goes on with
the first answer that fits and forgets the rest, `collect` puts an answer into
its bag and lets the search go on, and `not` fails with the first answer. The
question waits until its inputs are known. The order in which `once` meets the
answers is left open, so a program and its transforms may take different ones.

Such a search has to see every way in which a clause fits, and a transform takes one.
A clause that matches a member of a bag or a set, as `{p, ...r}` with an unknown `p`,
fits in as many ways as there are members, and one that asks a relation of the host for a
value fits once for every row. The compiler refuses transforms for a search that reaches
such a clause, also through a rewrite or an equation inside a collection, and names the
search, the clause and the pattern. The program of the definition sees all ways.

A constructor with laws is built in its normal form by a function of its own:
one over a bag, which may join and have a unit, an equation whose right side
is a variable of its left side, and a definition that does not lead back to
itself. So terms that the laws make equal are the same expression, see
[collection.metta](../collection.metta).

What has no faithful equations is refused, with the reason, the inference and
the name: a judgment that asks with a value nothing has determined, laws that
contradict or need each other, a pattern that a law takes apart, a variable
for a member of a bag that joins, sides with sorts that do not fit, other
equations between terms, sets and lists, and fields that bind several
variables at once. In a checker, fields that are bags are refused too.
[The tests](../../tests/gslt/petta/) show each kind, `make test-gslt-petta`
runs them in both dialects.

Relay is a third dialect: `(gslt:to-metta "small" relay PATH THEORY LIBRARY)` gives a
whole program for it, with what it needs of the libraries, and a question asks for all
answers with `(definition:all (work:live (small:value T)))`. What is written in another
way there says [relay_definitions.metta](petta/relay_definitions.metta).
[check_definitions.py](../../tests/gslt/petta/check_definitions.py) asks the same
questions in PeTTa and in Relay, also under binders.

Reading a definition takes seconds. What comes out is kept in the cache folder of
the user until one of the texts changes that it was made from, see
[prepared.metta](petta/prepared.metta).

A program reaches this through [lang.metta](../lang.metta). It gives a
definition a name, and then has its texts and its judgments under that name:

```metta
!(import! &self (library lang))
!(lang:use small "SmallPeTTa.module" "Small")
!(lang:define &self (lang:program small))
!(small:value small#"if true then red else blue"#)
```

## A program and its definition as one program

Equations of a definition are an interpreter for programs of its language. The
unfolding takes it away. A question about a term of which enough is known is
replaced by what the equations say, and what is left needs a value of the run.

```metta
!(lang:use small "Programs.module" "Small")
!(lang:define &self (lang:compile small "(= (fib $n) (if (< $n 2) $n (+ (fib (- $n 1)) (fib (- $n 2)))))"))
!(fib 20)
```

With the definition of PeTTa from [the modules](../../langdef/basis/) the program
comes out as it went in: `if`, `let`, `case` with patterns, `superpose`,
`collapse`, `once`, `progn` and the call of a function are what their equations
unfold to. With another definition it changes. If the branches of `if` are
exchanged there, `lang:compile` gives

```metta
(= (fib $n) (if (< $n 2) (+ (fib (- $n 1)) (fib (- $n 2))) $n))
```

[HE.module](../../langdef/basis/HE.module) defines HE. `HE()` there says what the value
of an atom is where a type is asked for, see
[HEValues.module](../../langdef/basis/HEValues.module). `HEWithoutQuote()` is HE for a
program that is to become a PeTTa program: PeTTa's own terms with one exchange,
[Keeping.module](../../langdef/basis/Keeping.module), so what has no meaning stays as it
is. It is for programs without declared types that take nothing out from under a
`quote`. From
`(= (append Nil $y) $y)` and `(= (append (Cons $h $t) $y) (Cons $h (append $t $y)))`
comes a third equation, for `(append x y)`:

```metta
(= (own:append $a $b) (case $a ((Nil (empty)) ((Cons $h $t) (empty)) ($_ (quote (append $a $b))))))
```

A function with the name of one of PeTTa's gets a name of its own, `own:append`. A
call of a value that only a run knows is refused there, because PeTTa applies in
another way.

| File | Holds |
| --- | --- |
| [code.metta](petta/code.metta) | Equations as trees |
| [unfolding.metta](petta/unfolding.metta) | A question replaced by the equations that answer it |
| [matching.metta](petta/matching.metta) | Matches of parts put together to one pattern |
| [variables.metta](petta/variables.metta) | Which places of a name are one variable |
| [files.metta](petta/files.metta) | A whole file, and what a program does with its own equations |
| [asked.metta](petta/asked.metta) | A question that stays, as a function of the program |
| [relay.metta](petta/relay.metta) | A program for Relay |
| [relay_definitions.metta](petta/relay_definitions.metta) | A definition as a program of Relay |
| [live.metta](petta/live.metta) | A space as a module, and a module as a space, see [gslt_live.metta](../gslt_live.metta) |
| [programs.metta](petta/programs.metta) | A PeTTa program as further inferences of the language |
| [host.metta](petta/host.metta) | Values and nesting as PeTTa has them |

The definition of PeTTa itself is [PeTTa.module](../../langdef/basis/PeTTa.module).
[Host.module](../../langdef/basis/Host.module) says what CeTTa does itself: the
functions on numbers and lists, the call of a function that only a run knows, the
members of a value, what a space holds, which closure a lambda makes, and where a
wrong call stops. A
language uses each of them if its own inferences for it are the same, and its own
equations otherwise. A function comes with its notation, so a module with
`Plus . |- "+" : Val` brings the word `+`. Which calls are wrong is in
[Wrong.module](../../langdef/basis/Wrong.module). PeTTa stops there with an error,
and `catch` has it for an answer. If what is caught has several answers, the order
of the run decides which of them come before the error. A call through a variable
keeps its errors to itself in PeTTa: it has no answer then.

A declaration `(: f (-> Atom Number Bool))` belongs to the program. A call by the
name `f` hands on the first operand as it is written, the second by its value, and
has no answer if a type does not fit, see
[Types.module](../../langdef/basis/Types.module).

`catch`, `forall`, `foldall`, `hyperpose` and `with_mutex` stay words of CeTTa in the same
way, with an unfolded program for each operand. `eval` runs what only a run knows,
so it needs a language that is all of PeTTa. `foldall` has the values of the operands
of a call before it folds, so `(foldall + (g X) 0)` is
`(let $given X (foldall + (g $given) 0))`, and a `let` or a `match` there is inside.

A name is one variable of its whole equation. `(+ (let $x 1 $x) (let $x $b $x))`
compares `$b` with 1, and two matches that share a name are a join. What a
`collapse` finds does not go out, nor what `foldall` and `forall` go through, and
the branches of `if`, the arms of `case` and the members of `superpose` never
meet.

A variable without a value is an unknown, `Some ^z.t` in
[Unknowns.module](../../langdef/basis/Unknowns.module): any value that makes the
rest true. PeTTa finds it by matching, so `(let $l (append $a $b) ...)` takes `$l`
apart. An answer with a variable stands for all its instances. The answers are
those of the definition if no `case`, `if`, `==` and no call of the unknown itself
looks at it before something has determined it. Within one equation the unfolding
refuses that. A function can still be called with an unknown and look at it, also
by collecting it.

A program is a whole file: equations, types, other atoms, and questions `!(...)`. A
question is unfolded like the body of an equation, and in the text that comes out
everything has its place.

In PeTTa a word is data as long as the space has no function of that name. So
`lang:define` refuses a program if the space already has a function where the
program has data, or hands on a word that something may apply. For a program that
imports others, `(gslt:unfolded-in SPACE DEFINITION TEXT)` takes the functions of the
space with their types and asks the space for each call of one.

A program is also a space of equations, and it can read and change them while it
runs. If the language is all of PeTTa, an equation that is read or changed stays as it
is written. A word whose equations change is asked of the space, with the equations
it has at that moment. In another language such a program is refused.

An equation or a question may have a word that the definition does not know, or ask
something that only a run can tell. Calls in the patterns of `case` are not covered
yet. If the language is all of PeTTa, such an equation stays as it is written, and the
rest is unfolded. In another language a question that stays becomes a function, see
below, and what the definition does not know is refused, as is any program if the terms
of its language have laws. The result is for PeTTa,
`(PeTTa COUNT TEXTS DATA STAY)`, and STAY says what stays and why.

PeTTa does not evaluate a value if it sees before that the pattern of a `let` cannot
meet it, and it checks an operand that is a constant before it evaluates the others.
The definition evaluates first. The answers are the same, but not what such a value
does beside, or whether it ends.

### Words that the host lacks

Where only a run can tell which inferences answer a question, the question becomes
the call of a function, and the inferences are its equations. So a host needs no
`append`, `is-member` or `reverse` of its own, and neither does a language whose
`append` differs from the one of the host:

```metta
(= (append $arg1 $arg2) (listAppend $arg1 $arg2))
(= (listAppend () $arg2) $arg2)
(= (listAppend (cons $x $xs) $arg2) (cons $x (listAppend $xs $arg2)))
```

What the host can hold as a value is an operand of the function. The rest of the
question belongs to its name, and there is one function for each such rest. A
question that contains one of those that led to it is refused, so the translation
ends (`BottomUp.Discovery.Paths.terminates` and `BottomUp.Variadic.questions` in the
Lean project). A judgment without inferences needs an answer from the host. If the
host runs the whole language, nothing of this happens: a form that is not covered
stays as it is written.

A judgment answers `True` or has no answer, so a decision by one is a `case` with an arm
for no answer, not an `if`. A part of an inference that waits for an answer which no
inference can give is left out: `metaType` never answers `Number`.

### Relay as the host

`(gslt:definition-for relay PATH THEORY LIBRARY)` prepares a language for programs that
run in Relay, and `(gslt:unfolded-program DEFINITION TEXT)` writes them.
`(gslt:unfolded-file DEFINITION PATH FOLDERS)` does so for a file with the MeTTa files
that it imports, each once and with only what the program can use
(`SpaceTheory.Reachable.unchanged`); FOLDERS are those in which `(library NAME)` is
looked up. Relay runs an unfolded program as PeTTa does. These are the differences:

| In PeTTa | In Relay |
| --- | --- |
| a call that no equation fits has no answer | it stays as it is, so there is a last equation `(= (f $x) (empty))`, or none for a language that keeps calls, as HE does |
| `(cons $h $t)` in a pattern | `(decons-atom X)` gives the pair; the equations of a function that takes lists apart become one (`BottomUp.Columns.ordered`) |
| a variable that has a value is compared in a pattern | there it would be another variable, so it is compared with `==`; in a `match` it stands for its value, as in PeTTa |
| only an arm `Empty` takes a `case` without a value | a variable takes it too, so the `case` has an arm `(Empty (empty))` before it |
| `($f $a $b)` calls a lambda with both | `fn` takes one operand after the other, a function that a word names takes all |
| `if` takes everything but `True` for false | an `if` only where the value is a truth value, and a `case` otherwise |
| `collapse` may write | `reify` may only read; a program that writes is collected with `work:live` |
| a match in `collapse` keeps its variables | a function of its own does that |
| a space is there as soon as something is added to it, and any symbol can name one | the names in the text are bound to spaces first, and other ones are looked up |
| a call that does not fit the declared type has no answer | the check comes from the definition (`checked` in [Types.module](../../langdef/basis/Types.module)), and the declarations are facts |

Few words of PeTTa are Relay's own. Some are an expression there, as `(size-atom xs)`
for `(length xs)`; the table in [relay.metta](petta/relay.metta) has them. The others
come with the program, from the definition. Relay has no lists of unknown length, so a
program that hands a variable without a value to a function that takes lists apart is
refused, and so is one that reads its own equations.

A type with variables stands for its instances: with `(: same (-> $a $a Bool))` the
first operand says what `$a` is, and the second one has to agree. A function whose name
is syntax in Relay, as `unify`, gets another one, `own-unify`, if the program only calls
it. A function that cannot be unfolded is left out if no question can reach it, and a
comment says so.

An atom that a variable holds is looked at before the program adds or removes it. If it
is an equation or a type, the program prints it and stops there.

A program can add and remove equations while it runs, if they stand in its text:
`(add-atom &self (= (f $x) B))` adds the unfolded equation. In PeTTa a word is a function
as long as it has an equation, so each one brings its own last equation with it and takes
it away again. `(remove-atom &self E)` takes every equation that can be equal to E; which
ones these are, the text says.

After `(add-translator-rule! f)` the answer of `f` is a program. If its equation has the
answer under `quote`, as a `for` that becomes a `let` over a `superpose`, it takes the place
of the call before anything is unfolded.

[Small programs](../../tests/gslt/petta/relay) show each of these points and what is
refused. `make test-gslt-relay` runs them in both languages and compares each question;
[check_relay.py](../../tests/gslt/petta/check_relay.py) does so for any folder.

The claim is about answers, each as often as in the definition. Their order is
free. What a program does beside, such as printing, happens in the order of the
unfolded program, and a condition that cannot be true need not run.
[The test](../../tests/gslt/petta/programs.metta) also runs every program by the
definition alone and compares the answers, and [the one for HE](../../tests/gslt/petta/he.metta)
compares them with those of HE itself. `make test-gslt-petta-programs` unfolds all
files of [tests/petta](../../tests/petta) with their questions and compares what they
print with the originals. It counts what stays as it is written.

### The processor as the host

A program over whole numbers and terms can go down to the processor. With
[gslt_registers.metta](../gslt_registers.metta)

```metta
!(import! &self (library gslt_registers))
(= (range $n) (if (== $n 0) Nil (Cons $n (range (- $n 1)))))
(= (sum Nil $s) $s)
(= (sum (Cons $x $l) $s) (sum $l (+ $s $x)))
(= (total $n) (sum (range $n) 0))
!(registers:native total 1)
!(total 1000)
```

the function `total` of one parameter runs there from then on, called as before, together
with `range` and `sum`. The equations, as the program has them at that moment, become one
kernel (`registers:program`, `registers:text`), and `tcalc:kernel` makes machine code of it.
How this comes about is a definition too, in three small modules:

- [Registers.module](../../langdef/basis/Registers.module): the parameters stand in
  registers. A call in last place, of the same function or of another one, changes them and
  takes another turn. What is read behind a call whose value is needed waits on a stack.
- [Division.module](../../langdef/basis/Division.module): what a quotient and a remainder are
  differs from language to language. It has them all as inferences over the same steps, and
  PeTTa takes its own: a quotient that comes out even, and a remainder with the sign of the
  divisor.
- [Records.module](../../langdef/basis/Records.module): a term is a word. What a pattern asks
  of it becomes a choice, and a new expression is written at the end of a heap.

What the processor does not know is not refused. A turn has no effect before it ends, so
the program stops there, and the language goes on: with a number that has a point, with a
result that is no signed 64-bit word, with a call of a word that is not known here. It comes
back to the processor when it had come far enough before to be worth it, so a program is
never much slower for having been put there. A program with a limit on its steps (`--fuel`)
keeps all turns, so that they are counted. The first lines of gslt_registers.metta say what
a run answers and what it leaves in its frame.

[check_registers.py](../../tests/gslt/petta/check_registers.py) runs fixed and random functions
of numbers on the processor and compares them with a model that evaluates the equation, and
with PeTTa itself. [check_records.py](../../tests/gslt/petta/check_records.py) does so for random
programs of several functions that take lists apart and build them. A call comes to the
same, all its answers or its error, with `registers:native` and without it. `make
test-gslt-registers` runs both.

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
| 4 | `petta` | The same goals as equations of PeTTa and HE |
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
