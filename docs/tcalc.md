# The transform calculus in CeTTa: `--lang tcalc`

Under `--lang tcalc` CeTTa reads a program of the transform calculus, a
constraint multiset rewriting calculus whose transforms take, read, tell, check and
make, and prints the program's **outcomes**: the states in which no step is
admitted, reached from the initial state.

tcalc is a moving target. The name covers a family, a web, of transform steps
that differ in a few choices:
* whether the space is a bag or a set;
* how many matches one step commits;
* whether a firing's checks are asked before or after its own tells;
* whether transforms sit beside the space or are held in it;
* whether knowledge lives in one space or at several worlds.

Each implementation is one point of that family. This lane reaches several
points, and a run never assumes which. Every output starts with the
**interpretation** it was computed under, a tuple with one value per choice,
and a program that names no step is run under every step the lane knows, one
interpretation after another. A program may combine fixed transforms and
transforms in its space. This runner uses one world.

The implementation lives in `native/tcalc/`:

| file | role |
|---|---|
| `tcalc_core.c`, `tcalc_core.h` | the calculus: terms, transforms, programs, the step disciplines, the exploration |
| `tcalc_reflection.c` | reading a closed transform, its own occurrence and the growing plans of one run |
| `tcalc_store.c` | the representation of states and programs, and the record of an exploration, included by `tcalc_core.c` |
| `tcalc_core.cesta`, `tcalc_core.export.c` | Cesta ownership rules for `tcalc_core.c`, `tcalc_store.c` and `tcalc_flat.c`, and the generated C file (section 7) |
| `Fire.module`, `tcalc_fire.generated.h` | the order in which one match is decided, as a checked Cesta protocol (section 7) |
| `tcalc_syntax.c`, `tcalc_syntax.h` | the reader of `.tcalc` programs |
| the notation translator, beside the reader | programs written in f1r3lang or CHR notation, translated into `.tcalc` form (section 8) |
| `tcalc_cetta_module.c`, `lib/tcalc.metta` | tcalc as a module of MeTTa (section 9) |
| `tcalc_cli.c`, `tcalc_cli.h` | the runner: the profile, the interpretation, the output |
| `tcalc_axes.data` | the axes of an interpretation and their values, declared once |
| `tcalc_flat.c` | `backend=x86-flat`: the adapter between the core's matching and the decider, part of the Cesta unit (section 7) |
| `tcalc_x86.c`, `x86/` | `backend=x86-flat`: the decider and the copied `flat_fire` runtime image (section 7) |
| `tcalc_lists.export`, `tcalc_axes_*.export` | the Cesta declarations of the growable lists and the axis enums and spellings |

What a run shares with the rho lane is `src/runner.h`: the budget it spends,
the schedules by which one run picks its steps (declared in
`lib/runner_axes.data`), the breadth-first exploration of the states reached,
and the record of one run's configurations (section 5). It is part of the
Cesta unit too. `tests/run_fixtures.sh` runs the fixtures of both lanes.

The examples in `tests/tcalc/` are checked by `make test-tcalc-core` (the core,
reader and runner alone, under AddressSanitizer and UndefinedBehaviorSanitizer)
and `make test-tcalc` (the `cetta` binary).

## 1. A program

In a sectioned program the place of a form says what it does. Here
`step` names a policy option, one of the starting atoms and a transform.

```
(tcalc
  (policy (step one))
  (space multiset (water) (step 1) (mode fast))
  (transforms
    (step (take (water) (step 1)) (make (tea)))))
```

The outcome is `(mode fast)` and `(tea)`. The reader never treats the
first atom as a judgment declaration. In [roles.tcalc](../examples/roles.tcalc)
the space also contains a quoted transform. Removing its quotation would
let it take the tea and make coffee.

The outer `tcalc` expression occupies the whole file. Each section is
optional and may appear once, in any order. The same theory can be used
with several initial spaces or execution policies. For example, a theory
that permits both tea and coffee answers “can I get tea?” positively.
It answers “does every next step give tea?” negatively. Choosing a schedule
that tries tea first does not change either fact.

| Section | Contents |
|---|---|
| `(space multiset ATOM ...)` or `(space set ATOM ...)` | Initial atoms, with unknowns shared across the space |
| `(transforms (NAME CLAUSE ...) ...)` | Fixed transforms, each with its own local variables |
| `(theory DECL ...)` | Declarations such as sorts, equations, rewrites, contexts and inferences |
| `(policy OPTION ...)` | `step`, `ask`, `matches`, `backend`, `observe`, `schedule`, `budget`, `region` and `halt` |
| `(queries GOAL ...)` | Questions and commands such as `prove`, `query` and `derive` |

Section names and declarations are checked. For example, `(transfroms ...)`
in place of `(transforms ...)` gives a line and column. Inside `space` both
spellings are data. The usual term syntax for variables, binders and
applications applies throughout.

### Transforms in a space

```lisp
(tcalc
  (space multiset
    (whenever (take (go)) (make (await (take (water)) (make (tea)))))
    (go) (water))
  (policy (step one)))
```

The first firing reads its own `whenever` and takes `(go)`. It puts an
`await` in the space. The next firing takes that `await` and the water
together. The tea and the `whenever` remain. Without `(go)` there is
nothing to take the water.

An `await` consumes one copy of itself. A `whenever` reads one copy.
The occurrence participates in the same conflict checks as the other
takes and reads. For instance, cancellation and successful delivery
cannot both take one copy of an `await`. A transform in the
`transforms` section is fixed and has no such occurrence.

In receiver shorthand a new variable in any clause binds its occurrences
throughout the receiver. Each firing opens a fresh copy. The following
two terms are the same atom.

```lisp
(await (take (send water $x)) (make (cup $x)))
(await (x. (clauses (take (send water x)) (make (cup x)))))
```

The second spelling gives the parameter an explicit scope. A surrounding
binder still supplies its own values underneath it. For instance the
pattern `(await $body)` can read that abstraction, and
`(@apply $body spring)` opens the clauses at `spring`. Renaming the
parameter has no effect on equality. In a bag two equal occurrences
can fire twice. A set contains at most one of them.

Only closed, readable transforms at the top level act. A malformed
description is data. Use an explicit `clauses` body with no enclosing
parameter to capture a space unknown. In
`(await (clauses (take (go)) (make (result $u))))` an
unknown `$u` in the space must receive a value before the receiver can
fire. An occurrence cannot supply its own missing value by matching a
transform cached on another branch.

### Sending a receiver

[receive_code.tcalc](../examples/receive_code.tcalc) sends
`(send install (@ (await ...)))`. The receiver on `install` takes the
message and puts `(* $p)` in the space. The receiver on `water` can
then take `(send water spring)` and produce `(cup spring)`. Making
`$p` instead leaves the quotation and the water message untouched.

Quotation and activation cancel in either order. The two equations
`(* (@ P)) = P` and `(@ (* x)) = x` apply after substitution and under
binders. Thus `(@ $p)` matches even a plain `a`, with `$p = (* a)`.
A pattern `(@ (cup $p))` requires a quoted cup. The strict rho
presentation uses its own constructors to keep a literal drop of a
quotation inert. Its one-sided law is described below.

A unary quotation and a unary activation are forms of the calculus.
The two fields of an ordinary pair cannot supply either form. This
distinction is preserved by substitution.

| Pattern | Value | Result |
| --- | --- | --- |
| `($h $x)` | `(cup a)` | `$h = cup`, `$x = a` |
| `($h $x)` | `7` or `(@ (cup a))` | No match |
| `(@ ($h $x))` | `(@ (cup a))` | `$h = cup`, `$x = a` |
| `(@ $x)` | `7` | `$x = (* 7)` |

For example, adding `(read (op $h))` with `(op @)` present cannot
make `(val ($h $x))` consume `(val 7)`. If `@` were an ordinary head
of quotation, the equation `(@ (* 7)) = 7` would give a solution to that
pair pattern. A condition can only restrict these solutions.

Bare `@` and `*` are available as data. The printer escapes these data
names in the head position of a unary pair. Receiving `(op @)` and
making `($h (* a))` prints `(\@ (* a))`. Reading it again gives the
same pair. A written `(@ (* a))` gives `a`. A longer application such
as `(* 2 3)` is an ordinary term.

### Reading and rebuilding a receiver

A trailing `(@rest $cs)` in `await`, `whenever` or `clauses` captures the
remaining clauses in the order written. The value `(clauses ...)` is
data. Reusing the suffix in the same position splices its fields into
the new description. Empty tails and repeated clauses are preserved.

```lisp
(transform inspect
  (take (@ (await (take a) (@rest $cs))))
  (make (tail $cs)))
(@ (await (take a) (read c) (make b) (make b)))
```

The result is `(tail (clauses (read c) (make b) (make b)))`. Changing
the first clause to `(take z)` prevents a match. To keep the scope of
a parameter use `(@rest (@apply $cs x))` beneath its binder. For example
the following transform reads and applies the continuation at `7`.

```lisp
(transform inspect
  (take (await (x. (clauses (take (msg x)) (@rest (@apply $cs x))))))
  (make (tail (@apply $cs 7))))
(await (take (msg $x)) (make (ok $x)))
```

This yields `(tail (clauses (make (ok 7))))`. A plain `$cs` cannot
carry a reference to `x` out of its scope.

[ordered_receivers.tcalc](../examples/ordered_receivers.tcalc) puts
two receivers in messages. The choice of the first receiver is itself
an atom. A transform adds a notification to that receiver and releases
the second on receipt of the notification. Either can win the token if
both are initially active. With `(first a)` only `a` wins. If the
selected receiver is blocked, the second remains quoted.

### Rewrites as terms

```lisp
(step one)
(context box 0)
(x. (~> (a x) (b x)))
(box (a 7))
```

A directed rewrite in the space reads itself and replaces its subject.
Here it may also act in the first field of `box`. The outcome contains
`(box (b 7))` and the rewrite. Without the context the box stays as it
was. Putting the rewrite under `@` prevents it from acting anywhere.

In a module, `(l ~> r)` is a term of the declared binary constructor
`"~>"`. Both sides share the enclosing scope. In
[ActingRewrites.module](../examples/ActingRewrites.module) a submission
and its matching permit produce this term. The permit of another ticket
leaves the submission pending. The same text outside the parentheses in
a rewrite declaration describes a fixed step.

[PeTTaRewrites.module](../langdef/definitions/ho/PeTTaRewrites.module)
identifies a definition entry with a rewrite by an ordinary equation.
The reader follows unconditional equations between a constructor
pattern and a rewrite at the root. It opens any surrounding binders
with fresh names, checks their sorts, then closes the result over the
same names. For example, an equation identifying `Eq a b` with
`(a ~> b)` also exposes the rewrite of `x. Eq (F x) x`. Two distinct
readings in the same class leave that atom inert. Other atoms can
still fire.
[DeduktiInstallation.module](../langdef/dedukti/DeduktiInstallation.module)
requires `keeps` before it publishes the checked sides. Variables and
guarded positions retain their scopes. These theories extend the existing
language definitions. They do not change the default session protocol.

### Flat programs

```
; Two jobs want one token.
(job a)
(job b)
(token)
(transform start (take (job $j) (token)) (make (done $j)))
```

A flat program is a sequence of S-expressions in MeTTa's lexical conventions. A
string says what it says in MeTTa. For example, `"\r"` is one character, and an escape that
is not known, as in `"\q"`, keeps its backslash. A form whose head is a reserved
word is a declaration. Every other top-level form, including a misspelled
declaration, is an atom of the initial space.

| form | meaning |
|---|---|
| `(transform NAME CLAUSE ...)` | a transform |
| `(step S)` | the step: `one`, `round`, `synchronous`, `bag`, `every`, `maximal`, `unique` |
| `(ask A)` | when checks are asked: `after-tells` or `before-tells` |
| `(space S)` | `multiset` or `set` |
| `(matches M)` | what counts as one match: `symmetric` or `keys` |
| `(backend B)` | what decides the firings: `c` or `x86-flat` |
| `(observe O)` | `outcomes`, one `run`, or only the `final` state of one |
| `(schedule S)` | how a run chooses its steps: `canonical` or `rotating` |
| `(budget N)`, `(budget N (again M))` | units of work for the exploration, and of them for a second search for every answer (section 1) |
| `(region NAME ...)` | the transforms `every` and `unique` range over |
| `(halt T)` | a fixed atom `T`, the goal of a query: a state that holds it is an outcome, with no step; one declaration an atom, and several mean any of them |
| `(put T)` | an atom whose head is a reserved word |

Each declaration other than `halt` is made at most once, and transform names are distinct.

**A halt atom is an observer of a query.** It cuts a run's outgoing steps at a state that holds its
atom, and that cut answers one question: whether the atom is reachable. Cutting the outgoing edges at
a goal keeps every path to the goal, so the goal is reachable in the cut run exactly when it is in
the whole one, also where transforms take atoms and choose among matches (MeTTapedia,
`StopAtObservation.target_reachable_iff`, for a goal the program's equations do not move). Any other
question asked of the cut run, its outcomes, a count, a state beyond the goal, can be answered
otherwise than by the whole run: the cut run is no definitional extension of the whole one that
includes it by the identity (`no_identity_extension`: a clock that goes from two to four, cut at
two, loses four). A program writes a halt for a query it asks; `halt_every`, `halt_one` and
`halt_any` below are such programs, whose query is the count they stop at; an observation of a
GSLT module's runs (section 11, Observations) is this halt with its parameters. The clauses of a transform,
each any number of times:

| clause | meaning |
|---|---|
| `(take P ...)` | atoms consumed: each pattern selects a present occurrence, all distinct |
| `(read P ...)` | atoms read and kept; a read occurrence is never one the firing takes |
| `(tell (= A B) ...)` | equations added to the knowledge |
| `(check (= A B) ...)` | an equation that must hold at every solution |
| `(check (/= A B) ...)` | a guard: no solution makes A and B one term (`guards_disequation`) |
| `(check (< A B) ...)`, `(check (<= A B) ...)` | a guard: A and B are integers in that order, a side possibly a sum `(+ A B)` (`guards_integer_order`) |
| `(absent P)` | no present atom matches `P`, at any solution |
| `(any P)` | some present atom matches `P` at every solution |
| `(count N P)` | exactly `N` present atoms match `P`, at every solution |
| `(query P)`, `(collect P)` | the same occurrences match `P` at every solution |
| `(collect (x. P) $rows)` | bind the bag of values of `x` from the matching occurrences |
| `(fresh $n)` | reserve a rigid name in this firing's opening |
| `(make P ...)` | atoms made, each a new occurrence |

In a transform, `$name` is one of the transform's own unknowns. In an atom, `$name` is an
unknown of the initial state, shared by every atom that mentions it; an atom may
even be an unknown, which any pattern can meet.

An outer binder in `any`, `count` or the two-argument `collect` gives each
occurrence its own witness. For example, with `(a 1) (a 1) (a 2)` present,
`(any (x. (a x)))` holds and `(count 3 (x. (a x)))` holds. An unconstrained
rule variable in `(any (a $x))` could also become 3, so that check fails.

```lisp
(step one)
(await (take (go)) (collect (x. (a x)) $rows) (make (reply $rows)))
(go) (a 2) (a 1) (a 1)
```

The reply is `(reply (bag 1 1 2))`. The inputs remain. A projection reads
the entry space, including occurrences taken by this firing. The binder
must occur in the pattern. A projection counts each member selection
for each matching occurrence. For example, matching `(box (bag q x))`
against one `(box (bag q q))` gives two copies of `q`. A trial that would
have to constrain a space unknown cannot establish an exact count or
bag. For example `(e 1 $u)` leaves the
result of `(collect (x. (e x x)) $rows)` undecided until more is known.

An ordinary take or read can select a member and bind the remaining
collection, using the same matcher as a contextual rewrite. For example
`(take (reply (bag $x (@rest $more))))` offers one choice per occurrence.
If the reply holds `(bag 1 1 2)`, selecting a 1 leaves `(bag 1 2)`.
The original reply is still one occurrence. Two firings cannot both take
it in a joint step. Use `(bag (@rest $more))` to splice the remaining
members in a product. In a vector the selection takes a prefix.
A tell that opens a known collection uses the same member choices,
including across aliases and multiple equations. Observing the first
entry of a collected bag this way offers every eligible member.
A splice that depends on a lexical argument remains in its continuation
until application supplies that argument.

Both `collect` and `fresh` bind a new local for subsequent checks and
products. A take, read or tell cannot also supply it. The issuance ledger
belongs to the state. Reservations in a joint step are disjoint, failed
matches release their reservations, and deleting the last copy of a name
leaves it issued. The displayed `ν[0]` labels a rigid value. Typing that
text makes an ordinary symbol, printed as `\ν[0]`. The ledger covers one run.

For `step one` with `observe outcomes`, both stores compare closed
states up to renaming when the names are private. For example, two
requests that receive different names have one outcome regardless of
which request was served first. A pair that shares one name remains
different from one containing two names. A cycle that creates a name
and then drops it can return to the same state.

The comparison uses a copy of the live terms. It never renumbers a
published handle or resets the issuer. The check is conservative.
It retains concrete identities for external services, dynamic programs,
collection observers and runs that expose their steps. Open states also
retain their ledger. Names alone grant no access control over a shared
space. A process that can read a name can use it in another message.

```lisp
(step one)
(transform send (take (go $x)) (fresh $reply)
  (make (ask $x $reply)
        (await (take (answer $reply $y)) (make (got $x $y)))))
(transform serve (take (ask $x $r)) (make (answer $r (for $x))))
(go 1) (go 2)
```

Each receiver accepts its own answer. A make-only unknown in place of
`$reply` could unify with another request's unknown.

In flat input, an unrecognized form such as `(show space)` becomes an atom.
Use sections to catch misspelled declarations. Invalid clauses report their
line and column. Examples include a named space `(put SPACE TERM)`
(`refused_named_space`), a disequation `(tell (/= A B))`
(`refused_disequation`) and a projection that lacks its outer binder
(`refused_collect`).

A term nests as deep as memory allows, in the text of a program, in a question
and in an answer. A variable stands at most 4096 lists deep in a term, the two
sides of a rewrite nest at most as deep, and premises nest at most 1024 deep in
premises; a program that goes further is refused with that reason. The names of
binders are printed down to the same depth: what stands deeper is written with
`(lam BODY)` and `^N`, which reads as the same term.

### Binders, premises and checked commands

Write a binder as `(x. BODY)`. The declaration `(native-binder lam)` also
allows `(lam BODY)`, where `^0` names the nearest binder.
Labels use Lean's identifier characters with the mathematical prime
`′` as an additional suffix. Examples include `α`, `x₁`, `x'` and `_p`.
Scope lookup compares the exact UTF-8 spelling. Renaming a binder together
with its occurrences leaves its meaning unchanged.
`(@apply F X ...)` applies a function with capture-avoiding
substitution. A pattern such as `(x. (y. (@apply $f y x)))` captures an
abstraction over the two arguments in that order. A bare unknown under a
binder cannot capture a dependency on that binder. Inside a pattern,
`(@text $body)` explicitly captures raw syntax for use within a binder.
A transform that copies such a text fires only once the text is known.

Terms are compared after their applications are performed. `f` and
`(x. (@apply f x))` stay two different terms, although they agree wherever
they are applied. An unknown applied to distinct bound names gets the function
that takes those names as its parameters. The transform's checks and premises are
decided for that value, and its products are made from it. A second pattern in
which the unknown stands alone can ask for the shorter form:

| pattern | atom | value of `$f` |
|---|---|---|
| `(Uses (x. (@apply $f x)))` | `(Uses (x. (@apply double x)))` | `(x. (@apply double x))` |
| `(Uses (x. (@apply $f x)) $f)` | `(Uses (x. (@apply double x)) double)` | `double` |
| `(Twice (x. (@apply $f x x)))` | `(Twice (x. (g x x)))` | open: several functions fit |

Where several values fit and none of them stands for the others, the match is
undecided. It does not fire, and it is not counted as a mismatch either: the
run ends with `(finished false)`. Patterns are met in the order written, so
in a transform with `(Uses (x. (@apply $f x)))` and `(Name $f)` as two patterns,
`(Name $f)` belongs first: it fixes the function that the other one checks.

All the take and read patterns of a firing use one well-scoped substitution.
If two patterns share a function unknown, the same abstraction must match
both selected atoms, including when their binders have different names.

A judgment can return values for a call such as `(query typing TERM)`.
`(query typing TERM (out TYPE))` asks whether that same judgment returns
the supplied type. The expected output is closed and follows the mode's
output order. A checked matching answer suffices for this observation.
Without a matching answer, unfinished searches keep their incomplete or
undecided status. Closed binders compare up to renaming.

A directed rewrite `(rewrite NAME LEFT ~> RIGHT)` takes one term and fills
its place with the result. `(context HEAD PORT)` declares congruence at the
zero-based constructor port. `each` admits all member ports of a carrier.
`(context HEAD PORT body)` enters the abstraction at that port, opening its
body with a fresh name and closing it again after the firing. A frame written
as `(context HEAD PORT (body SORT))` also gives the opened name its binder sort.

A contextual program explores one firing per step, both at the roots and
at the places named by its frames. A sequence of frame permissions selects
a place independently of other places holding the same term. A frame itself
makes no move.

A rewrite can select members of `bag`, `set` and `vec` values at any depth
of its pattern. `(@rest $r)` at the end of a collection pattern binds its
remainder. In a made collection it splices those members back in. Bag
selectors take separate occurrences, set selectors can share an equality
class, and vectors select a prefix. All the selections share the transform's
scoped substitution.

`(collection bag flatten (unit Zero))` declares that nested bags compose,
that a singleton is its member and that `Zero` is the empty bag. A selected
member can then be a sub-bag. With `(context bag each)` these sub-bags are
also places for rewriting. The same declarations on `vec` keep the order of
its members and use contiguous sub-vectors as places. A unit without
`flatten` is still no member, so a variable of the pattern can take one
member, or no member and be the unit.

A bag has as many sub-bags as subsets. The search tries only those that a
rewrite can meet, in a bag or a set. One that passes the other members on, as
`(bag A B (@rest $r)) ~> (bag C (@rest $r))`, takes all its steps at the whole
collection. One that lists k members, each with a constructor of its own, needs
the parts with k members. One with another constructor outermost needs none, or
the empty part if the unit has this constructor. The rest needs all of them: a
rewrite that drops the others, or puts them inside another term, does something
else for each part. A proof can cite any part that takes the step, and
`(derivations SORT TERM)` lists all of them.

`(context bag each once)` leaves out the sub-bags at which a rule only repeats
a step that it takes at the whole bag or at a single member. The successors and
their proofs from other places stay the same, and `(derivations ...)` lists
fewer proofs of the same step.

Two flattening operations can share a sort. If `D` erases its singleton
wrapper, `D(C(A,B))` can match the part `C(A,B)` of `C(A,B,K)`.
The same pattern can fill one field of a larger pattern. A written head
therefore need not select a single member. A shared unit can also let a
field select no members. Each reduction uses the laws declared for the
operation that owns the wrapper.

On a vector a numbered context counts the fields before the hole.
`(context Tape 0)` can change only the first member, or a segment
starting at zero when `Tape` flattens. For port 1 the preceding field
is one member of an ordinary vector. In a flattening vector it can
stand for any nonempty prefix, and for the empty prefix if a unit is
declared. The same test applies to a segment cited in a proof.

A carrier can have its own head and a separate collection type for its
remainder. For example,

```lisp
(collection "Par" bag (rest (HashBag "Proc")) (sort "Proc") flatten (unit ("Stop")))
(result-sort "Ready" "Proc")
```

`("Par" ("Ready") ("Stop"))` then has sort `"Proc"` and the normal form
`("Ready")`. Capturing its remainder gives a value of `(HashBag "Proc")`.
The structural heads `(HashBag T)`, `(HashSet T)` and `(Vec T)` keep their
element types and have the ordinary laws of their collection kind.
Flattening a singleton requires the member and result sorts to agree.
A structural collection of `T` has a different sort from `T`, so a
flattening declaration belongs on the homogeneous constructor. The
free name `((Free T) NAME)` carries its declared sort. A derivation
writes its judgments with the words `arguments`, `sequent` and `given`,
and no collection can have one of them as its head. A constructor of the
same name is written as a text, `"arguments"`.

A compiled module declares its complete object signature after resolving
imports, parameters and joins. A raw program can omit this declaration
when its signature is partial. An unknown constructor then leaves its
formation undecided. In a closed signature an undeclared constructor
cannot form an object. Running out of search work still leaves a question
open in either case.

```lisp
(object-signature (String "Text") (Integer "Count")
                  (Token "Digit" (dfa 0 (0 (48 57 1)) (1))))
(result-sort "Tag" "Text")
(prove "Text" "Tag" = ("Tag"))
```

Here the text `"Tag"` and the nullary constructor `("Tag")` are distinct
objects of the same sort, so the equality is refused. A free name such
as `((Free "Text") "Tag")` is a third object. The atomic carriers are
`String`, `Integer`, `Double`, `Bool` and `Token`. Integers have arbitrary
precision. Doubles are finite binary64 values and retain the sign of
zero. A token contains a complete word. The table gives the initial
state and one row per state, numbered from zero. Each row begins with
its acceptance bit and lists disjoint intervals `(LOW HIGH TARGET)` in
increasing order. Both ends are inclusive. This example admits precisely
one ASCII digit.

The source reader compiles a token's lexical expression with the regular
token compiler. Search offers literals from the question and declarations,
then generates accepted words by length. A theory map that leaves the
words unchanged must carry the whole source language into the target.
A failed inclusion can report a distinguishing word as Unicode code points.

An `(equation NAME (at SORT LEFT = RIGHT) ...)` declares typed equality.
`(congruence HEAD PORT SORT)` gives the sort at a place for conversion.
An abstraction parameter can add `(body DOMAIN)` at that place. Its argument
sort is written `(Arrow DOMAIN CODOMAIN)`.

The sort of an equation or a rewrite can have variables that its left side
does not have. Where the law is used, the sort of the place gives them their
values, and the premises are asked at these:

```scheme
(equation "Means" (at $A $a = $b
  (when (relation "stands" (sorts "Sort" $A $A) $A $a $b))))
```

A term is equal to what it stands for, at every sort `$A`. If `"x"` is a text
of `T` and of `U` and stands for `"y"` at the one and for `"z"` at the other,
then the pair of `"x"` and `"x"` in `Prod T U` is equal to the pair of `"y"`
and `"z"`, and not to the pair of `"z"` and `"y"`. A question says the sort of
its root, and the constructor around a place says the sort of the place. A
term in the space has the sort that it has by itself. If it has several or
none, the law is undecided there, and the run says that it is not finished.
If a premise finds another value than the place has, the law does not apply
there.

Several functions can fit a sort such as `(@apply $f ("T"))` at a place of the
sort `T`, and then the place does not decide `$f`. The law and its premises
are undecided there, too: they can hold for one of these functions. Only what
fails for each of them is refused.

The right side of a rewrite can use these variables, too. "A term of a
product is a pair" is such a law. Alone it goes at its own result again and
again. So it takes only a term that is not written as a pair, which a
judgment can say:

```scheme
(infer Pair (($A "Sort") ($B "Sort") ($x $A) ($y $B))
  --- (a-pair $A $B ("pair" $A $B $x $y)))
(infer NoPair (($A "Sort") ($B "Sort") ($p ("Prod" $A $B)))
  (absent (a-pair $A $B $p)) --- (no-pair $A $B $p))
(rewrite "Expand" (at ("Prod" $A $B) $p
  ~> ("pair" $A $B ("fst" $A $B $p) ("snd" $A $B $p))
  (when (relation "no-pair" (sorts "Sort" "Sort" ("Prod" $A $B)) $A $B $p))))
```

A program is refused when it is read if the right side of a rewrite has a
variable that neither its left side, nor its sort, nor a premise has, or if a
premise is asked at a sort that nothing before it gives.

`(prove SORT LEFT = RIGHT)` searches for a finite conversion witness. A
`(prove SORT LEFT ~> RIGHT)` searches for exactly one permitted rewrite,
with any finite number of equations before and after it. The two forms
check the endpoints' formation. A quoted or replicated term can admit
conversion through a port whose operational context is absent.

`(prove SORT LEFT ~>* RIGHT)` searches for a finite path of equations
and proper rewrites. Its witness contains an ordered list of ordinary
`prove` claims. Replay checks each claim and joins consecutive claims
at their formed endpoints. The empty path proves reflexivity. A scoped
premise can cite `(prove SORT LEFT ~>* RIGHT)` once it has both endpoints.

An existential search can omit specified states of its outer path:

```lisp
(prove T (A) ~>* (D) (avoiding (at T (B)) (at T (C))))
```

Each key is a closed pair of sort and term in the representation used
by the frontier. Binder names may differ. The comparison is by exact
term identity, not convertibility. It covers both endpoints and works
in both directions of equation search. The same option works with
`=` and `~>`. It does not change the premises of a rule, enter the
returned proof, or supply a witness to `check-proof`. Replay still
checks the unmodified claim. A refusal with exclusions is not a
refutation of the unrestricted claim. The option is for contextual
proof search, not listings or whole judgment trees.

`(under (premises PREMISE ...) (prove SORT LEFT ~>* RIGHT))` searches
relative to the supplied typed premises. The premises use the same forms
as guards on rewrites and equations, including scoped premises. A witness
cites the premise in its one-based order with `(hypothesis INDEX)`.
Check such a witness with `(under (premises PREMISE ...) (read-proof CLAIM))`.

For a proof that will be instantiated later, use
`(under (schematic (parameters NAME ...) (premises PREMISE ...)) GOAL)`.
The listed identifiers select the `Free` objects whose instances can
contain other names. For example, the spelling of `p` gives no evidence
that a future value of `p` excludes `a`. A premise that `a` is fresh
for `p` supplies this evidence. It also establishes that `a` denotes a
name. The same premise suffices under an ordinary constructor such as
`Wrap(p)`. Additional fields each need their own justification.
Parameters leave the one-based numbering of premises unchanged. Supply
the same parameter list and premises when replaying the proof.
The result is a `conditional-proof-reading` at that premise context.

A parameter can also stand for a collection, as a whole field
`((Free (HashBag "T")) "xs")` or as the rest of a written one,
`((HashBag "T") ("A") (@rest ((Free (HashBag "T")) "xs")))`. The question
asks for every value of it. `proved` means that the claim holds for each
value, `refused` that it fails for some value. Otherwise the answer is
`unfinished`. A free name of a collection sort is read in the same way in
a question without parameters, and in one whose parameters do not list it.

`(check-proof CLAIM)` returns the replay verdict. The witness of a claim
can be a native application `(@apply (p. WITNESS) ARGUMENT)` with several
uses of `p` at premise ports. The application opens by capture-avoiding
substitution into the shared term graph. Each premise use still checks its
own statement and scope. Use `read-proof` to print the expanded reading.
`(read-proof CLAIM (citations))` returns the checked reading as
`(proof-graph (citations PROOF ...) ROOT)`. Its zero-based
`(proof-ref INDEX)` references cite checked premises in dependency order.
The reading keeps each collection carrier and occurrence at its use.
Transport maps the cited proofs and binds the images into the ordinary
native witness before replay.

Use `(read-proof CLAIM (citations occurrences))` to see which typed
instance fired. The rewrite name on each edge becomes `(occurrence I NAME)`.
`I` counts from zero within that declaration in written order. The two
directions of an equation share the same ordinal. A witness can use
this selector in place of its rewrite name to require that particular
instance. Replay still checks the endpoints, place and all premises.
When the proof leaves a collection selection implicit, this reading
includes the member choices used by the successful match. Two distinct
choices may support the same conclusion. Supply the original selector
to require that choice.

Use `(read-proof CLAIM (citations selections))` to see which original
positions supplied each field of an explicit collection match. This
observation describes the choice to a theory map. It keeps omitted
choices implicit. A `(choose (positions BLOCK ...))` in the reading
is data for the map. A replayable witness uses the resulting digits.

Combine the two projections with
`(read-proof CLAIM (citations occurrences selections))`. The reading
records both the typed declaration and the positions used in the
successful match, including inferred choices. It also records forced
selections. A vector prefix whose length followed from its remaining
fields can require a length digit after a change of presentation.
A computation inside a judgment accepts the same flags in the same
order after `citations`.

- A bag, set or vector block gives the number of opened binders,
  the carrier with its original head and members, and the fields in
  pattern order. A pair
  `(I 1)` consumes the occurrence at zero-based position `I`. A pair
  `(I 2)` selects it and leaves it for a later field in a set. Omitted
  positions are untouched. The opening count applies to the outer
  telescope. Variables bound inside the pattern keep their indices
  when the carrier is normalized.
- In the combined reading, `(nested R)` identifies a literal collection
  field that may match a group, even when it selected a single member.
  `R` is one if the pattern has a remainder and zero otherwise. The
  remaining fields determine whether a prefix length can be inferred.
- A vector consumes a prefix at each group field. A `within` block
  gives the path to a carrier in the pattern. It lets a permutation
  move all choices inside a field together.
- A caller's `matched` choice surrounds the reference to the shared
  proof. Callers can select different occurrences of one answer.

A value supplied by an earlier premise can also become a pattern.
Its fields follow the value's new order. For example, a rewrite asking
for the very same bag twice can use both equal copies in the opposite
order on the second call. The reader marks these positions with
`instance` and follows nested `element` positions through the
substitution. A literal collection pattern keeps the field order
written in the rewrite.

A field supplied by an earlier call is marked `(supplied MODE REST)`.
`MODE` records how the source matched it. `REST` is one if the
carrier pattern has a remainder. The receiving declaration determines
how to encode its image. For example, when a supplied set becomes one
member, its group mask `1 1` can become the member choice `0`.
Copying just the first digit would retain the member instead of
consuming it. The rewrite's result alone need not reveal the difference.

For a supplied collection used as a pattern, each selected member
can carry a match of its own. If a map identifies two set members,
their receiving positions and the matches below them must agree.
A singleton flattened into a surrounding bag carries its own
permutation into that bag. An empty contribution leaves no choice.
A conflict yields `(TransportPending choice-order ...)`. The receiving
statement may have other proofs.

In `tests/tcalc/supplied_sets.module`, `Twice` asks the same question
twice. The result of the first call is a pattern for the second.
`Select` returns the same result for every successful choice and
`Remainder` exposes the members left over.

A step can have different endpoint sorts. Write `(sorts INPUT OUTPUT)`
in the sort position of a rewrite instance, step premise, or proof goal.
For example, `(at (sorts Coin Side) (Toss) ~> (Heads))` forms the input at
Coin and the result at Side. In a proof of this step, conversion before
the rewrite takes place at Coin and conversion after it takes place at
Side. A typed frame requires a replacement in the same sort as its hole. The
sort of the place gives values to variables of `INPUT`. `OUTPUT` uses only
variables that the rest of the rewrite has.

In an authored rewrite, each use of a formal shares its sort. Thus `x ~> x`
has one reading per sort. A collection literal at either endpoint
takes the sort of the other endpoint when that sort admits the notation.
If both endpoints are literals of the
same kind, the result also keeps the chosen constructor. For example,
given two marked constructors `Group` and `More` and the structural bag,
`{Seed} ~> {Chosen}` has
three readings. To change the constructor, write it explicitly, as in
`"Group"({"Seed"}) ~> "More"({"Chosen"})`. Separate visits to the rewrite
can still choose different carriers. Equations and explicitly homogeneous
premises require a common sort.

The MeTTa call `(gslt:compile-claims FILE THEORY LIBRARY (CLAIM ...))`
returns one group per question in source order. A unique closed reading
is a string. `(readings LIST)` gives several choices, and
`(open-readings LIST)` gives a finite part of an extensible family.
Use `(at "X -> X" (prove "^a.a" "=" "^b.b"))` to supply a sort or
`(at (sorts "X" "Y") CLAIM)` for a directional question.
`(over ("Pair(X,Y)") CLAIM)` extends the available sort arguments.
`gslt:compile-claim` offers each compiled choice separately and also
returns `gslt:pending` for an open family, even when its list is empty.
For a judgment, the compiled request carries a continuation that makes
an `answer` atom. For a contraction, the continuation observes one
successor or checks the requested endpoint. An answer alone supplies
no derivation for replay.

The following example uses the proof commands of an explicitly written
term theory.

```lisp
(result-sort A Term)
(result-sort B Term)
(result-sort C Term)
(equation Alias (at Term (A) = (B)))
(rewrite Finish (at Term (B) ~> (C)))
(prove Term (A) ~> (C))
```

The resulting `(witness ...)` can be placed at the end of the same `prove`
form to check the named directions, places, and endpoints. The root place
is `(at)`. At a set member, `(keep INDEX)` retains that member while the
rest of the path steps inside it. The set then contains the original
member alongside its replacement. An integer at the same port replaces
the member. A cut ends an address with `(cut INDEX ...)` for a bag or set,
or `(segment START LENGTH)` for a vector. Unlisted members stay in place.
A single selected member has its own port. Use `(at 0)` to consume it
or `(at (keep 0))` to retain it in a set. A singleton cut or segment is
invalid. A cut can select multiple members and retain some of them.
For example, `(at (cut (keep 0) 1))` selects two set members and leaves
the first in the remainder. An empty cut can select the declared unit.

An equation can leave a parameter to be chosen on the result side.
Its witness records the filling before the surrounding collections
are normalized. In a set, replacing `U` by `K` in `{K,U}` can give a
written endpoint `{K,K}` and the answer `{K}`. Replay can also read a
normalized endpoint by matching the context with all its untouched
members. The cut or segment specifies the hole in that context. If a
member contains an abstraction, replay selects the member before opening
its binder. A replacement inside the body can use the bound variable.
An explicit filling takes precedence over other fillings with the same
normalized result.

`(at (in TERM) PORT ...)` names the place in a written representative.
Replay checks that `TERM` has the current sort and carrier normal form,
then checks the cited firing and its declared context at that place. This
lets a witness retain grouping across an associative collection law.
`(structural TERM)` records equality of formed carrier normal forms and
leaves the number of proper steps unchanged.

A flattened set can hide the position of a member. For instance, let
`C` flatten singleton sets and let `A = B` be a declared equation.
The value `A` also represents `C{A}`. Applying the equation to one
copy of the member while keeping the other yields `C{A,B}`. A proof
records the singleton with `in` and the retained member with `keep`.
Search can then use a rewrite on `C{A,B}` even when the query
supplies only the initial `A` and the final result.

The same choice exists for a directed step if its context is permitted.
With `A ~> B` and `(context C each)`, starting at `A` can give `B` or
`C{A,B}`. In `W(A)` the hidden singleton can surround the argument,
the whole application, or both, provided the corresponding positions
allow the step. Repeating the same set constructor makes no further
difference. Two distinct set constructors can alternate indefinitely.
A finite prefix can supply a proof while the listing remains unfinished.

A unit can also hide the redex. If `Z` is the unit of `C`, a step
`Z ~> B` at the second position of `C{A,Z}` can give `C{A,B}` from `A`.
Search and replay check the permitted positions in that representative.
When two operations have different units, each can expose the unit
of the other. Even one non-flattening operation can hide repeated
applications to its own unit. Search extends these families a finite
prefix at a time.

Unit equations can give infinitely many presentations of one input.
For an exact one-step question, search can sometimes exclude every
directed rewrite before exploring those presentations. It uses the symbols
of the source, the carrier laws and both sides of unconditional
equations that bind their variables in each direction. A required rigid
constructor outside that set cannot be supplied by conversion, even
under a binder. An application can erase an argument, so the test
skips the arguments of `@apply` when inspecting a rewrite pattern.
On the equation side the test only handles applications of a local
to bound indices. Applying a function to a lambda can hide a value
that a second application reveals. This case needs a positive search.

A direct relation premise can be impossible when its only provider
is a declared empty table. An undeclared provider leaves the question
open. When judgments or local assumptions can supply answers, the
runner skips this exclusion test.

Consider a rewrite that rewrites `Delay(x)` to `Delay(y)` by first
proving `x ~> y`. Every finite proof using this rewrite needs a smaller
step proof on an input captured from the subject. If every possible
rewrite needs such a child, no finite proof exists. This argument does
not apply to a fresh input, a listed presentation, an open assumption
or a path premise. A path can succeed with zero steps.

An equation can use its other endpoint to determine a parameter.
The redex, the sort of its place and the premises fix their shared values
first. Search fills only the remaining slots. When a premise succeeds late, search revisits
earlier choices for those slots. With a specified target, search also
follows equation instances from that target. A witness records an
instance used backwards as `(symmetry TERM EDGE)`. `EDGE` takes `TERM`
to the current term and its address belongs to `TERM`.

When a higher-order equation leaves its input undetermined, search
can also propose a source for the other direction of that declaration.
It uses the surrounding binders, examples from rewrite patterns and
the caller's premises, then continues enumerating terms in scope.
It gives priority to suggestions and to positions where the head
differs from that of a known closed rewrite input.
It checks the source at the requested sort and runs the equation
from there. Only a firing back to the requested term licenses symmetry.
An unresolved equation adds no reverse copies of other declarations.

In `TwoProbes.module`, two functions both return zero at zero.
One returns two at two, the other still returns zero. The same
starting term can therefore reach both `Done1` and `Done2`.
Finding both proves both answers. A bounded search for all proofs
can still report `unfinished`.

Each round fixes the finite list of requests already waiting. Steps,
equations and paths take turns in that list. A newly opened question
joins the next round. A new answer can make an earlier request ready again.
For a single proof with a specified destination, search also follows
equations from the destination. If the two searches meet at the same typed term,
the proof uses those equations backwards. Each rewrite stays directed.
A finite witness can return while other requests keep growing. An
unfinished search reports `(proof unfinished ...)`.

For example, in `tests/tcalc/collection_conditions.module`, a fact
about the bag `{A,B}` proves the condition on `Flip(A)`, which asks
about `{B,A}`. The same call in an equation or an inference uses the
same assembled bag. Reversing a vector changes the input. Reading
`Alias(x) = Done` backwards can generate infinitely many candidates
for `x`. A fixed proof question can return as soon as its witness
checks. A listing shares work between finding and replaying witnesses
and can return checked edges with an unfinished status.

`(successors SORT SUBJECT)` reports each witnessed successor reached by
that search. Each `(successor VALUE (witness ...))` can be replayed as a
proof of the step from `SUBJECT` to `VALUE`. The final status is
`(successors complete ...)` when the search exhausts its alternatives or
`(successors unfinished ...)` when work remains. Different reported terms
can belong to the same equation class. An endpoint pair selects the input
and output sorts of this observation just as it does for `prove`.

`(outgoing SORT SUBJECT)` observes every target sort after one rewrite.
Each `(edge (prove ...))` includes the endpoint sorts and can be passed
directly to `check-proof`. For example, a coin toss can return either
side. A request restricted to successors of sort `Coin` sees neither
move, while `(outgoing "Coin" ("Toss"))` sees both moves to `Side`.
Only `(outgoing complete ...)` establishes that the list is exhaustive.
An ill-formed subject yields `refused`, including when the supplied
index differs from the constructor's result index. This differs from
a complete empty list on a well-formed subject with no outgoing step.
An interrupted formation check yields `unfinished`.

To ask what could reduce at any typed position, wrap a reduction
observation in `compatible`. For example, suppose a language describes
`Box` and the rewrite `A ~> B`, and has no rewrite for stepping inside a box.

```
(result-sort A T)
(result-sort B T)
(result-sort Box T)
(congruence Box 0 T)
(rewrite Change (at T (A) ~> (B)))
(compatible (outgoing T (Box (A))))
```

This returns an edge to `(Box (B))` under `(compatible (prove ...))`.
Ordinary `(outgoing T (Box (A)))` has no edge. Adding `(context Box 0)`
makes the edge a step of the language itself. The wrapper also accepts
`prove`, `successors`, `derivations` and `reachable`. Each segment of a
compatible path retains its reading. Pass a complete claim, including
the wrapper, to `check-proof` to replay it.

A premise still asks for the language's own step. Even if the outer
observation and a premise ask about exactly the same subject, they can
have different answers. The allowed positions are part of the table key.

`(derivations SORT SUBJECT)` keeps the distinct witnesses of a rewrite.
Each `(edge (prove ...))` is a claim for `check-proof`. Two rewrites that
produce the same answer give two witnesses. Citing that answer twice
gives four ordered choices, including using the same proof at both
positions. The same applies to the member positions of `each`, in the
carrier's canonical order. Parallel equations and alternative proofs
of a condition remain distinct. A conversion path stops before it
repeats a typed representative. A proper rewrite begins a new path.
A recursive rewrite can give infinitely many proofs of one
answer. In that case the result at a work limit is `unfinished`.

To retain proof alternatives between fixed endpoints, give both
endpoints and the relation. Each query follows the forward proof
stream and selects the requested target and sort.

```lisp
(derivations T (A) = (B))
(derivations T (A) ~> (B))
(derivations T (A) ~>* (C) (proofs 3))
```

Equality and single steps return `(edge CLAIM)`. Paths return
`(reached CLAIM)`. In each case `(check-proof CLAIM)` replays the
whole proof, including judgments used by equations. Two equations
from the same source to the same target give two proofs. An equation
followed immediately by its inverse contributes no additional path.

The optional final `(proofs N)` asks for a positive rank, with the
same bounds as a computed premise of a judgment. In particular a
two-step path is outside rank one. This can leave the family open
even when the work allowance sufficed to finish that rank. A
`(suggest ...)` can precede the rank. Search can also propose
closed arguments of the requested target for missing operands.
The original rewrites check every such proposal.

A match inside a collection can have several proofs at the same place.
In a derivation, the last component of the address records these choices
as `(choose i j ...)`. Count from zero among the options left at that
point in the pattern. Skip positions with only one option. For example,
matching two members of a three-element bag gives six addresses, even
if all members are equal. A set offers two options per distinct member,
consume and retain. Replay checks each choice against the residual
collection and checks that the pattern uses the full address.
Omitting the entire `choose` clause lets the matcher find a suitable
selection. An explicit `(choose)` with no digits is invalid. A forced
selection needs no clause.

A theory inclusion preserves the choices at the end of a context
address and at individual premise uses. A renaming can change the
order. For example, in the ordered bag `A, A, B` the second A is at
position 1. Renaming A to Z yields `B, Z, Z`. Its second copy is now
at position 2. Either Z gives the same value. The stage reader uses
the original positions to move the chosen copy. It also reorders
selection blocks when a named constructor changes argument order.
When a group is mapped into a flat carrier, a unit contributes
zero occurrences and a nested instance of that same head contributes
all its members. Each follows the choice for the original group.
For example, mapping `Outer` to `Bag` and `C` to its unit sends
`Outer(Bag(A,B),C)` to `Bag(A,B)`. Choosing just C now chooses
the empty group. Both carriers have size two.

A binary operation can acquire several possible matches when its
arguments become a collection. In a proof reading, use
`(citations (selections "Pair"))` to include the ordered argument
positions of `"Pair"`. More constructor names can follow in the same
list. This also works with `occurrences` and within `read-judgment`.
Only the requested heads produce `ordered` blocks. This observation
adds no alternatives to the source rewrite.

For instance, take the replacement of an associative and commutative
operation with a unit by a flat bag. The rewrite matching `Pair(x,y)`
can split the two occurrences of `Bag(A,B)` four ways. All four can
justify a constant answer. Transporting the specific match of
`Pair(B,A)` gives `(choose 0 1 1)`. The first operand takes B at
position one and the second takes the remaining A. Equal bag members
keep separate positions. In a set, a member contributed by both
arguments is selected and retained for the second. A vector uses
prefix lengths. See `tests/tcalc/argument_partitions.module`.

Stage transport requests these positions for operations that become
collections. It follows each argument through flattening and unit
removal, then writes the choices of the receiving declaration. An
unsupported choice image gives `(TransportPending choice-order ...)`.

A binary context can become a rewrite with a step premise when its two
arguments become a collection. Suppose a rewrite occurs inside the
first operand of `Pair(Pair(B,A),C)`. After packing into a flat bag,
the outer rewrite selects the occurrences contributed by the first
operand and leaves C for the second. Its premise cites the original
rewrite with its own local selection. At a binder the premise closes
over the domains along the route. Both choices are checked on replay.
The flat and wrapped versions of this example are exercised by
`tests/tcalc/check_argument_partitions.py`.

In a flat bag a lambda or bound variable as a pattern selects one
member. A pattern variable applied to a bound variable can select
an entire subbag, including the unit. When a selected member contains
another collection pattern, its choices follow the outer choices in
the same word. For example, selecting two members from three and
then two from two uses three digits. Regenerate saved proofs that
encoded a bare lambda or bound variable with a group selection.

A parallel rewrite can leave other members untouched in two ways. It can
return its remainder unchanged, and it can run inside a larger parallel
context. If both are available, the proof records where the boundary
was drawn. In a flat bag of `n` live members with two fixed active ports,
each untouched occurrence can be inside or outside that boundary. This
gives `2^(n-2)` addresses per ordered pair, provided the rewrite accepts
every such remainder and each port takes exactly one member. The count
concerns these addresses alone. Premise proofs can supply other choices.

For a flattened set with the same freedom to place the remainder,
a fixed sequence of single-member ports using `d >= 1` distinct
members of `n` has `4^d * 3^(n-d)` addresses. A selected member can
survive in the context, the rewrite remainder, both, or neither. An
unselected member must survive somewhere. Reusing the same member
forces retention until its last use. For example, selecting A and B
in `{A,B,X}` gives 48 addresses. Before adding products, 3 leave X
alone, 9 each leave AX or BX, and 27 leave all three. Conditions on
the remainder can exclude choices, and adding products can merge
these outcomes.

For example, one receiver and two identical sends can yield one endpoint,
two physical pairs and four derivations. To count the pairs directly in
this example, use the rewrite with its remainder at the root, or match just
the communicating pair with the rest supplied by the context.

A premise can itself return a collection. The witness then records
`(matched (choose ...) PROOF)` at the point of use. Two callers can
select different occurrences from the same proved answer. A step
premise gives its caller the checked, normalized endpoints. Writing
the child's bag in another order leaves the choice unchanged. In an
equation, an address selects from the starting side. A parameter supplied
only by the other endpoint is checked in the same assignment.

`(reachable SORT SUBJECT)` gives one path per reached pair of sort and
term, including the input with its empty path. Only the starting sort is
required. Each `(reached (prove ...))` contains a complete claim for
`check-proof`. A path can include equations and any number of rewrites,
including rewrites that change the sort. A final `(reachable unfinished ...)`
leaves the reported witnesses usable and the remaining search open.
`(reachable complete ...)` means the search exhausted its alternatives.

`(canonical SORT TERM)` checks formation and gives the term in the carrier
normal form used by proof replay. The declared equations keep their own
witnessed steps.

`(read-proof SORT SOURCE ~> TARGET WITNESS)` replays a witness and returns
`(proof-reading SOURCE TARGET READING)` on success. Its endpoints are in
carrier normal form. A collection premise's reading includes the actual
carrier used at that place, closed over the premise's scope, and either
the selected member index or the proofs in visitation order. An equality
witness can be read with `=` in place of `~>`.
`(read-proof CLAIM)` also accepts a complete claim and its witness, with an
optional `(scope (sorts SORT ...) (lam ...))` enclosing the claim. It returns
`(proof-reading CLAIM)` with its checked premise readings.

A typed rewrite or equation can require ordered premises before it produces
its result. Even an unused parameter needs a value. When a capture or
a declared constant supplies one, the compiler can discharge that
obligation directly. Otherwise it emits `(inhabited SORT)`. The proof
records `(inhabitant TERM)` in the same scope as the premise. A binder
can supply a value under its body. A proof cannot declare a new free
name by mentioning it in an intermediate term.

A parameter that only the result of a rewrite names stands for every
value of its sort. In the following theory `Next(x)` steps to each term
of sort `T`, and to a free name if the question contains it.

```text
Rewrites { Choose . x:T, w:T |- (Next x) ~> w; }
```

The compiler emits `(inhabited SORT TERM)` with the variable `w` as its
term, and the proof cites the value as `(inhabitant TERM)`. If `T` has no
values, the rewrite never fires. A claim about one step says what the step
makes, and the search compares this with the result of the rewrite first. So
a rewrite `Go ~> Wrap(w)` proves `Go ~> Wrap(Ok)` with `Ok` for `w`, refuses
`Go ~> Ok`, and asks each further premise with the value already known.
This also holds for a step inside a term or below a binder. Where the
comparison does not settle the value, the search first proposes the parts
of a requested result, then the terms of the grammar in rounds. This is so
if the rewrite puts `w` into a collection, or applies a function it asks for
to anything but a bound name, and also in a path of several steps and in a
theory with equations. The search does not claim to have tried every value
there, so the absence of a path through such a rewrite and a statement about
all successors of `Next(x)` remain undecided.

A theory map carries each remaining obligation with its sort. For example,
if a rewrite requires values of `V` and `H`, a later declaration of a
constant of sort `V` leaves only the proof for `H`. Its citation still
refers to the second premise of the source. A source proof cannot use a
constant introduced in the receiving language.

To allow only some values of a result variable, bind it in a premise.
For example, the following declarations allow both `A` and `B` as results
of `Next(x)`, and nothing else.

```text
Judgments { value() -> (T); }
Inferences { First: value((A)); Second: value((B)); }
Rewrites { Choose: if value(w) then (Next x) ~> w; }
```

All occurrences of `w` in one result share that answer. Returning
`Both(w,w)` produces the two equal pairs. Under a binder, the supplied
value keeps its original scope.

A quoted constructor label such as `"Ready"` names an operation. Its
nullary term is `("Ready")`. Search enumerates that application once.
In a sort scheme, a nullary sort code can also appear by name as
a sort argument. The declaration of `Arrow` identifies the universe
of these codes even when the language calls it something else.

At the place of a sort, `"S"` and `("S")` are the same sort, and answers
write the name. This includes the sorts inside `Arrow`, `Pi`, `Multi`,
`result` and the collection sorts, and the tag of a structural collection
or of a typed name such as `((Free "S") "x")`. The arguments of a declared
family are terms. The sorts `("At" "Z")` and `("At" ("Z"))` have a text and
a constructor as their index and stay different.

Sorts are compared by their values. A later field can have a function of
the fields before it as its sort: in
`(telescope "at" (Pi (Arrow "Nat" "Sort") (P. (Pi "Nat" (n. (Pi (@apply P n) (p. (result "T"))))))))`
the third argument of `("at" (n. ("Vector" n)) ("zero") $p)` has the sort
`("Vector" ("zero"))`. `(Arrow A B)` and `(Pi A (n. B))` with an unused `n`
stay two sorts. A function `$f` of the one is written `(n. (@apply $f n))`
at a place of the other. An argument is checked before it is used there. Each
application that is computed costs one unit of the budget, so a check that
runs out of units is `incomplete`. In a declared sort at most 4096 of them
are computed when the program is read. The sort in the tag of a collection
or of a free name is not computed: write `(HashBag "Nat")`.

```lisp
(rewrite Union
  (at Bool (Nullable (Or $p $q)) ~> $answer
    (when (step Bool (Nullable $p) $left)
          (step Bool (Nullable $q) $right)
          (step Bool (Choose $left $right) $answer))))

(equation Disclose
  (at Term (Hidden $x) = (Open)
    (when (step (sorts Reading Ticket) (Inspect $x) (Pass)))))
```

The source and all the premises share one assignment. A premise can
also solve an unknown on its input side. For example, the following
inference asks for an intermediate node that occurs only in the two calls.

```lisp
(rewrite PathStep
  (at Prop (Path $x $z) ~> (Yes)
    (when (step Prop (Edge $x $y) (Yes))
          (step Prop (Path $y $z) (Yes)))))
```

Given edges from A to B and B to C and an inference turning an edge into a
path, the question `Path(A,C)` admits the assignment `$y = B`. The two
child proofs each record B. Choosing a different node in the second
proof fails replay. A literal free object such as `((Free Node) "y")`
remains rigid. An unknown introduced outside a binder cannot acquire
that binder as a dependency.

`check_premised_gslt.py` proves and replays paths of one, two and three
edges and a path around a cycle. The intermediate node of the two-edge
path occurs only in its premises. Replay refuses a proof whose two
children disagree on that node, one citing another edge and one ending
at another node.

The interpreter first unifies a request with declared inference sources.
A result or a later premise may suggest an argument. For instance,
both `λx. Wrap(x)` and `λx. Wrap(a)` can send `a` to `Wrap(a)`.
If choices remain open the request gets another turn with a longer
prefix of the term enumeration. Each constructor takes argument tuples
in diagonal order. A collection or application takes an additional
coordinate for arity. Abstraction binds indices and the remaining
indices refer to the caller's names. A name local to the premise is
unavailable as a new argument of its caller.

At a typed inference parameter the earlier arguments instantiate the
next domain. For instance, after choosing `B` in the telescope
`(x : Point) (t : Tagged x)`, the second argument has type `Tagged B`.
The generator can skip `Tag(A)` before building it. The skipped rank
keeps its address and can still supply an operand at another type.
A function can abstract over incoming names. Its use in that scope
remains available even when the expected result is a data value.

The interpreter checks unresolved dependencies when their missing
arguments become available. A closed cycle with no possible starting
inference cannot supply a finite proof. A miss at a finite prefix of an open family reports
`unfinished`. Replay checks the actual endpoints of the children
without running the input search again.

A proof query can supply candidate values just as a judgment query can.
For example, `(prove T (Query) ~> (Got (A)) (suggest (B) (A)))` tries
the two closed values for each unresolved input parameter. Repeated
uses of a parameter share its value. Every chosen instance still needs
a derivation. The witness contains only the ordinary proof and can be
checked without the suggestions. Exhausting a list of suggestions does
not settle a question with other possible inputs.

In `Disclose`, a checked instance from `Hidden` to `Open` supplies the
inverse equality by symmetry. A proof of `Inspect(x) ~> Pass` can also
determine `x` during a direct reverse use of the equation.
The interpreter grows the requested step relation from
completed derivations. Subsequent premises can try every supported answer
with the caller's bindings restored between alternatives. A premise witness
cites one authored rewrite, with its own premises, at its declared place.
The enclosing `prove` query may also use conversion around the step it
observes. Calls under binders retain the types of their opened names.
Their witnesses close over those names and replay at the caller's scope.

The profile selects how a child call presents its input and result.
The compiled transforms stay the same.

* `--profile internal=presentation` is the default. The child supplies
  the written step directly.
* `--profile internal=equational` permits conversions before and after
  the child's one rewrite.
  Its witness records every conversion used. A relation query can use
  equivalent presentations of the fields of a returned tuple. A
  `presented-fact` contains the original fact followed by an equality
  proof for each field in order, at the declared sort. Freshness
  still checks the names as given.
* `--profile internal=presented` takes an explicit finite list of
  alternatives. A step premise selects a presentation of its input,
  takes one rewrite, then selects a presentation of the result. A
  relation receives the original request. Each returned field has
  its own choices. The outer rewrite still sees the original subject.

```lisp
(presentations same
  (show "Term" ("A") ("E") ("B"))
  (show "Term" ("C") ("D"))
  (scope (sorts "Term") (x. (show "Term" ("Up" x) ("Down" x)))))
```

With the rewrite `B ~> C`, this listing lets a premise ask for
`A ~> D`. Its citation is `(listed (positions 1 0) CHILD)`, where
`CHILD` proves `B ~> C`. The two indices count from zero. For a tuple,
there is one index per field. Replay checks the child and every index.
Matching cases concatenate in order, keeping repeated alternatives.
An explicit case with no alternatives rules out that input. For an
unlisted input, `same` returns the input once and `empty` gives no choice.
Listings are directed, with no implied equality or chaining.

For example, given `A = B` and `B ~> C`, the equational reading
can discharge a child request for `A ~> C`. The two edges appear in
the child's witness. Neither an equation alone nor two rewrites
can discharge a step premise. See `tests/tcalc/internal_conversion.module`
and `tests/tcalc/check_internal_conversion.py`.

All three readings share one equation theory. A condition of an
equation may use an earlier proof of equality. For example, given
`A = B` and `B ~> C`, the condition `A ~> C` justifies a new equation.
Its witness includes the change from `A` to `B` and the rewrite to `C`.
The outer reading still controls the premises of an ordinary rewrite.
A proof used in both places is checked in each applicable reading.

The meaning is the least fixed point. Imagine starting with identity,
adding all equations justified so far, closing under contexts, symmetry
and transitivity, and repeating. The interpreter asks for the needed
instances and revisits a request when new evidence arrives. Declaration
order is immaterial. If two conditions depend solely on each other,
neither supplies a proof. In the `Recursion` example, `P = Base` needs
`Q ~> End` and `Q = Base` needs `P ~> End`. The rewrite `Base ~> End`
alone leaves both equations unproved. Adding `P ~> End` in `Grounded`
establishes both. A search interrupted before completion reports
`unfinished`.

A premise `(path SORT INPUT OUTPUT)` asks for a finite path of directed
steps and declared equations. Its reflexive answer has an empty witness.
Write `(sorts SOURCE TARGET)` when the endpoints have different sorts.
Path and step premises use the same table of directed steps and equations,
and the checker reads each path segment at its stated intermediate sort.

A premise can introduce local names with
`(scope (sorts SORT ...) (x. ... PREMISE))`. Each sort gets one binder.
The source spelling `scopedStep([SORT, ...], TYPE, INPUT, OUTPUT)` uses
the same scope. An authored step on a captured body uses its capture scope.
The source spellings `INPUT ~>* OUTPUT` and
`scopedPath([SORT, ...], TYPE, INPUT, OUTPUT)` denote reachability.
`scopedPath([SORT, ...], [SOURCE, TARGET], INPUT, OUTPUT)` states both
endpoint sorts. An authored inference can ask for reachability with
`[TYPE] INPUT ~>* OUTPUT` or `[SOURCE, TARGET] INPUT ~>* OUTPUT`.

`(each (HashBag T) $items (x. PREMISE))` checks the premise with `x`
bound to each member. The carrier may also be `(HashSet T)` or `(Vec T)`.
Each member starts from the same assignment. Its proof stays in the
ordered `(each-proof ...)` witness and its new bindings stay local.
`(each (HashBag T) $items (x. (when PREMISE ...)))` asks several things
about each member. A value that one premise finds is known to the ones
after it, and the evidence of a member is `(premises PROOF ...)`.
The source spelling is `forAll(items, x, PREMISE)`. A name that stands
only in the premise of one such test has a value for each member. A name
that also stands in a side of the rewrite or in another premise has one
value for all members. For example, `forAll(xs, x, x ~> y)` lets each
member step to a term of its own. If the result of the rewrite contains `y`
too, all members step to the same term. A declaration of `y` changes
neither reading, and both hold under binders. If nothing but the members
could supply a common value, the compiled rewrite asks for one before it
tests them. A search that finds none then ends as unfinished, because it
cannot have tried every value. A name that stands only in the test
`n # x` of each member has a value for each member too, and the compiled
test of the member asks for it.

`(fresh T NAME TERM)` checks whether `TERM` is independent of `NAME`.
A name may be a `((Free S) NAME)` value or a variable in the current
scope. Opened variables are distinguished by their binders, so a second
binder with the same spelling cannot cause a clash. To fix a free name in
the declaration, write `(literal-name NAME)`. The source notation is
`name # term`. Replay checks freshness after instantiation.

A module can write `n # "Pair"(x, y)` where nothing else in the rewrite uses
`y`. The premise then says that `n` is absent from `x` and from some
value of `y`. Names can be changed, so a sort with any value has one
without `n`. The compiled test therefore reads the pair with an arbitrary
new name in place of `y`, and a last premise asks for a value of its
sort. On the left of `#`, a name that is neither declared nor used
elsewhere in the rewrite is the free name with that spelling. The name of a
binder around a variable of the term takes this binder away from the
variable. So the rewrite `Drop: if x # f then "Lam"(^x."Two"(f, x)) ~> "One"(^x.f);`
only applies if `f` does not contain `x`. Any other name there ranges
over the names of its sort. If nothing else supplies its value, a premise
in front of the test asks for one.

A name that stands below binders is a function of them. Premises give it
places as well as the sides: the answer of a step on a body stands below
the binders of that body, and so do the names in a test of the members of
a body. The place with the fewest binders decides on which of them the
name depends, without those that a freshness test takes away. For
example, the premise `p ~> q` of `"Lam"(^x.p) ~> "Lam"(^x.q)` can lead to
a `q` that contains `x`. With `x # q` as a second premise it cannot. The
rest of a collection is such a name too: the members of `rest` in
`"New"(^k."New"(^l."Par"({...rest})))` can use `k` and `l`, and with
`l # rest` only `k`. At the other places the binders with the same names
supply the arguments, and a field without a name for its binder takes the
one at the same distance from the root of the rewrite. If they do not supply
every argument, the rewrite is refused. A name with a value for each member
of a body cannot leave out a binder of that body. The formal definition in
Lean reads such a rewrite; the compiler refuses it.

In a premise about a body the name of a binder means that binder. So the
rewrite `Go: if p ~> "Var"(w) then "Lam"(^w.p) ~> "Ok"();` asks for a
step to the variable of the body itself. A name that the rewrite declares is
always the parameter, and outside of the binder `w` is another name.

`(subst ^x.p a)` is `p` with `a` for `x`, and the name `x` tells which
argument of `p` that is. So the result
`"Two"(^a.^b.(subst (subst ^y.^x.p a) b))` of `"Two"(^x.^y.p)` exchanges
the two arguments of `p`. A freshness test cannot take away a binder that
gets a value in this way.

The premises of a rewrite in a module hold together, so the order in which
they are written has no meaning. The compiler puts each premise after
those that supply the values it reads, and it starts a step from a known
term if there is one. Premises that do not depend on each other keep
their written order. A witness lists the proofs in the compiled order.

A rewrite of a module can use a name without declaring it. The name takes
its sort from the field of a constructor or the argument of a call where
it stands, in a side or in a premise. The end of a step and the whole
subject of a freshness test give no sort. If only ends of steps contain
the name, as `s` in `forAll(cs, c, c ~> s)`, the rewrite has a reading at
each sort. A name that is a whole side of a rewrite and stands in no such
step takes the sort of the other side. If both sides are such names, the
rewrite has a reading at each sort. An equation `x = x` has one at each
sort too, while `x = y` needs a declaration or a position that gives a
sort. A collection that only the tests of its members contain needs a
declaration as well, because it could be a bag, a set or a vector. The
rest of a collection can stand in one side of an equation, as in
`"Zero"() = "Sum"({"Zero"(), ...us})`. The result of a rewrite cannot
name a rest that nothing else supplies.

For a fixed telescope such as `^[x,y].body:[Key -> Key -> Expr]`,
the binder names belong to the two successive arrows. For a variadic
telescope `^[xs].body:[Key* -> Expr]`, each use gives the arity.
An empty group `^[].Nil` emits `(@bind 0 ("Nil"))`. A named group
`^[u,v].(Pair u v)` emits `(@bind 2 (u. (v. ("Pair" u v))))`.
The arity separates the group from any further binders in its body.
The checker reads every binder at the declared domain.

A relation table supplies the typed tuples for a named premise.
Each field uses the assignment from the previous fields. A function
returned in one field can be applied to different arguments in the
next. The checker reads those arguments in the order written, including
under nested binders and inside a quantified premise.

```lisp
(relation-table Body (sorts Const Args Proc) (tuple (First) (Empty) (Done)))
(rewrite Call
  (at Proc (Invoke $key $args) ~> $body
    (when (relation Body (sorts Const Args Proc) $key $args $body))))
```

The premise matches an entire tuple. Its witness cites the supplied tuple,
which replay checks against the table of that name and signature. A
declared empty table has no answers. An unavailable table leaves the
matching request open. From a GSLT module, `gslt:transform-relation-table`
reads the supplied tuples in the source language at their stated sorts.

A provider may use a function whose result sort mentions its argument.
For example, given a type family `TagValue` and a constructor `Tag` with
`Tag n` of sort `TagValue n`, the following row supplies a function.

```lisp
(relation-table "q" (sorts (Pi "Nat" (i. ("TagValue" i))))
  (tuple (z. ("Tag" z))))
```

The signature must be closed with respect to the caller. It can bind
its own indices. Renaming `i` leaves the key unchanged. Referring to an
outer argument instead of an inner one can change it. This scope check
applies even to an empty table and to the endpoints of a `relation-step`.
The checker verifies every supplied value at its declared sort.
An empty table by itself gives no evidence that the sort has an element.

A relation witness identifies its tuple. Two approvals supplying the
same tuple can therefore justify the same witness. To make approvals
independently revocable, include the approval identifier as a field.
Replay against a revised table then rejects the withdrawn identifier
even if another approval still proves the same result. Likewise, use
one shared variable for a time or context that must be common to
multiple premises.

`(collection-members NAME (sorts (HashSet T) T))` interprets a relation as
persistent membership in its supplied collection. Bags and vectors use
their corresponding collection sorts. The witness cites the member's
zero-based position in the canonical value, which replay reads again at
the call. Repeated premises may cite the same member.

A relation can also read a typed Transform step.

```lisp
(relation-step FreshAtom (sorts World Name)
  (from PoolRequest FreshAt 0) (to Name 1))
```

This example reads the world at port zero as `(FreshAt WORLD)` and puts
the name returned by the step at port one. Each endpoint either packs its
ports with a constructor or reads a single port directly. Together the
endpoints name each relation port once at its declared sort. The premise
cites the checked step. Replay checks its instantiated request and
projects the response into the same ports.

Ordinary outcome exploration uses representatives of complete equation
classes. An open class leaves the observation unfinished. The single
unary cancellation written `(equation NAME (F (G $x)) = $x)` also has a
normal-form reading for value exploration when all rewrites are
unconditional and `F` is opaque to the operational rewrites and frames.
A premise can distinguish representatives. For example, a relation
may contain `F(G(a))` alone. In that case the search from `a` needs
the inverse equation to use the relation. Exploration follows explicit
equation steps and can remain unfinished. Proof queries name the
equation in either case.

Where that normal-form reading applies, a `prove` question between two terms
uses the equation in the direction in which it cancels only. If there is a
proof, there is one that first cancels all that can be cancelled. Each term has
finitely many forms on the way, so a step or an equality that does not hold is
refused. In the other direction `$x = F(G $x)` would give ever more spellings.
`derivations` uses both directions.

Inferences with premises can be interpreted directly.

```lisp
(mode unbox (in $box) (out $value))
(mode under (in $binder) (out $binder))
(infer unbox --- (unbox (Box $value) $value))
(infer under-box
  (fresh $x (unbox (Box ($body $x)) ($reply $x)))
  --- (under (x. ($body x)) (x. ($reply x))))
(query under (z. (Pair z A)))
```

In a judgment `($body $x)` applies the function `$body` to `$x`. It is short
for `(@apply $body $x)`, and `(f $x)` applies the symbol `f`. A tuple has its
first part in parentheses where that part would otherwise be applied, so
`(($x) $y)` is a pair of unknowns and `((f) $y)` a pair that begins with `f`.
A number, a string or an expression can stand first as it is. The spelling
`(@tuple $x $y)` says the same. It is needed for a pair that begins with a
literal symbol, `(@tuple true $y)`, since `(true)` is a tuple itself. A comma
is a symbol like any other, so `(, $x $y)` differs from the pair.

`cetta --lang tcalc FILE` prints answers and their ordered parent evidence.
`with` extends a premise's assumption context, and `reset` removes the
specified families for that call. A declared computed judgment can also
have a local assumption family. Declare `(family Example (prove))` to
assume an exact proof goal. Within `(with (Example SORT LEFT = RIGHT) ...)`,
an exact equality premise can cite that hypothesis. Its sorts and local
names are checked as part of the derivation. Use `(fresh ($x SORT) PREMISE ...)`
to give a fresh name its sort. The sort can be a function sort such as
`(Arrow A B)` or can depend on earlier names in scope. Computed judgments
and replay use that declaration when checking applications of the name. The sequent records it as
`(binding NAME SORT)`. It stays in scope across resets of assumption families.

Write an inference's outer parameters after its label. Each sort can refer to
earlier parameters, as in `(($n Nat) ($v (Tagged $n)))`. The interpreter
checks the resolved values before sharing the answer and on replay.
The short form `($x $y)` declares parameters without sort annotations.
An undeclared unknown belongs to the common scope of its occurrences.

```lisp
(native-binder lam)
(telescope A (result Point))
(mode copy (in $x $y) (sorts Point Point))
(family Equal copy)
(mode uniform (in))
(mode capture (in))
(infer Uniform (($f (Arrow Point Point)))
  (fresh ($v Point) (with (Equal $v ($f $v)) (copy $v $v)))
  --- (uniform))
(infer Capture (($x Point))
  (fresh ($v Point) (with (Equal $v $x) (copy $v $v)))
  --- (capture))
(derive (uniform) (suggest (x. x)))
(derive (capture) (suggest A (x. x)))
```

The identity function takes the new name as an argument. The second
inference would have to assign that name to a parameter declared before
the name was introduced. Only the first query returns a proof.

The premise `(= LEFT RIGHT)` solves an
equation in the current inference frame. Earlier premises can supply either
operand. A `mode` may end with `(sorts SORT ...)`,
giving one formation sort for each input and then each output. `query`
checks these sorts on its inputs and reports only formed answers. An
optional `(out OUTPUT ...)` asks for a particular formed answer. The places
of a mode without sorts take every term, also one that is not formed, and
say nothing about the sorts of the names in it.
For dependent ports, `(telescope TYPE)` supplies the `Pi` fields in the
judgment's order. The `(in ...)` and `(out ...)` lists give their zero-based
positions. The reader can check a supplied port as soon as the terms its sort
depends on are available. For example, an authored judgment can use
`view[n : Nat] -> [value : TagValue n];`. A derivation with sorted or dependent modes
checks the cited sequents and their hypotheses before returning an answer,
replaying the derivation, or committing an admission.
`(derive J INPUT ... (out OUTPUT ...))` also writes a rooted
`(derivation ...)` for each returned answer. A derivation lists the selected
inference sites, sequents, local hypotheses and ordered citations.
For a telescope, the sequent and its local hypotheses each record one
`(arguments ...)` tuple in declaration order. The receiving mode splits the
tuple according to its own input and output positions.
An ordinary sorted mode may also use zero-based input and output positions.
In this case the sorts still follow the input and output lists. Its
sequent records one tuple in declaration order, like a telescope.

A mode may end with `(first)`. A question about this judgment then ends with
its first answer, and the inferences are tried in the order in which they are
written. A proof that needed another answer is left `undecided`, not `refused`.

```lisp
(mode colour (in) (out 0) (sorts "Colour") (first))
(mode likes (in 0) (out) (sorts "Colour"))
(infer Red --- (colour ("Red")))
(infer Blue --- (colour ("Blue")))
(infer Likes (($c "Colour")) (colour $c) --- (likes $c))
(query colour)          ; one answer, ("Red")
(query likes ("Red"))   ; answered
(query likes ("Blue"))  ; undecided, and answered without (first)
```

With `(budget N (again M))` a question that ends undecided is searched once more,
from its beginning and for every answer, with at most `M` of the units that are
left. Then `(first)` only says what is looked at first: what it hides is found,
and what has no proof is refused. If `M` units are not enough, the question stays
undecided, with the answers of both searches. The question itself has one answer
also then, if its own mode says so.

```lisp
(budget 100000 (again 1000))
(query likes ("Blue"))   ; answered
(query likes ("Green"))  ; refused
```

An inference that never ends keeps the later ones from their turn. In
`(first (NAME UNITS) ...)` an inference has an allowance. When so many units of
the budget have been used since it began, it is laid aside and the next
inference is tried. What is laid aside goes on beside the others with half of
the units, and alone when the others have ended without an answer. So an
allowance says which work comes first. Where the others open new questions
without end, little of this half is left for each part. So the outermost question
with something laid aside is also tried as if no inference had an allowance, each
time with twice the units, and all tries together have a quarter of the units.
This question takes at most a constant factor more than the better one of the
two ways alone. Some questions cannot be tried so and have only their turns,
above all one that has an answer and can get further ones from itself, by way of
others. With a budget that is large enough the verdict is the same for every
number. The search for a judgment that has to be absent is not laid aside. Until
it ends, no other inference has a turn, whatever the allowance says.

```lisp
(mode even (in $n) (first (Above 100)))
(infer Above (even ("S" ("S" $n))) --- (even $n))
(infer Below (even $n) --- (even ("S" ("S" $n))))
(infer Zero --- (even ("Z")))
(query even ("S" ("S" ("Z"))))  ; answered, and incomplete without (Above 100)
```

A question without unknowns is answered depth first, one premise after the
other, as long as matching is enough for its inferences. A question that comes
back to one that is still open has no answer from there, and the two end
together. The work goes over to a queue, where all questions and inferences take
turns, when questions that ask each other have answers that lead to further ones,
or need an absence, when an unknown is left, when an inference has used an eighth
of its allowance, and when a question has used more than its share while other
work waits. What has been answered until then is kept.
So two judgments can ask each other, and an inference that does not end keeps no
other question from its turn. The answers, the verdicts and every number that a
program can read are the same in both ways, except behind a mode with `(first)`.
If one inference has several answers there, each way takes the one that it finds
first, and a question that needs another one is `undecided`. The units that are
used differ, too: with a budget or an allowance that is just enough, one way can
end `incomplete`, or go on to the next inference, where the other has its answer.
With `CETTA_CHECK=tcalc.shortcuts=reference` every question goes through the
queue, and finds out by itself what it needs to know of the inferences.

A computed judgment can have answers without end, for example when it is a
premise of one of its own steps, or when an equation gives each term ever more
spellings. In each of its turns the search for it goes on, and then gives what it
has found. So every answer comes with a large enough budget. No order is promised,
and further proofs of a known answer can come before a new one.

The full forms `(query (J ARG ...))` and `(derive (J ARG ...))` always
take the arguments in declaration order. The selected mode determines
which ports to use for search and which to check on return. For example,
given a declared equality `eq(left, right, type)`, the same
`(derive (eq E F A))` works with inputs `(0 1)` or `(1 0)` and output
`(2)`. A mode can still leave an internal premise unresolved.

A premise may need a value that the conclusion leaves open, such as
the intermediate vertex of a path. The solver can [ask with a variable](#unknowns-in-a-question)
or, for a fully specified typed goal, enumerate terms from the signature.
Both halves of a path must use the same vertex. The proof records that choice.

In an inference head or a premise reply, a collection pattern offers
the same member choices as a rewrite. A bag consumes occurrences, a
set can retain a selected member in the remainder, and a vector uses
the written order. For example, matching two variables against a bag
containing `A` and `B` offers both assignments. Each branch records
its bindings. Replay checks them against the original call. A computed
proof keeps the written representative used by its occurrence addresses.

An ordinary inference can retain the grouping that determined its
arguments. When a later inference cites that inference it receives the
assembled value under the declared collection laws. For example, a
proof of `ok(Bag(B,Unit))` can supply `ok(B)` if the algebra removes
the unit and collapses singletons. The proof still cites both parents
in their original order. Supplying the inferred arguments explicitly
gives the same comparison at a closed input.

A premise compares values as well, when it puts a collection together from
what was found. With `$x` found as `b`, the test `(/= (set $x a) (set a $x))`
fails, `(read (kept (set $x a)))` finds the atom `(kept (set b a))`, and
`(each $m (Group $x $y) ...)` asks nothing about a member that is the unit of
`Group`. The same holds for the sides of an equation, for the terms that the
signature or a suggestion proposes, for the reply of a provider and for the
premises of a command. If a collection still has an unknown, it is matched
with all choices of its members, as in an inference head.

An inference holds for every value of its unknowns, for `f` as well as for
`(x. (@apply f x))`. For an unknown that is found applied the search takes the
longer form, as a transform of the space does. Few inferences can tell the two
apart. One that also needs the unknown alone, such as

```lisp
(infer ok (short $f) --- (ok (All (x. (@apply $f x)))))
```

may hold for the shorter form only. Where nothing is found with the longer
one, a question about `ok` is therefore `undecided` and not `refused`, and so
is a premise `(absent (ok ...))`. A derivation says which function the
inference is about: `(instance N ("f" VALUE))`.

`(derive (J ARG ...) (suggest TERM ...))` tries the given closed terms
first. A typed question can continue beyond the hints. A declared
parameter can be chosen before a guard checks its value, or when the
call must invert a function applied to a constant. Each branch retains
its own bindings, even when the query pauses between two proposals.

Suggestions are closed terms. A quoted string such as `"@0"` remains
data. For a request with incoming names, a closed abstraction can also
be applied to those names in increasing order. For example, with
`@1` and `@4` visible, `(x. (y. x))` proposes `@1`. No intervening
name is passed. The ordinary inferences have to prove every premise. A
miss after trying only a finite supply leaves the query undecided.
Running out of work while enumerating terms yields `incomplete`.
Suggestions never supply evidence of absence or authorize a write.

A judgment premise `[T] u /= v` compares the structure of the two resolved
values at sort `T`. It compiles to `(check (apart U V))`. The two sides
can be structurally distinct even if a declared equation relates them.
Binder labels do not affect the comparison. A missing operand can be
supplied by the term enumeration or by a suggestion.

`(form-judgment (J ARG ...))` checks the argument formation alone and
returns the formed judgment for use at another stage.
`(read-judgment DERIVATION)` checks it against the program's declarations
and reports the checked conclusion. The checker matches each positive
inference with its cited children and replays computed claims. An absence
premise requires a completed search in the given context. This search has the
settings of a question, so it has a second one with `(budget N (again M))`.
`(read-judgment DERIVATION (conclusion (J ARG ...)))` also requires the
exact requested conclusion. This checks every port, including the ones
inferred by the producer. A checked child can supply a missing argument
in the caller's scope. For instance, a transitivity proof can recover the
middle term from the first citation. The checker still requires both
premises, their contexts and their order to agree with the inference.

A step cites the atoms that it reads by their numbers, `(reads N ...)` in the
order of its `read` premises. The atoms of the program are counted from one as
they are written, and each atom that a command makes has the next number. An
atom keeps its number while others come and go, and no number is given twice.
So a derivation that was written before a command says the same after it, and is
invalid from then on if the command took one of its atoms. In a set that is
written with an atom twice, both numbers stand for it until it is taken.

Use `(derive (J ARG ...) (shared))` to share repeated terms in a receipt.
The same suffix follows an input query or a list of suggestions. The
answer names the root position of the following derivation. Its leading
`(terms ...)` table gives consecutive one-based positions to integers,
strings, `(name N)`, `(bound N)`, `(lam BODY)` and `(app "HEAD" ARG ...)`.
Each child position points strictly backwards. Operand positions in the
sequents, contexts and instance bindings refer to this table. Parent
positions still address the proof nodes in order, including repeated uses.
The ordinary reader checks either spelling. The members of a set or a bag can
be written in any order, since a step agrees with its premises on values. The
proof of a computed step counts the members as its own claim writes them, and
where a rewrite takes a part of a collection, the conclusion of the step shows
which part this is. For a shared receipt it prints
the checked root with a local term table that also supplies the positions
in any requested instance and premise observations.

A derivation can list its contexts too. The list `(contexts ENTRY ...)`
stands before the first step, behind the table of terms if there is one.
Its entries are numbered from one. The entry `(context OUTER ASSUMPTION
...)` is the context with the number `OUTER`, an earlier entry, followed by
these assumptions. Zero is the empty context and has no entry. A sequent
then has a number in the place of its context:

```text
(derivation
  (terms "T" "all" (name 0) (name 1) (bound 0) (lam 5) (app "@tuple" 2 6) (lam 7) (app "@tuple" 2 8))
  (contexts (context 0 (hypothesis 0 0 (arguments 3)) (binding 3 1))
            (context 1 (hypothesis 0 0 (arguments 4)) (binding 4 1)))
  (assumption (sequent 0 (arguments 4) 2) 3)
  (inference (sequent 0 (arguments 7) 1) 0 (fresh 1 1) (parents 1) (reads) (members))
  (inference (sequent 0 (arguments 9) 0) 0 (fresh 0 1) (parents 2) (reads) (members)))
```

An assumption step counts all assumptions of its context from the outside,
so the third one of context 2 is about `(name 1)`. A context remains a set.
An entry adds at least one assumption and is cited by a step or by a later
entry. It binds a name once, and no name that its outer context mentions.
A step can also write its context out as before. With the list a text grows
by what each step adds, and the formation of an assumption is checked once
for all steps below it.

A step can assume less than the premise that cites it, since what is
derived from some assumptions is derived from more. So it can have the
least context that it needs, and premises with different contexts can cite
it. In the example the second step uses nothing of context 1 and can stand
in context 0. It can assume nothing else: each of its assumptions is one
that the inference makes, or one that the conclusion has and that no
`reset` takes away. If it uses a name that the premise binds, it has the
binding too. Whatever an inference assumes has to be formed, also where no
step uses it. A step that rests on an inference with `absent` or `empty`
has the whole context of its premise, and so has a premise of a computed
claim. The last step has exactly the context of the question.

A name has one sort in all steps that share it. Its binding in the context
says which one. Without a binding the statements say it, by the place of the
name in a judgment, in a declared constructor or in the value of a variable
of the inference. A name comes from outside of each binder that it stands
below, so none fits a place whose sort mentions what is bound there. A step
hands on to the steps that cite it what it and its premises say of the names
of its statement and of its context. What is said of a name ends at the
inference that opens it, so another branch can use the same number for a
name of another sort. A statement about a name whose sort is not known yet
waits for a step that says it, and a derivation in which one still waits at
the end is undecided. What an inference asks to be absent and what it
assumes for that are statements of its step like the others. An absent
question has no answer, so its outputs are patterns, and an input whose sort
depends on an output is not checked.

By a theorem an inference keeps the sorts if its text is formed for all values
of its unknowns, all fields, places of judgments and unknowns are terms or
functions of terms with declared sorts, the names that it opens stand for terms,
no function sort is an element of a sort, equal terms are written alike, no sort
of an input depends on an output, and its premises are judgments, `absent`,
`check` and `empty`. The steps of all other inferences are checked one by one,
and so is what a question, a proof text, a lemma or a session says.
`tcalc_main --plans FILE` writes for each inference and each question of a
program `(sorts kept)` or `(sorts checked)`. With
`CETTA_CHECK=tcalc.shortcuts=checked` every step is checked.

The same table can carry a whole rewrite proof or just its witness.
`(check-proof (shared (terms ...) ROOT))` checks the claim at `ROOT`.
`(prove SORT LEFT ~> RIGHT (shared (terms ...) ROOT))` pins the endpoints
independently and uses the witness at `ROOT`. Both forms also work with
`read-proof`. A named application `(app "Pair" 1 2)` uses the symbol
`Pair` and two earlier entries. In `(app "@tuple" 1 2)` both entries form
the tuple, including its head. For example, `(app "at")` is the symbol
`at` and a singleton tuple containing that symbol gives the path `(at)`.
The closed root must use every entry. Bound indices are checked at their
uses and the checker preserves repeated premise positions.

An ordinary judgment can accept `A` and `(A)` as spellings of the same
constant. A proof of a specific rewrite records the exact operands,
including singleton applications. Two rewrite requests can therefore
use the same judgment while requiring different proof endpoints.

It can also recover a local assumption from a unique fact of its family.
When the choice matters, the inference site can carry a substitution,
for example `(instance 4 ("x" ("Right")) ("y" ("Left")))`. Replay checks
the values in the incoming scope before matching the conclusion. The
order of a set of assumptions does not choose the substitution.
A quoted head always calls a declared judgment, in a premise, in a
question and in the conclusion of an inference or a derivation.
For example, `("empty" $xs)` calls the judgment named `empty` while
`(empty (F))` checks the assumption family `F`. A program may also
declare a judgment `prove`. Then `(prove SORT LEFT = RIGHT)` remains the
computation, and `("prove" $x $y)` or `(prove $x $y)` is the judgment.
An open question supplies its own context. For example, the following
inference can cite a local assumption about the declared name.

```text
(mode nat (in 0) (telescope (Pi Nat (v. (result Claim)))))
(mode ok (in 0) (telescope (Pi Nat (v. (result Claim)))))
(family local nat)
(infer FromNat (nat $x) --- (ok $x))
(derive-sequent (context (binding @0 Nat) (given (local @0))) (ok @0))
```

List bindings in dependency order. A gap between `@0` and `@3` leaves
`@1` and `@2` unavailable. The context belongs to just this question.
`(form-sequent CONTEXT JUDGMENT)` checks formation without searching.
`(form-term CONTEXT SORT TERM)` checks one argument, even when its
parameter goes unused. An open search accepts the same suggestions
and shared output as `derive`.

`(read-sequent CONTEXT DERIVATION)` checks an open proof. Append
`(conclusion JUDGMENT)` to check a particular conclusion as well. A
witness with dependent binders closes its sort telescope and its proof
over the same names.

A later premise can determine the sort of a name needed earlier in a
inference. When two answers impose different sorts on a shared name, the
table passes both alternatives to the caller. The enclosing inference
checks the combined assignment. A request for derivations retains
the distinct root inferences, including repeated uses of one child.

To inspect the choices inside a proof, use `(proofs N)` after a full
judgment and any suggestions, before `(shared)`. For example,

```
(mode letter (in $v))
(mode word (in $v))
(infer First --- (letter A))
(infer Second --- (letter A))
(infer Repeat (letter $x) (letter $x) --- (word $x))
(derive (word A) (proofs 2))
```

The two occurrences choose independently. The four checked proofs cite
First twice, First and Second in either order, or Second twice. Equal
choices in the same layer can share their proof node. An open sequent
accepts the same option. Rank N bounds the height of the inference tree
and the number of grammar positions offered per missing operand. A leaf
has height one. Explicit suggestions are additional. In a computed premise
the same rank bounds the number of proper steps, the length of each
conversion between them, and the height of nested inference applications.
An inference contributes one level above its deepest premise. For example, a
leaf and a recursive inference with two uses of the same request give one,
two and five proofs at heights one, two and three. The count is independent
of when each request runs or pauses.
Ordinary inline proof checks can stop after finding a witness. An explicit
rank asks for all choices within those bounds, subject to the work available.

The rank applies during search in both directions. Consider

```
(mode visit (in $x))
(infer Next (visit (S $x)) --- (visit $x))
(infer Done --- (visit (S Z)))
(derive (visit Z) (proofs 2))
```

Even though the requests `Z`, `(S Z)`, `(S (S Z))` and so on continue
forever, the second request already gives the child of a two-level proof.
Conversely an inference can keep giving larger answers to one question. At height
two only a leaf can serve as a child. If a shorter route to a shared question
or a shorter proof of a shared answer appears later, the waiting parent
can use it. A negative premise still needs an exhaustive check.

The `proofs` summary distinguishes a saturated family (`complete`), a
finite prefix with possible further proofs (`pending`) and a work cut
(`incomplete`). A recursive inference can add a proof at every height even
when its only answer is known. A prefix with no proofs leaves the
question open unless search established absence. A `derive` without
`(proofs N)` lists the derivations that it has found. If a limit ended its run
before the search was done, there can be more of them, and a line behind
`(queried J answered)` names the limit: `(limit units)` when the budget is used
up, and otherwise one of the limits below. No line tells of an inference that
was left undecided, nor of what would follow from another answer of a mode with
`(first)`. With `(proofs N)` the summary says `pending` for the first, and the
second is found.

Use `(lemma NAME (context ENTRY ...) DERIVATION)` to retain an open proof.
The interpreter checks the body once when it loads the judgments. A premise
`(by NAME (arguments TERM ...) JUDGMENT)` applies that proof to its typed
object arguments and asks for its hypotheses at those arguments. Evidence
keeps the application and its ordered premise citations. Lemma bodies can
use positive scoped calls and equality proofs from unconditional laws,
and the free names that their own sequent has.
Store reads, absence, and other effect-sensitive checks can be declared as
hypotheses and established when the lemma is used. What rests on `absent` or
`empty` is right in its own context only, so a call is `undecided` where it
would have to establish a hypothesis that the body uses below a `with` or a
`fresh`. A parameter without a body can use all its hypotheses there.
A proof parameter is written
`(parameter NAME CAPTURES (context ENTRY ...) JUDGMENT)`. Its context
declares the typed names and the hypotheses needed at an application.
Write a hypothesis as `(given (FAMILY ARG ...))` using a declared family.
`(with (NAME TERM ...) PREMISE ...)` supplies the proof parameter with
its leading captured arguments. Call it with `by`, or ask for its
conclusion and let the interpreter choose the remaining arguments among
typed names in scope. An optional derivation after the conclusion supplies
the parameter with a checked body.
A derivation can carry its checked open proofs as
`(with-lemmas DECLARATION ... DERIVATION)` inside `read-judgment` or
`read-sequent`. Each declaration supplies a `lemma` or `parameter` body.
The checker verifies each body in its declared context and checks the
object and hypothesis arguments at each application.
`(read-judgment DERIVATION (instances))` also reports each ordinary inference
instance after the whole derivation checks. An instance gives the one-based
proof position, the zero-based inference position, and the resolved local
bindings in scope at that inference.
With `(instances scopes)`, replay also reports each citation's parent,
premise position, and child. The `openings` field gives that premise's
lexical names in binder order. The `changes` field gives the instantiated
`with` hypotheses and `reset` operations in scope order.
With `(instances scopes computations)`, replay also returns each checked
computation's closed proof and the names it abstracts, in binder order.
Add `citations` after `computations` for shared computation readings.
Add `occurrences` after `citations` to include the typed instance of
each rewrite or equation in those readings. Use `selections` in
that position to read the collection selections of the computations.
With `(instances scopes computations definitions)`, replay includes a
`(definitions (definition INDEX INSTANCES PREMISES COMPUTATIONS) ...)`
observation. `INDEX` is the body's zero-based declaration position. The
three fields describe that body in its own typed context, once for all of
its applications. The observations are returned after the root checks.
A computed node may give a closed proof or a witness relative to its
sequent. A relative witness can share its premises using the same native
applications. In this form, `@N` refers to a name from the sequent's
operands. The checker closes the witness at their inferred sorts and
replays it.
An `admit` inference can check premises against
the entry space and publish a conclusion through `(fire COMMAND INPUT ...)`.
The command's checked takes and makes are published together in the native
Space. A refused command leaves the entry space intact.
The premises are asked before anything is published, so no command is a
reason for itself. A program can say the sorts of the arguments: with
`(mode learn (in 0 1) (out) (sorts "Term" "Type"))` the command
`(fire learn ("a") ("a"))`, whose second argument is no type, is `refused`,
whatever its inference says. The mode has the arguments of the request in the order
in which they are written, and no outputs.
With `(space multiset)` an atom that is published again is there twice, and
only two takes remove it. With `(space set)` it is there once, in whatever
order the members of its sets and bags are written: publishing it again
changes nothing, and one take removes it. `(published ATOM)` is printed for
each atom of the command, also for one that the set had before.

### Terms that are normal when they are built

Some equations have a direction in which they always end. A program can declare
such a law, and then every term is normal as soon as it is built. Equal terms
are the same term, so no step has to look for an equation.

```lisp
(normal-cancel (Quote (Drop $x)) $x)
(normal-carrier Par bag flatten (unit (Nil)) open)
```

The first line builds `t` where `Quote(Drop(t))` is written. In the second the
arguments of `Par` are a `bag`: their order does not count. In a `set`
repetitions do not count either, and in a `vec` the order does. With `flatten`
the members of a `Par` inside a `Par` are members of the outer one, and a `Par`
of one member is this member. The unit is no member, and a `Par` without
members is the unit.

With `open` an atom `Par(P, Q)` of the space is the two atoms `P` and `Q`. A
parallel composition is then the space itself. One constructor can be open. It
needs `flatten`, and it is a `bag` with `(space multiset)` or a `set` with
`(space set)`.

[`examples/rho_in_one_transform.tcalc`](../examples/rho_in_one_transform.tcalc)
is the ρ calculus in this form. A step takes two atoms at the same name,
whatever else is in the space, and no context has to be listed. A definition
can be written like this if each of its rewrites takes members of the
composition and leaves the others alone, and nothing else looks into a
composition. Then the space takes the same steps as the definition with its
congruence, up to its equations (MeTTapedia, `OwnSteps.step_iff_fires`).

A constructor that both cancels and is cancelled must have the same partner
in both laws. For example, `F(G(x)) = x` and `G(F(x)) = x` agree on
`F(G(F(x)))`. Replacing the second inner `F` by `H` makes the overlap
ambiguous.

The following restrictions concern user-declared normalization laws. The
built-in inverse pair `@` and `*` works directly in patterns and does not
require such a declaration. A pattern cannot name a constructor with a
user-declared law, since a normal term need not contain it where the
pattern expects it. With unary cancellations alone, a variable can read
the surviving head. The member matcher can use built-in collections and
declared collections whose heads, remainders and units are disjoint from
the cancellation constructors. A normal carrier has stricter requirements.
The normal-construction interface requires ground inputs. It does not
combine with contextual rewrites, general equations, tells, proof goals
or binary digits.

Scoped judgments use CeTTa's [inference service](../native/tcalc/tcalc_inference.c).
Batch queries over a versioned Space and resumable clients use the same
frontier. A turn advances search, a work unit spends source fuel, and
an answer cites a proof. These counts can differ. For example, two
occurrences of one fact can give one answer with two proofs.

The [cursor API](../native/tcalc/tcalc_syntax.h) separates observation
from printing. A finished search can have a partial answer list when its
fuel ran out. Only a completed negative search establishes absence.
A live reader checks its source on resumption and before handing out
answers. A host that opts into stable imports permits reuse of a label
and its copy count at the same revision. A different rigid head can then
be skipped while preserving the original ordinal and source charge.
Conversion-sensitive reads still visit the full candidate sequence.

### Unknowns in a question

The compact session command `(ask t (edge $x))` can ask for the same
unknown as a file query. For an edge from `("a")` to `("b")`, one reply is

```
(asked answered (terms t 1) (open (arguments ("b")) (instance ($x ("a")))))
```

Each `open` reply carries its substitution and any remaining typed names
in a local `context`. These names stay out of the shared table `t`.
Asking for `(edge $x $x)` requires the two endpoints to coincide.
Publication commands still require closed inputs.

A mode gives the usual direction of a call. A variable can also occur in
an input position. For instance, the following two inferences define
list concatenation. The query asks for every split of a one-item list.

```lisp
(result-sort "a" "Item")
(result-sort "nil" "List")
(result-sort "cons" "List")
(congruence "cons" 0 "Item")
(congruence "cons" 1 "List")
(object-signature)
(mode joined (in $x $y) (out $z) (sorts "List" "List" "List"))
(infer Nil (($y "List")) --- (joined ("nil") $y $y))
(infer Cons (($i "Item") ($x "List") ($y "List") ($z "List"))
  (joined $x $y $z) --- (joined ("cons" $i $x) $y ("cons" $i $z)))
(query (joined $x $y ("cons" ("a") ("nil"))))
```

Either `$x` or `$y` is empty and the other is the whole list. Repeating
`$x` in both input positions has no solution here. Each answer gives
the substitution in `instance`. A name left in its `context` stands for
every value of the stated sort. `derive` also returns a proof. Use
`(read-sequent CONTEXT DERIVATION)` for a proof with such names.

A premise `(prove "P" $x ~> $y)` with a known source can supply a
destination. The path variant `~>*` also includes the source itself.
In an absence test with a private result variable, any matching destination
defeats the test. A destination supplied by the caller tests that specific
edge. Replay makes the same distinction.

A condition can wait for an earlier or later premise to determine its
arguments. An equality can supply a value. A disequality with unknowns
can hold immediately if no substitution makes its two sides equal.
A search that cannot resolve a condition returns `undecided`. An
interrupted search can report a prefix with `incomplete`. Neither result
proves absence. Only an exhaustive failure warrants `refused`.

The relational search compares terms as written. Open assumptions,
open sources of computed steps and questions requiring general conversion
or collection laws can remain undecided. See
[questions with unknowns](../tests/tcalc/questions_with_unknowns.tcalc)
for shared variables, recursive premises and general answers.

### Numbers in binary digits

A program that computes with natural numbers can write them in binary, the
last digit first, with three constructors: zero, twice a number, and twice
a number and one. One declaration names them, in this order:

```lisp
(binary-digits ("Zero") "Even" "Odd")
```

Six is then `("Even" ("Odd" ("Odd" ("Zero"))))`. The space keeps such a
number as one entry with its digits in machine words, where it would have
a list for each digit. For the program a number stays the term that is
written. Transforms and inferences find its last digit and the number in front
of it, they build numbers digit by digit, and every answer is the same as
without the declaration.

A digit in front of a variable or of anything else that is no number is an
ordinary term. So is a zero digit in front of zero: `("Even" ("Zero"))`
and `("Zero")` are two terms, although both stand for 0.

The digits are two names, and zero is a third one, alone or as a list
that has only this name, in quotes. A program declares them once.

#### Judgments that the machine answers

A program can have a judgment whose inferences add two numbers digit by
digit, and say that the machine adds them:

```lisp
(binary-digits ("Zero") "Even" "Odd" ("Off") ("On"))
(compute (sum $a $b) (sum $a $b))
(compute (gives ("Digitwise" $i $j $k) $a $b) (digitwise $i $j $k $a $b))
```

The first part of a `compute` is a judgment with a pattern for each input,
the second an operation on the variables of these patterns. A variable that
the operation does not take begins with `$_`. The outputs of the judgment
are what the operation finds.

| Operation | What it finds |
|---|---|
| `(next $a)`, `(previous $a)` | a + 1, and a - 1. Nothing is before 0. |
| `(sum $a $b)`, `(difference $a $b)` | a + b, and a - b. There is no difference if a < b. |
| `(less $a $b)` | Nothing. The judgment holds if a < b, and has no output. |
| `(product $a $b)`, `(power $a $b)` | a times b, and a to the power of b, which is 1 for b = 0. |
| `(quotient $a $b)` | Two outputs, a divided by b and the remainder. By 0 they are 0 and a. |
| `(behind $a $b)` | a without its last b digits. |
| `(residue $a $b $m)` | The remainder of a to the power of b, divided by m. By 0 it is the power. |
| `(logarithm $a)` | The greatest k such that 2 to the power of k is at most a, and 0 for a = 0. |
| `(digitwise $i $j $k $a $b)` | The number with the digit i where only b has a digit one, j where only a has it, k where both have it, and 0 elsewhere. |

`digitwise` takes digits. Behind the constructors of numbers `binary-digits`
then names the constants for the digits 0 and 1.

A `compute` says how an answer is found, and nothing else. The judgment has
inferences, and they have to derive what the operation finds. This is a claim
of the program, which nobody checks here. If the inferences can derive the
result zero also as `("Even" ("Zero"))`, there are two answers without the
`compute` and one with it. So the only thing that is lost is the second way
to write a result zero when nobody expects it. `(absent J)` says of such a
judgment that the operation finds nothing.

The inferences answer a question of the judgment

* if an input is no number, for instance a digit in front of a variable,
* if something else than a number is expected of the answer. Then they also
  answer all that this question leads to,
* if an assumption, or a line that a session was given, is about the judgment
  or about one that its inferences can come to ask.

In a derivation the answer is one step, `(computed (sequent N (arguments ..)
(context ..)))`. Who reads the derivation computes it again. The work of an
operation is in proportion to the machine words that it reads, writes or
multiplies, 64 digits each. A number of more than some four thousand million
digits is a limit, `(limit number)`, and no refusal.

### Which equality is being asked?

| Operation | Domain and result | State and work |
| --- | --- | --- |
| MeTTa match | Atoms in two lexical frames. Bidirectional matching can bind either side. Directional transform matching keeps the caller rigid. | The dialect owns numeric and list equality, cycle rejection, alternative order and rollback. |
| Transform step on ordinary terms | A finite structural equation between frame variables, transform locals and values. The native kernel can specialize matching within its own domain. | The solver trails assignments and checks cycles. Reads identify occurrences. A failed alternative restores the mark. |
| Scoped pattern equation | A function applied to distinct bound indices, matched against a rigid value. With two flexible heads a direct projection is possible when one argument list covers the other. | The native trial stages all assignments. It charges one unit per equation and a beta step per repeated use. Declining transfers the original allowance to the general solver. |
| Judgment premise | A scoped inference instance must satisfy its equations and supply the values used by its checks. | A mismatch of closed rigid arguments in the free algebra can discard a branch before a frame fork. Successful tells retain frame settlement and revision updates. |
| General scoped decision | The solver handles residual constraints, fresh representatives, scope levels, raw text and configured conversion. A most-general check is requested for general scoped solves except raw matching. | A rejected firing rolls back the trial. A missing verdict and exhausted fuel remain distinct at the decision boundary. Both interrupt a space scan. |

For example, under two binders the pair of requirements
`F(x,y) = x` and `F(y,x) = y` selects the first projection. Changing the
second result to `x` makes the requirements inconsistent. The matcher
inverts the first occurrence and reopens its answer at each occurrence.
A repeated argument *within* an application, such as `F(x,x)`, is outside
this specialization. Projection can drop unused parameters when solving
`F(x,y) = G(y)`. If two heads need a new shared unknown, the general
solver retains the decision.

Each fresh opening has a parent. A local shared between sibling premises
can depend on the names of their common ancestors. A name from an exited
sibling stays out of scope even when both openings use the same spelling.
A formal declared at the root cannot acquire a later name through another
local. Replay checks these restrictions again.

A later premise can supply the type of a name used by an earlier one.
For example, one proof requires that a fresh function return a point and
another requires that it return a number. Both proofs may produce the
same answer before a caller states the function type. For calls sharing
names with their caller, each distinct sequence of typing obligations
therefore reaches the waiting callers. Repeating the same sequent through
a cycle introduces no new obligation. The original proof histories keep
their citations and multiplicities for replay.

At a closed call, a better proof can replace an earlier witness at the
same answer position and wake the waiting callers. The table keeps the
first fully formed proof. Formation checks consume source work. A write
still requires the ordinary publication checks.

A guard with an unresolved operand can still have a witness. Suggestions
may establish a positive derivation. Exhausting them cannot establish
absence or authorize a write. The condition `(check (= $x A))` directly
determines `$x`. The condition `(check (/= $x A))` can use a supplied
witness distinct from `A`. A closed
test such as `(check (= A B))` on distinct free constants fails.
A false closed test may justify absence.

In authored judgments, `[A] x /= y` tests structural apartness at sort
`A`. Distinct constructors can pass this test even when the theory has
an equation between them. A map that identifies these constructors
cannot carry that premise in general.

The scoped controls run in `make test-tcalc-higher-order`. The standalone
`runtime/tcalc/scoped-capture --measure` exercise uses just the native term
pool, binder operations and premise closure. For development, run
`tests/tcalc/ScopedInversion.lean` in a Lean environment containing
`TCalcSpec.HigherOrder` and `tests/tcalc/ScopedPatternComparison.lean`
with Lean 4.36. The former checks the inversion laws on mathematical terms. The
latter compares projections and conflicting uses with the Lean elaborator.
Its time includes metavariable creation and restoration. The native timer
starts with terms already interned.

See the [source inventory](../native/tcalc/SOURCES) for the remaining
solver, Lean and guest dependencies. Run `make check-tcalc-vendor` to
check the pinned inputs and `make audit-transform-link` to list imports.

The solver defaults to C. On x86-64, `TCALC_REF_BACKEND=checked`
compares eligible decisions with C, and `TCALC_REF_BACKEND=vericore` asks
for a strict x86 decision that can decline. Neither setting certifies the
host. `make test-tcalc-vericore` checks the linked bytes of four images
against the inputs of their external HOL Light proofs. It checks the
higher-order companion separately against its runtime hash. Its current
bytes differ from the earlier proof input.

`(absent (J INPUT ...))` advances when the scoped call of `J` completes
without an answer. Include output patterns after the inputs to test
absence of a matching answer. The call inherits the entry space and the
assumptions of its premise, including any surrounding `with` or `reset`.
The called judgment's dependencies must stay outside the caller. A
matching answer defeats absence, and an unfinished search leaves it
undecided or incomplete. The evidence records the checked absence at
its premise position. Within an inference, each `$_` is an
independent wildcard.

`(each $element COLLECTION (J $element ...))` checks the scoped call
once per member in carrier order. Declare a carrier in `signature`
with `(carrier args HEAD)`, `(carrier spine CONS NIL)`, or
`(carrier set set)`. When several carriers are declared, add
`:carrier HEAD` after the premise. The element variable is local to
that premise. Ordered carriers retain repeated members and their
citations.

On the native Space route, a read-only judgment query opens a cursor on
the entry view. It checks each selected atom with the scoped matcher.
A changed entry revision invalidates that query's receipts.

## 2. What a run prints

```
$ cetta --lang tcalc --profile 'step=one' tests/tcalc/token_race.tcalc
(interpretation (step one) (ask after-tells) (space multiset) (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget 100000) (backend c))
(outcome (done a) (job b))
(outcome (done b) (job a))
(explored (states 3) (work 3) (finished true) (cycle false))
```

* `(interpretation ...)`: every choice the run made, including the ones nobody
  named (section 4), the axes, the
  region under `every` and `unique`, which range over it, and the schedule
  under `observe run`, which follows it.
* `(outcome ATOM ...)`: a state reached in which no step is admitted. States are
  bags; atoms print in the order of their text and outcomes in the order of
  theirs. The order means nothing.
  With `--profile outcomes=answer`, print every such state containing
  the symbol `answer` as an atom or as the direct head of an atom. The
  entire matching state is printed, even when it contains open terms or
  several answers. An answer under a continuation does not qualify.
  `(other-outcomes N)` in the summary counts the remaining states.
  This selection affects printing only. For a step-one program,
  `outcomes=answer,record=steps` also records the first route found
  by breadth-first search to a terminal state consisting of a single
  closed answer. Other outcomes remain visible. A receiving process
  can replay that route with `first=answer,replay=steps`. An initial
  terminal answer has the empty route `(steps)`. A run with no eligible
  answer emits no route.
  The alternatives `first=answer` and `shortest=answer` stop the
  search at one such answer, using depth-first and breadth-first search
  respectively. Select at most one of these three observation options.
* `(ambiguous (matches N) ATOM ...)`: under `unique`, a state with more than one
  match, so no step. It ends a run as an outcome does, and is listed apart.
* `(explored ...)`: the states reached; the units of work spent;
  `(finished false)` when the budget ran out or a match stayed undecided, so
  the outcomes listed are only part of them; `(cycle true)` when the steps
  found among the states reached contain a cycle, so some run never ends; and
  `(memory exhausted)` when memory ran out.

A question about a judgment can also end where no larger budget helps. A line
behind its `incomplete` then names the limit: `(limit nesting)` for a term that
nests deeper than the stack that can be had, `(limit size)` for one step that
goes through more than some eight million terms, `(limit number)` for a computed
number with more digits than one can have, and `(limit memory)` when the machine
refused memory. Behind the `answered` of a `derive` such a line, or
`(limit units)`, says that further derivations can be missing. The next question
is asked as usual.

The exit status is 0 for a run, 2 for a refused program or profile (with the
line and column of the form refused), and 1 when memory ran out outside of such
a question or when the answers could not be written, as on a full disk.

## 3. The semantics of a step

The one-match step follows the Lean development
`Mettapedia/Languages/ProcessCalculi/ConstraintMultisetRewriting/RuleSyntax/Core.lean`,
at one frame and on first-order terms, with the bag disciplines of
`RuleSyntax/JointFirings/`. The definitions were taken from these sources
(SHA-256, first 16 hex digits):

| source | hash |
|---|---|
| `RuleSyntax/Core.lean` | `0dd13b12ab74b9a1` |
| `OccurrenceStep.lean` | `c6371347c06b02a2` |
| `RuleSyntax/JointFirings/Singletons.lean` | `d8be2b5930021955` |
| `RuleSyntax/JointFirings/Bags.lean` | `b2370e26ba194965` |
| `RuleSyntax/JointFirings/Every.lean` | `5257b47590b17f41` |
| `RuleSyntax/JointFirings/Maximal.lean` | `cc2c5e129567de4a` |
| `RuleSyntax/JointFirings/Unique.lean` | `37f2756c70611cce` |
| `RuleSyntax/JointFirings/Census.lean` | `66ba5cb1b0368272` |

**State** (`State`): a bag of atoms, each an occurrence with an identity of its
own, and the knowledge, a space of equations.

**Firing** (`Firing`): a transform of the program, its unknowns opened apart from
the state's, and a selection of present occurrences for its take and read
patterns.

**Admission** (`Firing.Admits`):
* the selection is enabled: the taken occurrences are present and distinct,
  and the read occurrences are present and not taken;
* the information is solvable. The information is the knowledge, each pattern
  equal to its atom, and the opened tells;
* every check and predicate query holds at every solution of the information.

**Result** (`Firing.result`): the taken occurrences leave, the made atoms
arrive with new identities, and the information becomes the knowledge.

**The solver** (`mgu-first-order`). Knowledge made of first-order equations is
its most general unifier when it is solvable, and "at every solution" is
decided there:

* an equation holds when both sides are equal under the unifier;
* an atom matches a pattern at every solution when the two are equal under it,
  and at some solution when they unify;
* so an absence holds when no present atom unifies with the pattern;
* a count of N holds when exactly N atoms are equal to the pattern and no other
  atom unifies with it;
* a predicate query holds when every atom that unifies with the pattern is
  equal to it.

This licence is proved for the first-order frame, in the Lean module
`ConstraintMultisetRewriting.SolverSymmetryAudit`: `FirstOrderLicence.equal_iff`,
`absent_iff`, `count_iff` and `collect_iff`, with
`RuleSyntax.FirstOrderLicence.firingChecks_correct` and `admits_iff_checked`.
A check found false is one that does not hold at every solution, not one that
fails at every solution.

A state keeps its atoms with the unifier applied and no other record of the
knowledge: an unknown no atom mentions can never matter again.

**States up to identities.** The identities of occurrences and the names of
unknowns carry no meaning, so states are compared in a canonical form: atoms
sorted by head, length and shape, and unknowns renamed in order of first
appearance. Two equal states can occasionally keep two canonical forms, when
their atoms differ only in how they share unknowns. They are then counted
twice, never merged wrongly.

**Transforms up to renaming.** A program is a set of transforms (`Program`), and a transform's
unknowns are its own, so a transform equal to another up to the names of its
unknowns is that transform again and adds no matches. Both values of `matches` read
the program so merged: under `keys` a match is its transform and its occurrences
in order (`Member.key`) in the merged program, which is not the key of a
program that keeps a renamed copy as a transform of its own. Matches up to symmetry
are proved to decide a firing's identity, admission and result separately
(`CanonicalMatches.normalizeFiring_correct`, `CanonicalMatches.ordered_class_unique`,
`SymmetricAliases.copies_exist_every_unique`).

**Outside this set of step disciplines**
* frames other than one: declaration frames, dependent telescopes;
* disequations told;
* arithmetic other than the guards of section 1;
* transforms held by the state;
* knowledge located at worlds.

## 4. The interpretation

| axis | values | meaning | when unnamed |
|---|---|---|---|
| `step` | `one` | one match (`JointFirings/Singletons`) | every step, in turn |
| | `round` | a bag that `bag` admits, whose members, fired one at a time, reach its result in every order (`SerialRound` in `SetStoreDisciplines`, defined there at set-represented states; the lane runs it under both spaces) | |
| | `synchronous` | a bag whose members are each enabled on their own, so one may read an occurrence another takes; the checks at the joint information (`Bag.AdmitsSnapshot`) | |
| | `bag` | a bag whose joint selection is enabled as one commit; the checks at the joint information (`Bag.Admits`; Lean's `Discipline.joint`) | |
| | `every` | every match of the region at once, jointly enabled, each admitted at its own information (`Bag.AdmitsEvery`) | |
| | `maximal` | a bag that `bag` admits and no admitted bag strictly contains (`Bag.AdmitsMaximal`) | |
| | `unique` | `every` with one member: the one match of the region (`Bag.AdmitsUnique`); a state with more than one match has no step, and listing it as ambiguous is the lane's report, not Lean's | |
| `ask` | `after-tells` | the checks see the firing's own tells (`Core.lean`) | `after-tells` |
| | `before-tells` | the checks see the knowledge and the matching, not the step's tells (`Firing.AdmitsBeforeTells`); `every`, `maximal` and `unique` then count the matches admitted before tells (`AdmitsEveryBeforeTells` and its analogues), one of the two readings the Lean shows to be incomparable | |
| `space` | `multiset` | a made atom is a new occurrence (`Core.lean`) | `multiset` |
| | `set` | a made atom already present adds nothing; a firing that changes nothing is no step | |
| `matches` | `symmetric` | a match is its transform up to renaming and the bags of (pattern, atom) pairs it takes and reads | `symmetric` |
| | `keys` | a match is its transform and the occurrences selected for its patterns in order (`Member.key`) | |
| `internal` | `presentation` | child premises use their written endpoints | `presentation` |
| | `equational` | checked conversion at child steps and returned tuples, also used in equation conditions | |
| `backend` | `c` | the C core decides every firing | `c` |
| | `x86-flat` | ground flat firings decided by the linked `flat_fire` image (section 7) | |
| `budget` | N | units of work: states expanded, bags examined, orders tried | 100000 |
| `again` | N | units of a second search, for every answer, where one for first answers ends undecided (section 1) | 0 |
| `region` | transform names | the transforms `every` and `unique` range over | every transform |
| `observe` | `outcomes` | the outcomes, explored breadth first | `outcomes` |
| | `run` | one run, its steps chosen by the schedule, printed as `(state …)` lines in order; it ends with no step, back at a configuration it has been in (`(cycle true)`, section 5), or at the budget | |
| | `final` | the same run, and only its last state is printed; that is much cheaper where the states are large | |
| `schedule` | `canonical` | each step of a run to the least successor in a structural order of states (atoms compared as terms, never by identity) | `canonical` |
| | `rotating` | the n-th step of a run to the n-th successor in that order, counted round | |

The bag step of `JointFirings/Bags` has two readings, and each is a value of
its own: `bag` (`Bag.Admits`) and `synchronous` (`Bag.AdmitsSnapshot`).

Every bag is non-empty. Its members are distinct matches, opened jointly fresh
(each member has its own frame of unknowns). Absence, counts and predicate
queries read the state the step starts from. Members of `bag`, `synchronous`
and `maximal` bags need not be admitted on their own: one member may tell what
another's check asks (`tests/tcalc/knowledge_bag.tcalc`), and since admission
is then not monotone, `maximal` compares a bag with every admitted bag, not
only with the bags of one more member.

`matches` decides `every` and `unique` only. Counted as keys, the two orders
in which a transform's two identical patterns can take two copies of one atom are
two matches. They take the same occurrences, so `every` over that transform has no
step there (`tests/tcalc/two_tokens_keys.tcalc`); up to symmetry they are one
match.

A run's settings come from the profile first, then from the program's
declarations, then from the defaults above:

```
cetta --lang tcalc --profile 'step=bag;ask=before-tells;budget=5000' program.tcalc
cetta --lang tcalc --profile 'step=all' program.tcalc
```

Settings are separated by `;` or `,`. A profile sets each axis at most once.
`step=all` runs every step even when the program names one. `region=NAME+NAME`
names the region.

The `ask` and `space` axes are proved against their definitions in the Lean
module `ConstraintMultisetRewriting.RuleSyntax.SetStoreAll`:
* `before-tells` asks the incoming knowledge and every member's matching
  equations, and the full information with the tells must still be solvable
  (`JointFirings.Bag.admits_of_beforeTells`, `beforeTells_step`,
  `FirstOrderAskLicence.before_tells_iff_checked`); it is not each member's own
  information;
* the set space removes the taken atoms, applies one substitution and adds the
  made atoms once each, and a firing that changes nothing is no step
  (`SetStore.update`, `SetStore.self_is_not_step`);
* for ground, range-restricted transforms that only make atoms (positive
  propagation), every step has one least completed outcome, and both ask
  timings give it (`SetStoreSyntax.discipline_has_least_outcome`,
  `completed_outcomes_agree`; `unique` needs every admitted firing to be one
  match). `transitive_closure` is an example and `read_only_refines` shows why
  ground matters.

## 5. Exploration

The exploration is breadth first from the initial state; each reached state is
expanded once. A state with no step is an outcome. The steps found are kept,
so that a cycle among the reached states (an infinite run) is reported rather
than hidden by visiting each state once. No size is capped: the budget bounds
the work, and running out of it is reported as `(finished false)`, never
mistaken for an answer.

One run (`observe run`) is at a configuration: its state, and its turn modulo
the period of the picks met so far. Under `canonical` the pick is always the
least successor, so the period is 1 and the configuration is the state. Under
`rotating` the pick among n successors is the turn modulo n, so the period is
the least common multiple of the counts met. A run back at a configuration it
has been in repeats the stretch between for ever, since every count met in
that stretch divides the turns it took: `(cycle true)`. A state visited again
is not enough under `rotating`: `observe_run_rotating_wakes` is at `(wait)`
twice and then ends, while `observe_run_rotating_cycle` is back at its turn-1
configuration at turn 3 and never ends.

Terms are shared: two equal subterms are one stored term. A unification can
therefore make a term exponentially larger read as a tree than stored as a
graph (binding `$t` to `(pair $x $x)` thirty times over gives 2^30 leaves in
thirty nodes). Every walk over a term (applying the knowledge, renaming,
comparing states) meets each shared subterm once, so the cost of a step follows
the stored size; `shared_terms` is the example.

Atoms that are the same term are still occurrences of their own, so matches
that select them are distinct members of a step. Their successor is one state,
since a state is a bag of terms, and it is computed once. Under step `one`,
where a step is one match, a selection that differs from another only in which
copy of a term it chooses reaches the same state, so only one copy of each term
is tried at each pattern (`identical_atoms`: a thousand copies of one atom, two
thousand states; `flat_identical_atoms`: two hundred copies met by two
patterns). The other steps count every copy, since their members are
occurrences.

**Independent firings are fired once.** At a state of fixed terms (one that
mentions no unknown), a firing's successor is the state without the terms it
takes and with the terms it makes, and its transform and the terms it selects fix
both, whenever the made atoms mention no unknown either. Two things follow,
and the exploration uses both:
* A successor is a merge. The state's atoms are in canonical order already, so
  the made atoms are merged in, where a full computation would resolve every atom
  and sort them all.
* Under step `one`, independent firings are fired once. Two firings are
  independent at a state p of fixed terms when their transforms are positive (their
  checks are equations) and their selections fit together: every take an
  occurrence of its own, every read an occurrence no take takes. The tree's
  commutation theorems (`JointFirings/Independent.lean`) say that the bag of
  the two is admitted exactly when each is (`admitsOwn_iff_members`), and that
  it is a run in either order, ending at the same atoms (`any_order`). So,
  expanding the state p.a first reached from p by a, a match u independent of
  a at p, met at p (reaching p.u) where a was met in turn, reaches what a
  reached from p.u: its successor is looked up, not computed again.

Every step is still found with the state it reaches, so outcomes, counts, work
and cycles are what they are without the shortcuts. The shortcuts are the entry
`tcalc.shortcuts` of checked execution (`src/checked.h`), set by `CETTA_CHECK`
or `--check`: `fast` (the default: successors looked up, successor states built
by changing the space, delta steps), `reference` (every successor computed and
built in full, every step meeting every match), `checked` (both, compared at
every successor, state and delta step), or `sampled:N` (both, at one
observation of each kind in N: the first, then every N-th). A run in which a
shortcut gave another answer than the full computation says so:
`(shortcuts disagreed)` ends its `(explored …)` line; the counts of agreements,
disagreements and observations not covered go to `CETTA_CHECK_REPORT`.
`make test-tcalc-core` and `make test-tcalc` run every fixture with the
shortcuts fast and checked, and `make test-tcalc-shortcuts-comparison` checks
that a perturbed derived successor is flagged. The `independent_*` fixtures are pairs of firings
that do not commute, or that commute at states with unknowns: a shared unknown
that each firing tells a different value (`independent_shared_unknown`, the
control of `JointFirings/Independent`), a fresh unknown
(`independent_fresh`), a set space (`independent_set_store`), an absence
(`independent_absence`), two copies of one atom (`independent_copies`), and a
cycle through a looked-up step (`independent_cycle`).

## 6. Examples

| file | what it shows |
|---|---|
| `token_race` | two matches race for one atom, the double spend; `every` has no step, `unique` is ambiguous |
| `synchronous_update` | each transform adds its atom unless the other's is present: only a bag reaches both (`JointFirings/Absence`) |
| `swap` | two cells exchange values: only `synchronous` swaps |
| `reader_and_taker` | one match reads the atom another takes: a `synchronous` step, not a `bag` one |
| `spend_peek` | a neighbour fires between two spends, never before or after both, so a step that spends both is told apart from every run of its members (`JointFirings/Absence`) |
| `stale_read` | a firing never reads an occurrence it takes |
| `lost_update` | each firing takes the counter, so no step loses an update |
| `own_additions` | a step reads its entry state, never the atoms it makes |
| `two_tokens_every`, `two_tokens_keys` | identical patterns: one match up to symmetry, two keys |
| `renamed_copy` | a transform and its renamed copy are one transform |
| `jointly_contradictory` | tells that agree two by two but not all three together |
| `knowledge_bag` | a bag admitted at the joint information that no member can begin; `maximal` is not "no one more member" |
| `self_justifying_guard`, `self_justifying_guard_before` | a check that its own tell satisfies, asked after and before the tells |
| `knowledge`, `knowledge_other_value` | an unknown made known by reading; absence known only once it is determined |
| `count_votes`, `count_with_unknown`, `query_determined` | counts and predicate queries at every solution |
| `unknown_atom` | an atom that is an unknown can be any atom |
| `rho_comm` | communication of the rho calculus, the substitution carried by the knowledge |
| `transitive_closure` | reads only over ground atoms, set store: one fixpoint under every step |
| `read_only_refines` | reads alone do not make a program confluent: an open atom read two ways gives two outcomes |
| `gamma_max` | any two numbers react, the larger survives: one outcome however many react at once |
| `gamma_sort` | two cells out of order exchange values: every step sorts, but `every` has no step, since its matches share cells, and `unique` sees three matches |
| `mm2_exec` | an exec in the style of MM2 is an `every` step: one step adds what every match makes, matched against the state it starts from; one match at a time also gives partial and longer closures |
| `life_blinker` | Conway's game of life, a generation an `every` step, neighbours counted with `count`; the blinker's run is a cycle |
| `sieve` | the sieve of Eratosthenes on unary numbers: under `every` the cursors walk together and never strike one atom in one step; one outcome, also through the 5,040 states of one match at a time |
| `counter_machine` | a counter machine; `every` cannot run it, since no atom tells its copies apart |
| `turing_increment`, `cek_machine`, `cek_omega` | machines as root rewriting (`Machines/TermRewriting`): a Turing machine, and an interpreter with an environment and a continuation; omega's run is a cycle |
| `halt_every`, `halt_one` | a halt atom ends a run: a count that grows a step at a time stops at the space, or the state, that holds three |
| `halt_any` | several halt atoms mean any of them: of two counts halted at three and at one, the run stops at the space that holds the first reached |
| `petri_buffer`, `dining_philosophers`, `peano_addition` | a Petri net, a deadlock as an outcome, transform-based arithmetic |
| `game_buttons_and_lights`, `game_buttons_and_lights_lit` | a game in the game description language of general game playing: each clause one transform, `(not (true X))` an `absent`; one step under `every` derives the next state, the goal and termination; with the light already on, the move that would light it derives nothing |
| `loom_balanced`, `loom_solar_only` | a network of reactions whose bundles are atoms: two starters compete for one atom, so the balanced bundle has two outcomes, and an engine that runs one fixed order reports one of them; the solar bundle alone has one |
| `tiles_2x3` | a sliding puzzle: exploration visits each reachable board once, 6!/2 = 360 of them; the same two transforms visit the 9!/2 = 181,440 boards of the 3x3 puzzle |
| `fresh_unknowns` | a variable only a make mentions is a fresh unknown; an unknown is not a name, so an atom it may equal is no longer known absent |
| `cycle`, `grows_forever` | an infinite run reported as a cycle; a run that ends the budget |
| `road_to_the_sea` | which places of a map can be reached: a walk shows that one can, a finished search that one cannot; on an endless road no search finishes, and a region that every road keeps shows the absence; the region is a predicate that the rule has as an unknown, and of the two that are declared the one that fits is found |
| `absence_for_a_fresh_name` | what is absent for a fresh name can hold for a number, and so can what is `apart` from it; a premise under `fresh` says "for all" only without both |
| `bag_rules_take_two_copies`, `bag_rules_reads_share`, `bag_rules_take_one_of_two`, `bag_rules_count`, each with a `_set` twin | transforms over a multiset of atoms, under both spaces: two takes need two distinct occurrences (a conjunctive match in HE or PeTTa succeeds on one copy), two reads may share one, a take leaves the other copy, a count counts occurrences |
| `beyond_rho_absence`, `beyond_rho_three_way_join`, `beyond_rho_told_equations`, `beyond_rho_counts` | steps rho cannot make: a firing disabled by an atom being added, an atomic three-way join that elects from a symmetric table, an equation told about an unknown that makes an atom known absent, and an exact count |
| `typed_rules_by_depth`, `typed_rules_from_a_source`, `typed_rules_backward` | chaining over typed transforms, a transform read off its type `(-> PREMISE ... CONCLUSION)`: under `every` the n-th state of a run holds the proofs of depth n; chaining from a source is an atom taken and made again along each chain, with every conclusion an outcome; backward, a goal's proof is an unknown that each transform applied tells the shape of, its premises goals that share their unknowns, and the dead ends are outcomes with goals left |
| `rule_held_as_atom`, `application_over_shared_unknowns` | the negatives: a transform held as an atom, or applied as data by one transform of application, is one instance in each outcome, since an atom's variables are unknowns of the state |
| `observe_run`, `observe_run_rotating` | one run of the dining philosophers: the canonical run feeds both, the rotating run deadlocks at its second step |
| `observe_run_cycle`, `observe_run_wait`, `observe_run_rotating_wakes`, `observe_run_rotating_cycle`, `observe_run_rotating_period` | when one run is infinite: a state visited again under `canonical`, a configuration visited again under `rotating`, configurations met under a smaller period forgotten (section 5) |
| `shared_terms` | a term that doubles as a tree with each firing grows by one stored node, and so does the cost of the step |
| `identical_atoms` | a thousand copies of one atom: a thousand members of each step, one successor computed once |
| `flat_identical_atoms` | two hundred copies of one atom met by two patterns: k(k-1) matches in a state, one successor; under step `one` one copy of each term is tried, under both backends |
| `identical_open_atoms` | two copies of one atom that holds an unknown: a rule takes one of them, reads the other and tells the unknown, and the state it reaches keeps one copy, with the value |
| `independent_*` | pairs of firings that do not commute, or commute at states with unknowns, where independent firings must not be looked up wrongly (section 5) |
| `rho_*.rho`, `chr_*.chr` | programs in f1r3lang and CHR notation (section 8); `rho_dining_philosophers` and `chr_dining_philosophers` have the outcomes of `dining_philosophers`; `chr_gcd` is CHR's gcd on unary numbers; `chr_primes` is CHR's prime sieve, its arithmetic given as atoms: one outcome, the primes to 12 |
| `refused_*` | refused programs and profiles, each with the place of the fault |

## 7. One interface, several cores

`tcalc_core.h` is the whole interface of a core: build a program, choose an
interpretation, explore, and read the outcomes. `tc_successors` takes one step
instead: the states one step of the discipline reaches from a given state, each
once, none when the state is quiescent. `tc_quiescent` says whether a state has
no step, and `tc_canonical_key` gives the canonical form by which states are
compared. The runner and any other implementation of the calculus meet there,
so their outcomes, their steps from a state and their keys can be compared
program by program. The `(backend …)` field of the interpretation names what
decided the run's firings.

**A firing decided over another space.** `tc_decide` decides one match whose
atoms live in a host's space rather than in tcalc's own states: MeTTa's
transform proposes a selection with its own cursors, and tcalc decides it by
the same protocol `tc_fire` that decides every match of an exploration (the
trail marked; tells and checks in the order of the `ask` axis; admitted or
discarded). The store is reached only through `TcStoreOps`: a cursor over
the occurrences that may meet a pattern, the import of an atom into tcalc's
terms (a stored schema opened apart at each import, with the decision's own
fresh unknowns), the host's commit of the occurrences taken and the atoms made
under its own multiplicity policy, and an optional fuel callback. Nothing
copies a space; an atom is imported only when it is selected or when a check
meets it. Every outcome is named: admitted, declined, refused by the host's
policy, the host's view invalidated, interrupted, an error after the host's
effects (never retried), out of memory. The decision is per firing: no
knowledge persists from one to the next. `tests/tcalc/tcalc_decide_test.c`
decides over a space of atoms in an array, each outcome among them.

**The core is checked for ownership.** The C core is the Cesta unit
`native/tcalc/tcalc_core.cesta` gives the ownership rules first, then the plain
C of `tcalc_core.c` (the calculus), `tcalc_store.c` (the representation of
states and programs and the record of an exploration, which `tcalc_core.c`
includes at its sections 3 and 4) and `tcalc_flat.c` (the adapter of
`backend=x86-flat`). Cesta's ownership check covers every function of the
unit (`check-all`):

* the calculus is checked: the walks of terms, unification, matching, admission
  in both orders of the `ask` axis, the firing protocol and its hooks, the
  admission of bags and their enumeration, and every other function the check
  admits as written, among them term construction, the renaming of unknowns
  and the order of ground atoms;
* the storage is checked as well, through Cesta's counted buffers: every array
  that grows is declared with the field that counts it, for example
  `(field node (owns heap nullable) (count nodes))`, so the check knows that
  the pointer starts one whole allocation. A subscript, an element pointer or an
  offset into a buffer borrows the whole buffer; a growth (`grows`) takes the
  buffer exclusively, so no pointer into it may be live across a push; and the
  releases account for every array they own, so a forgotten one is refused;
* an allocation with a dynamic extent (`malloc(n * size)`, `calloc(n, size)`)
  is one owned buffer, released or handed on like any owner, so the temporary
  arrays of sorting and canonical forms are checked; and a record that holds a
  whole buffer counts it, as `ProgramView` holds the program's terms and checks
  with their counts;
* a buffer held in a record the function does not take can be given fresh
  storage, so each table's growth and rehash is checked: the old storage is
  released (`free`) or moved (`realloc`, declared `(resize realloc)`), fresh
  storage is stored back, and nothing reaches the buffer in between; a
  reallocation that returns null moved nothing, and the buffer is whole again
  on that path;
* the growable worklists are checked as the functions the worklist template
  generates: each push grows its buffer through a pointer to the buffer's slot,
  declared `(grows 1 heap)`, and reallocates through its parameter, declared
  `(reallocates 0 heap)` and passed `realloc` by every caller; `reserve` grows a
  term table the same way;
* an internal function's interface lists only the record fields it reaches, in
  its body or through its callees, so its callers lend it those fields alone; an
  external function keeps every field;
* named, function by function, with the fact each body relies on, is what the
  native profile does not yet admit: local records grown from null, results that
  are either a buffer or a static empty array, the adapter of `backend=x86-flat`,
  arrays counted in another record, the public release functions that accept
  null, the explorer's construction, and the functions that call a host's space
  through `TcStoreOps`. Of the unit's 232 functions, 173 are checked.

Numeric bounds are not proved, here or anywhere in the native profile: as for an
inline array, an index into a counted buffer is kept below its count by the
program's own guards, and since a buffer is null only while its count is zero,
that guard is also its null test. The named functions with their obligations
are the boundary of what the profile admits.

The calculus reads storage only by value, through accessors, so it holds no
pointer into an array that can grow. Each record the calculus passes on is a
parameter or held inside the explorer, never reached through another record's
pointer. For the duration of an exploration the explorer holds the program's
term table and returns it at the end. The check refuses, for example, a firing
hook that passes the explorer together with a pointer into it
(`overlapping loan`), a pointer into a buffer kept across a push to that
buffer (`overlapping loan prevents exclusive access`), and a release that
forgets one of the arrays its record owns (`record lifetime ends with an
unreleased owning field`).

What compiles is the unit's export, `tcalc_core.export.c`, which is checked
in: with `CESTA_BUILD=0` the core builds with any C compiler. With
`CESTA_BUILD=1` the build makes the export again whenever the core changes,
which runs the check, and a core the check refuses does not build.

Run `make check-cesta` with a Cesta that supports `abi-constants` and checked
C sidecars. Select a separately built tool for these checks with
`CESTA_CHECKER=../../cesta/build/cesta`. `check-cesta-space` compiles the Space
authority and equation presentation units and audits their checked definitions.
`check-tcalc-guest-abi` checks the host header and the bundled provider header in
`native/tcalc/guests` against the guest ABI lock, including the protocol version
and opcode values. Ordinary guest archive builds still compare the two header
copies byte for byte.

**The order of a decision is declared.** How the core decides one match is the
protocol `tc_fire` of `native/tcalc/Fire.module`, checked by Cesta: the
solver's trail is marked, the tells and the checks are asked in the order the
`ask` axis names, a match is recorded as admitted only after both, a match that
is solvable but not admitted on its own is recorded for the bags that admit it,
and the trail is undone on every path. Cesta refuses a protocol that, say,
admits a match whose checks were never asked. The protocol is exported to
`tcalc_fire.generated.h`, which is checked in. `make check-tcalc-generated`
regenerates it, the other Cesta-generated headers and the core's export aside
and compares them byte for byte. With Cesta's checks and counters off, the
exported decision compiles to the same object as the same decision written by
hand.

**`backend=x86-flat`** decides firings by machine code. The decider is the
runtime image of `ordinary_flat_adapter` and the `flat_fire` leaf, copied
unchanged into `native/tcalc/x86/` with checksums (`native/tcalc/x86/SOURCES`
records its origin and what of it is proved):
* `flat_fire`, the 211-byte leaf, is proved correct in HOL Light against the
  s2n-bignum x86 model;
* the adapter's mathematical outputs are proved to keep the meaning of an
  ordinary-atom firing;
* the machine code of the packing adapter around the leaf is not yet proved.

A firing so decided is therefore decided by a proved leaf behind an unproved
packing adapter.

The backend takes step `one` and programs that are *flat*:
* atoms are ground expressions of one to four items;
* each pattern and made atom is such an expression, whose items are ground
  terms or the transform's locals;
* every local of a made atom occurs in a pattern;
* no transform tells or checks;
* a transform has at most 24 patterns, 32 constants, 32 guards and 32 made words.

Any other program is refused with the first reason it is not flat. C chooses
each selection: atoms of each pattern's length, takes distinct, reads not taken.
The image decides the selection's word equalities, a ground item against a
constant or a local against its first place, and copies out the made atoms'
words. C checks that every word it returns is a term. As in the C core under
step `one`, C offers one copy of each term at each pattern (section 5).

`make test-tcalc-x86` runs every flat fixture under both backends and requires
the same output. `make tcalc-x86-check` compares each function's bytes in the
linked `cetta` binary with the image. `make tcalc-x86-sync TCALC_COMPILED=DIR` refreshes the copy
from its origin and refuses a checksum mismatch.

## 8. Three notations

A program can be written in tcalc's own notation (`.tcalc`, the S-expressions
above), in the notation of f1r3lang, the language formerly called Rholang
(`.rho`), or in the notation of Constraint Handling Rules (`.chr`).
`--syntax tcalc|rho|chr` names the notation; otherwise the file's suffix does.
A program in another notation is translated into tcalc's own, form by form,
and only that form is given meaning, so a notation is a way of writing and
nothing more. A run prints its atoms in the notation the program was written
in, and

    cetta --translate --lang tcalc [--syntax S] --lang tcalc --syntax T FILE

writes the program in notation T (tcalc, rho or chr), by way of tcalc's own. A
fault that tcalc's reader finds in a translation is reported at the source
line, with the form that line became.

Not every program can be written in every notation, and what a notation cannot
say is refused with its reason, never written as something else:
* f1r3lang: a transform that only reads (a receive whose binds all read, `<<-`,
  fires once, and none persists), a transform with no pattern, an atom or made atom
  with no channel (an atom that is a variable), a symbol that is no f1r3lang
  name, and a region (receives have no names). The program's declarations
  become the profile comment of the first line, since the notation has none.
* CHR: a transform with no head, and an atom or head that is no constraint. A
  variable `$x` is written `X`, and a transform name's `-` is written `_`, when no
  two names would meet that way.

`make test-tcalc` checks that the notations say the same programs: each
`.tcalc` fixture that a notation can write is written in it, read back and run,
and must give the fixture's output; each `.rho` and `.chr` fixture makes a
round trip through tcalc and back, and must run alike.

The same transform in the three notations:

    (transform pass (take (token $x)) (make (passed $x)))
    for ($x <= token) { passed!($x) }
    pass @ token(X) <=> passed(X).

| tcalc | f1r3lang | CHR |
|---|---|---|
| an atom `(c a b)` | the datum `c!(a, b)` | the constraint `c(a, b)` |
| a term `(f a b)` | `f(a, b)` | `f(a, b)` |
| a variable `$x` | `$x` | `X`; each `_` is a variable of its own |
| `(transform NAME ...)` | a receive, `for (...) { ... }` or `contract c(...) = { ... }` | `NAME @ ... <=> ... .` or `==>` |
| `(take P)` | a bind `a, b <- c` (the receive fires once) or `a, b <= c` (it persists) | a removed head: after `\`, or any head of `<=>` |
| `(read P)` | a bind `a, b <<- c` | a kept head: before `\`, or any head of `==>` |
| `(check (= A B))` | `where A == B` | in the guard, `A == B` |
| `(tell (= A B))` | `where A = B` | in the body, `A = B` |
| `(absent P)` | `where absent(c!(...))` | in the guard, `\+ c(...)` |
| `(count N P)`, `(query P)` | `where count(N, c!(...))`, `query(c!(...))` | in the guard, `count(N, c(...))`, `query(c(...))` |
| `(make P ...)` | the data of the body | the constraints of the body |
| `(step one)` and the other declarations | `--profile` | `:- step(one).` |

Several guards are joined by `and` in f1r3lang and by commas in CHR; f1r3lang
receipts separated by `;` nest, as in f1r3lang.

**Where f1r3lang's reading differs.**
* A receive that fires once (`<-`, `<<-`) is in the space until it fires, as
  in f1r3lang: it is an atom, written `rho_LINE_COLUMN!(...)`, that its firing
  takes, so a run that ends with it unfired shows it waiting
  (`rho_token_race`). A receive that persists (`<=`, `contract`) is a transform and
  no atom.
* A receive in another's body starts waiting when the outer one fires: the
  outer one makes its atom, which carries the values of the variables they
  share (`rho_reply`).
* f1r3lang gives every bind of one receive the mode of its first bind. Here a
  receive may mix the modes, each bind taking or reading its own atom, and it
  persists when one of its binds is `<=` (`rho_market`).
* A bare word is a name and a variable is written `$x`, as in the rho lane's
  `.rho` notation; in f1r3lang a bare word in a pattern binds a variable.
* Terms are first-order, and a received term is data. A process is a datum, a
  receive, a `contract`, `Nil` or `0`, or such processes joined by `|`; other
  text is a syntax error, reported where the reading stops (`refused_rho_new`).

**Where CHR's reading differs.**
* A head is unified with an atom, so a head can decide an unknown of the atom
  (`chr_knowledge`); CHR's head matching never binds a constraint's variables.
* Two kept heads of a rule may meet the same atom, as two reads may; in CHR
  each head meets a constraint of its own. So `r @ tok(X), tok(Y) \ w <=> yes`
  fires here with one `tok`, and there only with two.
* CHR fires a propagation rule once per match, by keeping a propagation
  history. tcalc keeps none: under a multiset space a propagation rule fires
  again on the same atoms. Under a set space a firing that only makes atoms
  already present is no step, which plays the history's part for a program
  that reaches a fixpoint (`chr_transitive_closure`). So a CHR program that
  relies on its propagation history ends only under `space=set`.
* CHR asks the guard before the body's equations are told: that reading is
  `ask=before-tells`. Under the default, `after-tells`, a check also sees the
  body's equations.
* A rule has at least one head.

## 9. tcalc in MeTTa

`(import! &self tcalc)` exposes these operations in MeTTa.

| operation | answer |
|---|---|
| `(tcalc:load PATH)` | the program of a file, in any of the three notations (by suffix), as an expression of its forms in tcalc's own notation |
| `(tcalc:profile-budget PROFILE)` | the work allowance of the profile, using the runner default when the profile omits a budget |
| `(tcalc:outcomes PROGRAM PROFILE)` | a run, as `cetta --lang tcalc` prints it: per interpretation its line, then `(outcome ATOM ...)`, `(ambiguous ...)` and `(explored ...)` |
| `(tcalc:step PROGRAM PROFILE STATE)` | one step from a state: per interpretation its line, then `(successor ATOM ...)` per state reached and `(stepped ...)` |
| `(tcalc:query PROGRAM PROFILE PATTERN)` | in each outcome, the atoms a read of the pattern can select: `(answers (outcome ATOM ...) ATOM ...)` |
| `(tcalc:collection-order MEMBERS OPEN)` | `(CollectionOrder POSITIONS)` gives the stable permutation of the supplied members after opening their shared `OPEN` outer abstractions |

A program can be supplied as tcalc text, as a sectioned expression, or as
an expression of its forms. `tcalc:load` returns the last representation,
with a single item for a sectioned program.

    !(tcalc:outcomes
       (tcalc (policy (step one))
         (space multiset (water))
         (transforms (step (take (water)) (make (tea))))) "")

MeTTa can build and take apart the expression form. A string of it keeps
its characters. A symbol has to be one word of the notation, so that one
made from another text is an Error.

    !(tcalc:outcomes ((step one) (token 1)
                      (transform a (take (token $x)) (make (got a $x)))
                      (transform b (take (token $x)) (make (got b $x)))) "")

A profile is a string of axis settings, as `--profile` takes it, and `""` for
none; with no step named, every step runs, as on the command line. A state is
an expression of atoms: each is an atom, even one headed by a reserved word. A
variable in an atom or a state is an unknown of the state, and an unknown in an
answer, which tcalc prints `?N`, is the variable `$uN`, so that answers can be
handed back as states. A refusal is an `Error` holding the runner's message.

Every operation runs the same runner as the command line on the canonical text
of its arguments, so a program answers here as it does there.
`tests/tcalc/module.metta` is the example, run in both lanes by `make test-tcalc`.

### A session: one program, many operations

`(tcalc:open PROGRAM PROFILE)` reads a program once and returns a session. The
operations of a session add to it: terms, lines that later derivations cite,
and the facts of its commands. Their arguments are not evaluated: `ENTRIES` is
the list `(ENTRY ...)` itself, and no call that returns one. An `Error`
changes nothing.

| operation | answer |
|---|---|
| `(tcalc:terms SESSION TABLE FIRST ENTRIES)` | `(terms TABLE NEXT)`: the entries now stand at the end of this table, the first with the number `FIRST` |
| `(tcalc:release SESSION TABLE (NUMBER ...))` | `(released TABLE)`: these entries of the table stand for nothing from now on |
| `(tcalc:given SESSION LABEL STATEMENT)` | `(given LABEL)`: a line that is taken as it stands |
| `(tcalc:extend SESSION CONSTRUCTOR (STATEMENT ...))` | `(extended HEAD)`: a constructor that the program does not have, with all that is said about it |
| `(tcalc:lemma SESSION LABEL DERIVATION)` | `(lemma LABEL VERDICT)`: the last sequent of the derivation is a line if the verdict is `checked` |
| `(tcalc:prove SESSION JUDGMENT DERIVATION)` | `(proof VERDICT)`: whether the derivation ends with exactly this judgment, without names and hypotheses |
| `(tcalc:submit SESSION TABLE JUDGMENT TEXT)` | what `tcalc:terms`, `tcalc:lemma` or `tcalc:prove` answers to somebody else's text |
| `(tcalc:line SESSION LABEL)` | `(line LABEL STATEMENT)`, or `(line LABEL none)` |
| `(tcalc:ask SESSION TABLE QUESTION)` | `(asked VERDICT (terms TABLE FIRST ENTRY ...) ANSWER ...)`: the values that answer a question, as entries of this table |
| `(tcalc:refusals SESSION TABLE QUESTION)` | `(refusals VERDICT (terms TABLE FIRST ENTRY ...) QUESTION ...)`: every question that is refused when this one is asked |
| `(tcalc:fire SESSION TABLE COMMAND)` | `(fired VERDICT (terms TABLE FIRST ENTRY ...) PART ...)`: the atoms that a command publishes, as entries of this table |
| `(tcalc:command SESSION FORM)` | the answers to a question or a command with their proofs, as the program would give them |
| `(tcalc:facts SESSION)` | the atoms of its space |

To limit one search, give `tcalc:command` a form such as
`(ask-command TABLE COMMAND (budget 500))`. The same final argument
works on `(ask TABLE QUESTION)` and `(refusals TABLE QUESTION)`.
The limit must be a nonnegative integer. Search receives the smaller
of this limit and the session allowance. The session's formation
rules, permissions and budget for later calls stay unchanged.
A command that ends `incomplete` publishes nothing. A successful
command has already published its result.

A line is a judgment `(J ARG ...)`, or `(sequent CONTEXT JUDGMENT)` with the
names and the hypotheses of `(context (binding @0 SORT) ... (given JUDGMENT)
...)`. It says that the judgment holds at all values of the names wherever the
hypotheses hold. A derivation cites a line with one step,

```text
(inference (sequent J (arguments ARG ...) CONTEXT) (line LABEL VALUE ...) (parents STEP ...))
```

with a value for each name in the order of the bindings, and a step for each
hypothesis in their order. A value has the sort of its name.

A hypothesis can be a sequent itself, with names and hypotheses of its own. It
holds if its judgment does at all values of its names, wherever its hypotheses
hold. So a line can say what an inference with `(fresh ($x SORT) PREMISE)` and
`(with (F ARG ...) PREMISE)` says, such as generalization and induction:

```text
(sequent (context (binding @0 (Arrow ("P") ("T"))) (given (sequent (context (binding @1 ("P"))) (ok (@apply @0 @1)))))
  (ok ("all" @0)))
(sequent (context (binding @0 (Arrow ("P") ("T"))) (given (ok (@apply @0 ("zero"))))
                  (given (sequent (context (binding @1 ("P")) (given (ok (@apply @0 @1)))) (ok (@apply @0 ("s" @1))))))
  (ok ("all" @0)))
```

The step for such a hypothesis proves its judgment for new names and can assume its
hypotheses. The step that cites the line says which names these are, all in one row, as
for an inference: `(fresh 0 1)` is one name, `@0`. In the proof of a lemma that assumes
the sequent, a step with `(hypothesis N VALUE ...)` in the place of `(line LABEL VALUE ...)`
uses it at these values of its names, with a step for each of its hypotheses. `N` is its
number among the assumptions of that step. A derivation with a table of terms writes such an
assumption as `(hypothesis FAMILY MODE (arguments ARG ...) CONTEXT)`. The hypotheses of a
hypothesis are judgments, and a question has no hypothesis that is a sequent.

A step can give
the parameters of an inference as `(instance RULE (PLACE VALUE) ...)`, with the
places counted from 0, since MeTTa can rename the variables of a program that is
an expression. A label is a term
that is written in place, and it is given once. A question is answered with the
lines that are given, as with the inferences of the program and after them, in
the order in which they came. A lemma is only cited: it adds nothing to what
can be derived, so no question looks for it. What rests on `absent` or `empty`
is right in its own context only. So a derivation is `undecided` where such a
step stands for a hypothesis that the lemma uses below a `with` or a `fresh`.
The proof of a lemma puts values for the names of a hypothesis that is a sequent.
So the step for this one, with all that it rests on, has to hold at all values of
its names, as a lemma does, or the derivation is `undecided`. What it reads from
the space holds at all of them, since an atom has no names. For a line that is given
this makes no difference, as for an inference: it asks for a new name and no more.

A document of a language adds to its logic: a definition is a new constant and
what it stands for, a theorem is a new constant and what it shows, and a type is
a new sort. `tcalc:extend` adds such a constant to the program:

```metta
!(tcalc:extend (get-state &logic) (telescope "c" (Pi "Sort" (A. (result ("Fun" A ("Prop"))))))
   ((sequent (context (binding @0 "Sort")) (stands ("Fun" @0 ("Prop")) ("c" @0) (of doc 17)))))
```

The constructor is written as in a program, `(telescope HEAD TYPE)` or
`(result-sort HEAD SORT)`, and its statements as for `tcalc:given`. The `N`th one
is the line `(said HEAD N)`. It is an `Error`, and nothing is added, if the
program has the constructor already, if one of its sorts is no sort of the program
or has a name that the sort does not bind itself, if a statement is not formed, or
if the inputs of its judgment do not have the constructor at all values of the
names. The sorts of a program are those that its
declarations use, the terms that are formed at the sort of such a sort, as `("Fun"
("Prop") ("Prop"))` is, and what `HashBag`, `HashSet`, `Vec` and `Multi` make of
these. The sorts of functions are among them if the program declares `Arrow`.

No earlier question can have asked for what is said about a new constructor:
what was answered stays answered, and what was refused stays refused, unless it
was read from an atom of the space that already had this constructor. A statement
about a constructor that the program has is a `tcalc:given`, and after it a
question can have answers that it did not have before. So an answer that a
session has kept (see below) goes with such a statement, and what rests on an
absence is never kept.

That a statement holds is the word of the caller, with `tcalc:extend` as with
`tcalc:given`. It answers every later question, also the one whether it holds. So a
claim of a document is asked first, or its derivation is proved, and what is
answered is given. An answer that rests on `absent` or `empty` is not given: a
later line can take away what it rests on. The type of a definition's value is
asked before the constant exists. The other way round,
`(tcalc:extend SESSION (result-sort "l" "Term") ((declared ("l") ("o"))))` makes
the question `(type ("app" ("f") ("l")) ("o"))` hold, and the value of `l` would
mention `l` itself. The session cannot see this: a rule of recursion mentions its
constructor on both sides and is right.

The verdict is `checked`, `invalid`, `undecided`, `incomplete` or
`needs-obligations`. It is `undecided` where the derivation does not
say a value that its step needs, such as the member of a collection that a
parameter stands for, and in a lemma with a premise `(check (apart U V))` whose
two sides can become equal at some values of the names. It is
`needs-obligations` for a derivation that need not hold at all values of its
names, because a step reads the space, finds something absent, takes an
assumption away, or follows a rewrite in one direction (`~>`). Such a derivation can
prove a judgment without names, and it is no lemma.

Each operation has the whole budget of the program. When it ends before the
answer is known, the verdict is `incomplete`, or there is an `Error` that names
the budget where an operation has no verdict. No limit is told as a refusal, and
what a limit has ended has added nothing. The terms that were found to be formed
and the normal forms that were found stay known until terms are dropped (below), so
the same operation can come further when it is asked again. The limits that do not depend on the budget are those of a
program's text (section 1), which are an `Error` of `tcalc:open`, and three that an
operation can meet: a term that nests too deeply, one step that goes through too many
terms, and memory. The operation then answers with an `Error` that names the limit,
and the session goes on. Where the terms of the session have no room any more, each
further operation answers so. Where no memory is left for that either, the process
ends with a message.

A table is a word and grows by the entries of the `(terms ...)` list of a
derivation. A part of an entry is an earlier number of the same table,
`(of TABLE NUMBER)`, or another entry in place. `(abstract PART BODY)` is the
abstraction of `BODY` over the closed term `PART`, and `(at ABSTRACTION PART)`
is the body of an abstraction with the closed term `PART` for its variable. What
these two walk through counts against the budget. A derivation that begins
with `(terms TABLE)` takes its numbers from that table. In a judgment, a
context or a value, `(of TABLE NUMBER)` stands for an entry without loose
indices: in a question, a statement and a value `a term here has no loose index`.
Terms of any depth can be written, as entries and in place.

A document that is read record by record names terms that no later record uses.
`(tcalc:release SESSION TABLE (NUMBER ...))` says so of these entries, of all of
them or, with an `Error`, of none. What was made with them stays as it is: other
entries, lines, and the atoms of the space. The number of an entry that was
released stays taken, and to name it is an `Error`. The term itself can be written
again, as another entry. No answer depends on what was released, but for the
numbers that tell its values: a value is told by an entry that was not released,
and gets a new one if no other entry shows it.

Most of the terms that an operation makes are needed by it alone. So a session drops
terms between two operations: the next one begins with that when the terms take twice
as much memory as after the last time, and at least 16 megabytes. What stays is what
the session holds: the terms of the program, the constructors that were added, the
entries that were not released, the lines, and the atoms of the space. So the memory
of a session follows from what it holds and not from the number of its operations. No
answer changes by it, nor the number of an entry or the name of a variable.

A question drops terms, too, while it is still open. When it is in the queue, each of
its premises is answered depth first (section 1). What that leaves behind stays if it
takes at most half of what is still free of a room that all premises of the question
share. This room is twice as large as what the question has needed at one time beside
it, and at least 64 megabytes. If it takes more, the terms that were made for this
premise alone go at its end, and with them the questions that have ended on the way. The
premise stays with its answers, and so does what it has left to the queue.

A premise can take long, and what it asks ends again and again. So terms go while it is
open, too, each time that it has made as many as were needed the last time, and at least
256 megabytes. All that is open stays: the questions, those whose answers they go through,
and the values that their inferences have so far.

The questions that are gone are as if nobody had asked them:

- No verdict changes. A question that has ended has exactly the answers that are derived
  (`kept_iff_derives` in `WellModedInferences.lean`), whichever of the others are still
  known. So whoever asks one again that is gone gets the same answers. This is about the
  calculus. That the program drops only what nobody holds any more is not proved. It is
  tested: with a room of nothing, each term goes that may go, and all questions of the
  examples and many random ones have the same answers, word by word
  (`tests/tcalc/check_question_terms.py`).
- The budget pays for each question once. What a dropped question has used comes back, and
  what an operation has to find again of the terms that were formed costs nothing. All that
  comes back is at most the budget once more, so a question without an end still comes to
  the end of its budget. But when it is a matter of whose turn it is, these units have been
  used, or an inference without an end would take the turn of the others for so much
  longer. So one with an allowance pays for what it asks again, and another one can have
  its turn earlier. That can change what is found first, and how many units a question
  takes, but not what is derived.
- So the smallest budget that is enough can depend on the room. Mostly it is smaller where
  terms go. But turns can come at other times as well, and then something that was under way
  is done again. In 48 pages that are made for this, with a room of nothing or a small one,
  it depended on the room from about half of what is enough where all terms stay up to a
  good fifth more. So with a budget that is hardly enough, one room can give `incomplete`
  where another one gives the verdict. The verdict is the same in every room. In the
  default one there is no difference as long as a question has made less than 256
  megabytes. Answers that the session has kept from earlier questions (below) go as well.
  To find one of these again takes as many units as in a session that has just begun.
- The work stays within a constant factor. A sample of the questions that go tells how
  much is done again, in steps and in terms that are made. When that is more than a
  quarter of all that went and of what fills the room, the room doubles until it is so no
  more.

So the memory of a question follows from what it needs at one time, and not from the time
that it takes. While a premise is open there is at most twice as much as it needs, beside
what earlier premises have left, and the room for that is twice as large again. In all
that is at most six times as much as is needed at one time, unless the question is small
or its room has doubled. One thing is outside of this: what a premise leaves that has made
less than a 32nd part of all terms stays until the question ends. So a question in the
queue that asks a long row of such premises takes the more memory the more there are.

In `gf3-matrix-product`, a file for Lean's kernel, one premise alone makes 1,160 megabytes
of terms, and the next one as many. Terms go four times while each of them is open, about
200 megabytes each time. So there are 790 megabytes at the most. If terms went only at the
end of a premise, there would be 2,350.

A session also keeps what its questions need to know of the inferences and lines, such
as which of them can conclude what. So a question or a proof costs no more among many
lines. What a derivation assumes is no line any more when the derivation has been
checked, and nothing stays of what was found out about it.

It keeps answers, too: of a question without unknowns, and of those that it asked on the
way, that there is none, or the only one, or the first one where that is enough. They
serve the next questions until terms are dropped, as long as no line, no constructor and
no atom comes or goes that can be for one of these questions. What rests on an absence is
not kept, since a line that no question has asked for can leave an absence undecided. For
its budget a question with a kept answer counts like one that the same search has asked
before. So a session can decide a question with fewer units than one that has just begun.
What stays open with kept answers, or comes to a limit other than memory, is asked once
more without them. So no verdict gets worse by what was asked before, and a limit is told
each time. But an inference also needs less of its allowance, so another first answer can
come than in a session that has just begun. With `CETTA_CHECK=tcalc.shortcuts=reference`
nothing is kept.

What a caller has from one operation to the next stays right: the session, its tables
with the numbers that were not released, the labels of its lines and its constructors.
A program in MeTTa has nothing else. A program in C can also have terms (`TcTerm`), of
the table that it gives to `tc_judgment_session_open`. So such a session drops nothing
until the program allows it with `tc_session_drops_terms`. From then on a term that is
new, or that an operation has told, is known only until the next operation begins.
`tcalc_session_open`, which the operations above use, makes the table itself and allows
it. For tests, `CETTA_TCALC_SESSION_ROOM` is another number of bytes than 16 megabytes,
and a question has four times as much. With 0 terms are dropped whenever that may be,
and with `CETTA_TCALC_POOL_STATS=1` a session prints at its end how often it has dropped
terms.

An entry can leave out what sorts show. `(construct HEAD PART ...)` is a
constructor of the program with these parts and with each field that the sort of
a later part shows. With

```text
(telescope "Ap" (Pi "Sort" (A. (Pi "Sort" (B. (Pi ("Fun" A B) (f. (Pi A (x. (result B))))))))))
(telescope "c" (Pi "Sort" (A. (result ("Fun" A ("Prop"))))))
```

`(construct "Ap" 5 7)` is `("Ap" A B f x)`: the sort of entry 5 shows `A` and `B`.
No part of `"c"` shows its field, so it is written `(construct "c" 1)`. The sort of
the whole term shows it in `(construct-at 3 "c")`, where entry 3 is `("Fun" A
("Prop"))`. The head is a word or a text, as in the program. `(name N SORT)` is the
name `@N` with its sort, `(bound N SORT)` an index with its sort and `(lam SORT
PART)` an abstraction with that of its variable. A part of
another sort than the program declares is an `Error` with both sorts, and so is a
missing part, or one too many. A judgment with such an entry is checked as any other
one, so the sort that a variable comes with here decides nothing.

A `QUESTION` is a judgment or `(sequent CONTEXT JUDGMENT)`, with all arguments
of the judgment or with its inputs alone. The verdict is `answered`, `refused`,
`incomplete` or `undecided`. There is an `ANSWER` for each way to fill the
outputs that the question leaves open, with a part for each of them: the number
of an entry of the table, or `(of TABLE NUMBER)` when an entry of another table
already shows the value. The list `(terms TABLE FIRST ENTRY ...)` has the
entries that are new, in the notation of `tcalc:terms`. An entry shows its value
when it is written with the value's own parts, so an entry `(of ...)`,
`(abstract ...)` or `(at ...)` does not, nor one with the sort of a variable, nor one
that leaves out a field. Two parts are the same exactly when the
values are. A command answers in the same form with a part for each atom that it
publishes, and its verdict is `published`, `refused`, `incomplete`, `undecided`
or `stale`. An argument of another sort than the mode of the command says is an
`Error` here, as an ill-formed question is. In a program with `(space set)` an atom
that is there already has its part in the answer and is not put again, and a
derivation can cite it at every place where the program has it. Neither says how
the answer was found. For that there is `tcalc:command` with a question
`(derive ...)`.

`tcalc:refusals` tells why a question is refused. The search for an answer asks the
premises of the inferences, and these questions ask others. Every one of them that has
no answer is told once, with its inputs alone: `(J PART ...)`, or
`(sequent (context (binding NAME SORT) ... (given (J PART ...)) ...) (J PART ...))` if it
has assumptions or names with a sort. The question itself is one of them if it is refused,
unless it names an output and another one can be derived. What an `absent` or `empty` premise asks
is told as well, although such a premise holds where its question is refused. A question
that is still open is not told, because the budget was used up or because an inference for
it stayed undecided. In a program that reads texts a question is about a place of the
text, and the farthest place of all refused questions is the one where the text goes
wrong. An answered question can have refused ones behind it, too, from the inferences that
were tried and did not lead to an answer. This operation looks for everything anew, also
where the session knows the answer already.

`tcalc:submit` is for a text that the caller has not read. It is exactly one of
three forms: `(terms TABLE FIRST ENTRY ...)` with the table that the caller
names, `(lemma LABEL DERIVATION)`, or a derivation of the caller's judgment.
The caller writes `()` for the judgment when no proof is expected. No text can
make a line that is taken as it stands.

```metta
!(bind! &logic (new-state none))
!(change-state! &logic (tcalc:open
   ((budget 10000) (step one) (native-binder lam)
    (result-sort "P" "Sort") (result-sort "T" "Sort") (result-sort "a" "P")
    (telescope "p" (Pi ("P") (x. (result ("T")))))
    (telescope "q" (Pi ("P") (x. (result ("T")))))
    (mode ok (in 0) (out) (sorts "T"))
    (family ok ok)
    (infer PQ (($x ("P"))) (ok ("p" $x)) --- (ok ("q" $x)))) ""))

; every P has p, and what follows from that for one of them
!(tcalc:given (get-state &logic) every-p (sequent (context (binding @0 ("P"))) (ok ("p" @0))))
!(tcalc:lemma (get-state &logic) every-q
   (derivation
     (inference (sequent 0 (arguments ("p" @0)) (context (binding @0 ("P")))) (line every-p @0))
     (inference (sequent 0 (arguments ("q" @0)) (context (binding @0 ("P")))) 0 (parents 1))))
!(tcalc:prove (get-state &logic) (ok ("q" ("a")))
   (derivation (inference (sequent 0 (arguments ("q" ("a"))) (context)) (line every-q ("a")))))
```

The last three answer `(given every-p)`, `(lemma every-q checked)` and `(proof checked)`.
With a judgment `(mode type (in 0) (out 1) ...)` in the program,
`(tcalc:ask SESSION t (type ("f")))` answers
`(asked answered (terms t 1 "to" "o" (app "@tuple" 2) (app "@tuple" 1 3 3)) (4))` when the
type of `f` is `("to" ("o") ("o"))` and the table is new.
`tests/tcalc/sessions.metta` has each form beside a wrong one.

Files of other provers are checked in sessions, each with the definition of its logic:
Lean's exports (`docs/lean_export_check.txt`), Dedukti's files (`docs/dedukti_check.txt`),
Megalodon's documents (`docs/megalodon_check.txt`), HOL Light's theorems
(`docs/hol_light_check.txt`) and MM0's libraries (`docs/mm0_check.txt`), all by programs in
MeTTa. `make test-tcalc-libraries` checks small ones and changes that make them wrong, and
`mk/proof_libraries.mk` says how to check a whole library.

## 10. Rewrite modules read by demand

A rewrite module (a GSLT language definition: sorts, constructors and rewrites with premises,
read by the module reader of section 11, its theory applied to no arguments) is a tcalc program
through `lib/tcalc_modules.metta`:

```
!(import! &self "lib/tcalc_modules.metta")
!(tcalc:module-write "tests/rulec/lambda/Lambda.module" "Calc" "lambda.tcalc")
```

A judgment is a constructor heading a left side. A rewrite `L: P1 .. Pn |- J(p) ~> r` is read call by
value, as rulec reads it: a call nested in an argument or in `r` becomes a premise of its own with a
fresh target, innermost first and left to right. Its reading uses three kinds of atom:

| atom | meaning |
|---|---|
| `(demand J(v))` | the call `J(v)` is asked |
| `(value J(v) w)` | the call has the value `w` |
| `(L/i J(v) t1 .. ti)` | rewrite `L` has matched the call and its first `i` premises, with those targets |

and, per premise, a rewrite that asks the premise's call (`L/i.ask`) and one that reads its value
against the target (`L/i`); a relation query `R(a)` is read as the atom `(R a)`, which the program's
atoms supply. A run starts from the calls asked and the relation's atoms.

Every rewrite of a reading only reads and makes, over a set store: `Propagates` in
`RuleSyntax/SetStoreSyntax.lean`. From a ground seed every step size therefore reaches one completed
outcome (`completed_outcomes_agree`, `RuleSyntax/SetStoreOutcomes.lean`), which holds each call asked
with every value its rewrites give it. A call asked twice is one occurrence, so a cycle of calls ends:
a call with no finite derivation has no value.

An invalid source declaration returns `(gslt:invalid REASON DETAIL)`.
For a well-formed source outside the demand interpretation, the original
`tcalc:module-text` or `tcalc:module-write` call remains symbolic. A write
leaves the destination untouched. These cases include
- equations in the core, and a binding annotation;
- a premise or term form other than calls, relation queries, variables and constructor applications;
- a rewrite that uses a variable before a read binds it (in tcalc a variable only a make mentions is a
  fresh unknown);
- a relation named `demand` or `value`, or named as a stage `L/i` of a rewrite. A relation's atoms sit beside
  the reading's own, so its query would read them.

In Lean (`RuleSyntax/ModuleReading/`, for modules whose calls are already flattened):
- **Every rewrite of a reading only reads and makes** exactly when the module is range-restricted
  (`readRule_propagates_iff`).
- **The closure from a call and the relation's atoms** holds:
  - `(demand C)` exactly for the calls demanded (`demandRow_mem_closure_iff`);
  - `(value C w)` exactly when `C` is demanded and the module derives `C ~> w` (`valueRow_mem_closure_iff`).
- **Runs.** Every disciplined terminal run ends there (`terminal_run_rows`). A terminal run exists
  exactly when finitely many calls are demanded, each with finitely many values (`exists_terminal_run`,
  `finite_of_terminal_run`).
- **At most one value per call** when the rewrites are exclusive and every relation query's variables are
  already bound (`derives_functional`, `valueRow_unique`).

**rulec and the reading.** rulec compiles a judgment to C when its overlapping rewrites are resolved,
which makes it a function: at most one value per call. The reading is the module's own relational
semantics, so it is the reference the compiled code must agree with:

* where rulec compiles, the call's one value (or none) is the reading's;
* where the rewrites give a call several values, rulec refuses the module, and the reading shows them
  (`choice.module`: `toss` has two values);
* a relation whose query binds a variable, with a cycle (`reach.module`), runs in the reading; rulec
  does not compile it.

`test-tcalc-modules` (`tests/tcalc/modules/run.sh`) checks the readings and refusals, and runs rulec's
compiled lambda client against the reading on its 21 cases. The reading of the Megalodon kernel is
asked 9 recorded calls about a theory and 13 recorded proof checks. That reading is checked in
(`megalodon_kernel.tcalc`), and its first line names the digest of the module it is a reading of. The
text of the module is in MeTTapedia's history: commit `adf800a16` has it as
`metta/gslt/module/MegalodonKernel.module`. `make tcalc-modules-regenerate MEGALODON_MODULE=...` makes
the reading again. A judgment the module means as a function but whose rewrites are not shown exclusive
needs a declared choice; none is the reading's default.

The reading by calls reads a judgment as a function, as rulec does. A GSLT module's own meaning,
its rewrite steps modulo its equations, is the program of section 11.

## 11. Compiling a GSLT module to space transforms

Import `lib/tcalc_gslt_transform.metta` and call
`(gslt:compile-transform PATH THEORY LIBRARY)`. The command-line entry
uses the same compiler.

```sh
./cetta --lang petta --no-results tools/compile_module.metta lambda.tcalc tests/tcalc/modules/gslt/FullLambda.module FullLambda
```

The result `(Compiled RULES FRAMES TEXT)` contains a space program.
The compiler lowers each supported inference or contraction to a
transform, and each permitted context to a transform that carries the
return address. The two counts distinguish rules and context frames.
Unsupported source declarations give a diagnostic before writing a
program. A client sends an atom with a continuation and observes the
replies at that continuation.

* An ordinary judgment consumes `(goal (J INPUT $r) (@ (answer $r)))`.
  Its premises run in order, sharing their variables with the reply.
  A `fresh` premise extends the lexical environment. The return step
  unifies the result under the same binders, so a local name may
  occur in a returned abstraction but cannot escape as a free value.
  An input can be open. A later premise can supply the value used by
  an earlier comparison, so the comparison waits for that return.
* On pure search pages where the declared modes establish that every
  positive premise receives closed inputs and returns closed fields,
  rules with leading tests can also use a supplied-input projection.
  For instance, `(goal (J INPUT) returns (a. (b. (@ (answer (a b))))))`
  asks a judgment with one input and two outputs. A receiver waits for
  the input to close, introduces two local slots and applies the
  continuation in declaration order. The same source clauses run and
  can check their inputs before recursion. Attached observations must
  also supply closed values. The PeTTa and HE document readers use
  this entry for the three outputs of `runs`.
  The PeTTa comparison tracks a deliberate exit separately from
  an evaluation fault. The guest records `Exited` in its world.
  The native `--run-observation` stream records an optional
  `process_exit` object on the final event, giving the query,
  requested code, output delivery and cleanup status. The affected
  query keeps its incomplete frontier. A fuel cut leaves the comparison
  undecided, even if it gives the same operating system exit code.
* A negative call waits for closed inputs and tries the clauses of its
  judgment. Ordinary calls and negative questions share each clause body.
  A head mismatch skips to the next candidate. If a later premise
  fails, the search starts again with the original inputs and the next
  sequence of choices. The new attempt has its own output variables.
  Finding a proof defeats the negative premise. Only exhaustion of the
  alternatives lets the caller proceed. Only direct negative calls need
  restart entries. Only judgments reachable from them need offer rules
  and a clause for each head mismatch. A cycle or budget limit leaves
  the question open.
  On these closed searches, a clause index can omit heads of a
  different operation or arity. Wildcard heads stay in order with the
  matching ones. A first premise with no output fields can run a nested
  search when its inputs are closed. If the search fails, the caller
  can skip the clause. If it succeeds, the caller keeps the untried
  alternatives. Two proofs with the same empty output may have
  different labels and prices. Later failures can revisit either
  proof using the saved choices. An open subgoal still needs every
  potentially unifiable alternative.
* For a space presentation such as `examples/IterPoll.module`, the entry
  uses the space compiler. The room's rows are the input atoms. Absence of
  a member becomes an `absent` check only after checking the complete
  membership definition and the snapshot of the room it asks about.
* One rewrite consumes `(focus "Term" (e. TERM) (r. (@ (answer (@apply r unit)))))`.
  The sort is the sort of the subject. A context moves the focus to its
  selected field and composes the continuation with the enclosing constructor.
  At a binder it extends the environment `e` with that parameter. Returning
  from the field rebuilds the binder around the replacement.

The example above gives one beta transform and three context transforms.
The following request returns `(answer ("Ok"))`.

```lisp
(focus "Term" (e. ("App" ("Lam" (x. x)) ("Ok")))
       (r. (@ (answer (@apply r unit)))))
```

A branch that stops at a focus or a goal has returned no answer. Exhausting
a budget leaves the search incomplete. A step premise or a declared
single-step judgment calls the same focus. Its reply is unified under
the original scope. The observers `gslt:focus-successors` and
`gslt:focus-ends` distinguish a stopped branch from a normal form by
recording which input values actually have outgoing steps. A budget
cutoff gives `unfinished`.

The compiler reads alternative formations at their own sorts.
Closed constructor presentations can implement involutions, diagonal
contractions guarded by a reflexivity judgment and deletion of a marked
bag item in the presence of another item with ordinary transforms.
`tests/tcalc/check_purse_layers.py` exercises these cases. Arbitrary
equations, hypothetical premises, tabled search and proof replay
still need separate treatment.

### Names in compiled rules

A captured parameter that omits a binder in its dependency list cannot
use that binder. This is how `examples/Secrets.module` tests scope
closure. Residual free-name tests traverse the declared constructors and
the explicit `Free` leaves. A binder is opened with a closed neutral
argument. For a fixed name the test on every member of a bag is the
test on the union of their supports.

A module can declare the provider of an external relation with one input
world and one rigid output in its presentation.

```
Strategy Supply for Allocation { Given { FreshAtom(world, _); } issue: FreshAtom; }
```

`tests/tcalc/modules/gslt/RhoWithNew.module` applies this to a theory
parameterized by the ordinary ρ calculus. The two allocating rules use
`fresh` and apply the source binder to the resulting atom. The world
records the name. The issuer lives for the execution, including the
continuations of that execution. A fresh channel cannot match a public
quotation. Sending its dereference on a public channel allows the
receiver to recover the name by quote cancellation. An isolated
dereference of a rigid name remains neutral. See
`tests/tcalc/check_transform_steps.py` for both disclosure cases.

### Charging a request

`gslt:prices` takes the result of `gslt:compile-transform` and an action
list. The empty list returns the original program unchanged. For example
`(gslt:tuple-list ((inferences (purse 1)) (inferences (bill 1))))`
charges and records one unit per inference firing. A committed prefix
pays again on replay. A head mismatch costs no inference units. Other
policies can select a transform by name or require a reusable right.

An account groups the request and its continuations under a closed
identifier. Provide one purse per identifier. `gslt:fund` builds its
balance and `gslt:topup` supplies credit for a paused request. A large
fee uses compact syntax and work proportional to the amount deducted.
The compiler checks whether a rule could observe or modify the added
resources. See `tests/tcalc/check_prices.py` for the supported profiles
and the isolation checks.

`make -j test-tcalc-scripts`, a part of `make test-all`, runs every script
`tests/tcalc/check_NAME.py` and every suite `tests/tcalc/modules/NAME/run.sh`
as a target of its own, `test-tcalc-script-NAME` or `test-tcalc-suite-NAME`,
with its output in `runtime/tcalc/scripts`. A script is called as
`check_NAME.py CETTA WORK`, so a new one runs without being named anywhere.
What some need beside that stands in `native/tcalc/build.mk`. Where modules of
MeTTapedia or another checker are missing, the script or the part that needs
them is reported as `not available here`, which is no pass. The targets use the
adjoining MeTTapedia checkout. Set `METTAPEDIA_LEAN_ROOT` to its
`lean/mettapedia` directory for another checkout.

Run `make test-tcalc-gslt` for the same scripts and to compile the module
corpus, check the selected observations and replay their witnesses. Results go
to `runtime/tcalc/gslt-corpus/coverage.tsv` by default.
`make test-tcalc-gslt-strict` adds `--require-complete` and fails on
every recorded presentation gap and disagreement between readings.
The full strict run also writes `grammar.tsv` beside the coverage ledger.
It checks both copies of the grammar and records which corpus and
example files exercise each production. Each row points to the reader,
native implementation, a related executable check and a Lean reference.
A syntax hit alone gives no evidence that a rule has fired.
Both targets fail on any unexpected result or failed authored suite.
The `TwoVisits` suite checks both host dialects with one, two and four
workers. It tests budgets, receipts and passive cost measurement. Build
with `ENABLE_PRIME_CAUSAL_RECEIPTS=1` to include history recording. A
history can report `Incomplete` independently of a successful proof.
For a direct run of the four-stage example, use
`./cetta --lang petta examples/tcalc_two_visits.metta` at the repository root.

The proof suites check authored rules on proof objects exported by their
source systems. In a regular run each missing stock checker is reported as
`not available here`. The strict run requires them. For long proofs the inference
interpreter can propose a shared derivation. The original compiled
rewrites check the proposed result with its exact ordered premises.

Run `python3 tests/tcalc/check_lean_gslt.py ./cetta MODULE WORK` with
`MODULE` pointing to `metta/gslt/module/LeanLogicFixtures.module`.
Seven source claims exercise type synthesis and checking. The two
views of typed equality share the same 17 inferences. CeTTa reads each
shared derivation against its original conclusion and a changed type.
The test compares its three arguments with the source, accounting for
the spelling of bound names.

The declaration test compiles the Kernel theory and its Answers strategy
from `LeanComputation.module`. It presents 18 definitions and theorems
with their universe parameters and nine inductive or quotient blocks in
dependency order. Omitting the recursor used by addition invalidates its
use. An unused recursor can be absent from an export. Other controls
change types, repeat declarations, remove dependencies, and distinguish
a search cut from a refusal. Ten invalid source files exercise Lean's
own diagnostics. Four ill-typed declarations are tested independently
in both systems.

Pass `--curriculum` to check the 16 chapters in order, or repeat
`--chapter NN` to select them. The stock compiler and leanexport read
the source declarations. The resulting inputs flow from Lean to CeTTa.

For a higher-order program that produces evidence as it evaluates Lean
terms, build `leanEvidence` in the MeTTapedia Lean package. From this
checkout run

```sh
python3 tools/lean_evidence.py ./cetta "$METTAPEDIA" INPUT.ndjson
```

`INPUT.ndjson` may be `-` for standard input. The producer's
`lib/lean_export.metta` reads shared term references. The evaluator
`lib/lean_evidence.metta` opens two bodies on the same fresh variable,
uses expected types under binders and unfolds a head only when needed.
Each successful comparison supplies a reference to its justification.
At the end of one judgment `lib/lean_packets.metta` indexes the graph
by numeric address. It visits the reachable nodes in premise order and
publishes each once, with its premises at earlier addresses. Unused
alternatives stay out of the evidence. A step that was proved in an
outer scope is cited inside by a weakening, and a step of an earlier
graph by its address there, so each fact is published once. The graph
for a single judgment can still be large.

The level judgment compares universe values at all assignments. This
can differ from the conversion procedure in a particular Lean release.
For `A : Type` and `B : Sort u`, the product `A → B` lives in `Sort u`
since `imax 1 u = u`. The producer emits the original levels in the
proof. For `A : Sort (max 1 u)`, the analogous identity still holds
pointwise. Lean 4.36 rejects the application to a predicate on `Sort u`
in the universe test, while the authored checker and the independent
MM0 translation accept it. The higher-order evaluator can decline a
conversion even when replay of a supplied proof succeeds.

The reader checks each graph against the declaration, its local scope
and previously admitted facts. Theorems require a proof of formation
and a proof of typing. Let annotations have their own typing
obligations. A field projection supplies its receiver and the
constructor telescope through that field. The reader checks the
dependencies, substitution of earlier fields and restrictions on
projections from propositions. Projection reduction and structure eta
are steps as well.

The admission check recomputes supported inductive blocks. It retains
each constructor's declared domain, including optional defaults. The
local variables in the recursor use the types with binder annotations
removed. The exported recursor and its equations must match exactly.

Numeric literals need the admitted `Nat` block, and text needs a
declared `String` whose constructor form is typed. A step gives the type
of a literal, exposes one constructor of it, or computes an operation.
The reader computes the value again. An operation is licensed by its
defining equations in the environment, or by a family of role proofs in
the packet, as for division. Its name licenses nothing.

With `--policy open` additional axioms are reported as assumptions.
The default policy declines them. `CHECKED` describes a prefix.
`VERIFIED` requires the entire export and the completion record.
Exit 1 identifies an invalid input, 2 an unanswered question, and 3
an execution error.

Add `--mmb NEW_DIRECTORY` for optional MM0 output. With `mm0-rs`
and `mm0-c` on PATH, this compiles the fixed library, appends each
claim's proof and checks the finished binary against public statements
derived from the input. The independent proof check relies on the
world facts in those statements. Rechecking admission and the licenses
still requires the export. The binary is finalized at end of input.
Keep the public specification and the application graph with it. An
MMB digest identifies the proof bytes. Renaming an uncited theorem
can change the specification's label and leave those bytes identical.
Graph replay compares the declaration name with the source.
The command reports the number of new public claims. An export that
only declares an inductive type can pass admission with zero such claims.
In that case stock MM0 checks just the library.

The reader forms each public statement before requesting its proof.
If that statement already needs more than 55 bound variables, binary
export declines at once. Graph replay without `--mmb` can still proceed.
A proof may need additional temporary variables.

Receipts are proofs in the theory `metta/mm0/lean/natops.mm0`. To check
one against the export, run
`arenaMM0 --natops --replay-claims NEW_DIRECTORY/proof.mmb INPUT.ndjson`.
Use the same leading `--natops` on `--check-license` and on the
independent statement generator.

Run `python3 tests/lean/check_evidence.py ./cetta "$METTAPEDIA"` to test
live input and altered evidence.
For the Arena tutorials, build `arenaMM0` alongside `leanEvidence` and
run the following with a tutorial archive and the Transform verifier.

```sh
python3 tests/lean/check_evidence.py ./cetta "$METTAPEDIA" \
  --tutorials "$ARENA" --mmb-tcalc "$TCALC/mmb_tcalc"
```

With the full small archive, replace `--tutorials` by `--beyond-tutorials`
to measure its other 97 histories. An optional `--timeout SECONDS` sets
the time per live run including proof emission. The report counts
timeouts separately. Checking a completed proof with independent
implementations is outside this timing.

Add `--bench 11` to time tutorial 013 on the same input with the
toolchain's `leanchecker` and the live evaluator. With `--mmb` or
`--mmb-tcalc`, the test also times writing an MMB against a precompiled
library and checking the resulting proof separately with `mm0-c`. Each
measurement includes process launch. Wall time includes waiting for the
machine. The separate CPU median counts user and system time in the
child processes. Every measured graph and proof must match the
independently checked run.

Run `make test-lean-computed-controls` to exercise admission of
declarations, names, axioms, quotients and literals.
`make test-lean-computed-controls-nested` adds nested families and
telescopes. Both use the compiled checker. The output separates
declarations admitted, assumptions used and declarations set aside.
A separate client policy can require a closed result.

Run `python3 tests/tcalc/check_typed_calls.py ./cetta MODULE WORK`
with the same fixture module as the equality suite. Each proof of
transitivity in the long example uses the previous judgment twice.
A changed parent or a different inference invalidates the proof.
The typed examples include open terms, dependent let expressions,
function and argument conversion, projection and recursion. The
arithmetic inputs include the operation families in
`metta/gslt/examples/LeanLiteralClaims.json`. Use `--operation add`
to select a family. A separate question asks for zero shifted left
by 2^64 places. No power of that size needs to be constructed.

The OpenTheory suite checks linked articles.

Run `python3 tests/tcalc/check_opentheory_gslt.py ./cetta MODULE WORK`
with `MODULE` pointing to `metta/gslt/module/OpenTheory.module`. The
default run checks the first seven base articles. Add `--require-complete`
for all 95. Use `--poly` for the Poly/ML executable and `--opentheory`
for the stock source checkout. The reader records each primitive inference
and definition. Transform checks the ordered premises under the declared
signature and grants. An imported theorem must already have been exported.
The writer retains the original binder spellings, since a constant's
definition in OpenTheory records them. Stock OpenTheory rechecks the
regenerated articles and compares every export and its axiom support.
`WORK/status.json` distinguishes replay in progress, independent readback
and a finished check.

`check_opentheory_controls.py` runs the standalone articles. It reports
stock reader and export refusals separately from refused primitive calls.
The typed substitution rule checks the type of every replacement, even
when the variable does not occur in the input theorem.

The modules `HOLLogic`, `MegalodonLogic`, `MM0Logic`, `DeduktiLogic` and
`LeanLogic` in `metta/gslt/module` say what holds in each logic. The
corpus derives a few statements from each of them, replays every receipt
and requires that the receipt does not prove a changed statement. The
statements are in `tests/tcalc/direct_cases.py`. To check one module, run

```sh
python3 tests/tcalc/check_transform_corpus.py ./cetta "$METTAPEDIA/metta/gslt" WORK --only 'module/HOLLogic'
```

Such a module gives no strategy for a proof. A question can suggest a
term that only the premises mention, for example the middle term of an
equation by transitivity. A true statement that the search does not
find stays open. The modules `HOLProofs`, `MegalodonProofs`, `MM0Proofs`
and `LeanProofs` say what checking a proof involves. The corpus asks
`DeduktiProofs` for its answer to each form of term. The document readers
of `docs/proof_engines.txt` run none of these modules.

Direct compilation, theory maps and transitions between stages all use
`gslt:read-presentation`. It reads the sort parameters of the selected
theory, assigns distinct names to repeated rule labels and resolves
binder occurrences. A written constructor fixes the collection operation
even when another operation has the same result and element sorts.
An unqualified literal uses the constructors visible when its rule was
declared. Applying or joining theories preserves those choices by origin.
For a given collection kind and element type, `![bare]` gives priority
to the marked constructors. If several unmarked constructors still fit
an unqualified endpoint, name the intended constructor. A structural
field such as the argument of `Store : HashBag(P) → Data` still takes
an ordinary bag, even when several constructors accept bags of `P`.

Use `(gslt:read-module-in by-sort PATH THEORY LIBRARY)` to inspect the
presentation and `(gslt:transform-object-at LANGUAGE TYPE FREE-TYPES PATTERN)`
to render an object at an expected type. An empty `FREE-TYPES` list is
`LNil`. A parameter declared with a binding telescope opens its arguments
in declaration order. A field of ordinary function type can receive
a function value directly.

A proof presentation can also declare `Judgments` and `Inferences`, as in
`tests/tcalc/logical_framework/dependent.module`. The compiler emits one
`infer` for each inference and preserves the declared judgment ports. A
`fresh x:Expr in { ... }` premise opens a binder once for its whole block.
Inside `with typing(x,A) in { ... }`, premises may cite that local typing
fact. The apply form `?b[x]` instantiates the contextual variable `b` at `x`.
An inference can ask for a declared equation with `[Expr] A == B`, or one
proper step modulo equations with `[Expr] A ~> B`. Write `[Source, Target]`
when a proper step connects different sorts. The inference supplies both
endpoints from its inputs or earlier premises. Each successful request
records a `prove` premise whose claim can be checked with `read-proof`.

The premise `not listed(n)` holds if the judgment `listed` has no answer for the
input `n`. The outputs are left out. Where the judgment has a notation of its own
each of them is written `_`. So a table can end with a default:

```
Judgments { listed(Name) -> (Kind) ::= _ ∈ _; kindOf(Name) -> (Kind); }
Inferences {
  Listed: if n ∈ k then kindOf(n, k);
  Default: if not n ∈ _ then kindOf(n, (Other));
}
```

`Default` becomes `(infer Default (($n "Name")) (absent (listed $n)) --- (kindOf $n ("Other")))`.
What is assumed around the premise counts, and a search for `listed` that does
not end leaves `kindOf` undecided. Two uses would never be decided, and the
compiler refuses them with the names of the inference and the judgment: nothing
before `not J(a)` gives `a` a value, or `J` leads back to the judgment that asks,
be it through steps, equations or their conditions.

Rewrites and equations take `not listed(n)`, `[Name] a == b` and `[Name] a /= b`
as conditions, too. Each of them asks a judgment that the compiler adds, here
`(infer not:listed (($index0 "Name")) (absent (listed $index0)) --- (not:listed $index0))`.

Judgments compare terms as they are written. With an equation `a = b`,
`not named(b)` holds although `named(a)` does, unless an inference of `named` asks
for equal terms itself. And an inference should know the inputs of what it asks.
If `edge(p, q)` with an unknown `q` stands in an inference of `reached`, declare
`edge(Place) -> (Place)`. With `edge(Place, Place)` a path is still found, but
`not reached(a, c)` can stay undecided. `tests/tcalc/absent_judgments.module` has
theories for all of this, and `make test-tcalc-script-absent_judgments` compares
random ones with their least models.

The compiled inference declares the names that the module leaves out, those that it
declares first and then the others in the order in which they stand. If a later theory
brings a constructor with such a name, the inference has to declare the name, and the
compiler says so. A declaration can say less than the places. If `Basic . Atom ::= Basic`
has no word, `ClashLeft(s:Basic): clash(s, ...)` speaks of basic atoms, and without the
declaration it speaks of all atoms. `make test-tcalc-script-undeclared_names` takes the
declarations of other modules away and finds them again.

`Judgments { reductions(Expr) ~> (Expr); }` gives the step relation a
callable name. A premise `reductions(t,u)` asks for the results at `t` and
binds `u` to each answer. With `==` in the declaration, it reads the
equation class at the input sort. With `~>*`, it reads all reachable
destinations. An empty path returns the input. Equations can change its
representative, but only a proper rewrite can change the sort. The generated
modes use `(observe ~>)`, `(observe =)` and `(observe ~>*)`.
Calls with the same input
and scope share a request. Each answer has a checked shape and exposes its
computational witness. An open search can yield an answer before it can
decide absence.

All three observations accept sort parameters. For example,
`hop[S,T](S) ~> (T)` has the native call `(query hop ("A") ("B") ("X"))`.
Its first two inputs instantiate the sort parameters, the last input
is the term, and the sole output must have the instantiated target
sort. `eq[S](S) == (S)` compares terms at one sort. The receiver
reconstructs both domains when it checks a receipt.

`lib/tcalc_gslt_transport.metta` exposes
`(gslt:compile-transform-route PATH FROM TO LIBRARY)`. It applies theory
`TO` to the actual value of `FROM` and follows inherited declarations by
their origins. The returned route contains both compiled presentations and
the declared changes. Use `(gslt:transport-transform-proof ROUTE CLAIM PROFILE)`
with a witnessed `prove` claim in the source theory. It replays the source
claim, maps its sorts, terms and places, and replays the image in the target.

A sort and a constructor can share a spelling. The code of the sort
follows the original declaration through an extension, even if a new
constructor takes its old display name. Proof transport follows that
same change under binders and inside premises.

At a binding site, `(binding @0 "Nat")` and `(binding @0 ("Nat"))`
give the same name the same sort. In `("Fin" ("Zero"))`, however,
the index is an object. Replacing it with the string `"Zero"` changes
the application. Sort comparison leaves the actual object in the
derivation intact.

The theory `Incoming` in `examples/RequestPaths.module` illustrates both
sort parameters and port order. The call
`(query via ("State") ("Ticket") ("Sent"))` reaches `("Receipt")` by three
rewrites. The replacement `[1,0] Save . State => Resume ...` takes each
target port from the indicated zero-based source position. The whole
binder moves from position 1 to position 0, including the permission to
rewrite its body. The list must use every source position exactly once,
with the same parameter types and binding structure. Each field in
the new declaration needs a distinct name.

A later row names the fields as they are written in the current theory.
In `Outgoing`, the row for `Await` names `current` and `next` from
`Resume`. The old names `at` and `record` are out of scope. Transport
still knows which operand came from which original position. The
binder body moves from path `1 0` to `0 0` and back to `1 0`.

Named constructor replacements may reorder ports. A bag or set can also
change its canonical order after relabelling. The route carries selected
occurrences across that permutation, using the opened scope for cut
positions. It reads the actual carrier of each collection premise and
transports its member index or ordered proofs by the same permutation.
Vector premises keep their order. Replacements that change the shape of
the carrier require a separate simulation of the source step.

A dependent field can be written with several binder names when its
declared telescope determines each successive argument. For example,
`^[i,j]."Both"(i,j)` at two ordinary products elaborates like
`^i.^j."Both"(i,j)`. A declared variadic domain keeps its own
`@bind` node and arity. Its result may mention outer variables,
but a result depending on one of the group's own variables needs an
ordinary dependent telescope. When inferring a single abstraction's
sort, the result can leave the binder only if moving it back under
the binder recovers the original indices.

#### Computing a checker of proofs from a page

`lib/tcalc_gslt_proofs.metta` exposes
`(gslt:compile-with-proofs PATH THEORY LIBRARY)`. It answers like
`gslt:compile-transform`, and the program checks proofs. Every judgment
takes a proof as its first argument and its only input. Every inference
`NAME` has an operation `"proof:NAME"` that builds its proofs. Take these
inferences of
[judgments_with_proofs.module](../tests/tcalc/judgments_with_proofs.module):

```
Equations { endo(A:Ty): (Endo A) = (Arrow A A); }
Inferences {
  Function(A:Ty, B:Ty, b:Term -> Term):
    if fresh x:Term with typed(x, A) in { typed(?b[x], B) } then typed((Fun ^x.?b[x]), (Arrow A B));
  Application(f:Term, a:Term, A:Ty, B:Ty):
    if typed(f, (Arrow A B)), typed(a, A) then typed((App f a), B);
  Conversion(t:Term, A:Ty, B:Ty): if [Ty] A == B, typed(t, A) then typed(t, B);
}
```

`Function` becomes

```lisp
(congruence "proof:Function" 0 "Ty")
(congruence "proof:Function" 1 (Arrow "Term" (Arrow "Proof" "Proof")))
(infer Function (($A "Ty") ($B "Ty") ($b (Arrow "Term" "Term")) ($proof1 (Arrow "Term" (Arrow "Proof" "Proof"))))
  (fresh ($x "Term") (fresh ($h "Proof")
    (with (typed $h $x $A) (typed (@apply $proof1 $x $h) (@apply $b $x) $B)))) ---
  (typed ("proof:Function" $A $proof1) ("Fun" (x. (@apply $b x))) ("Arrow" $A $B)))
```

The proof of a premise below a binder is a function of the bound variable
and of the proof of the hypothesis. The operation also takes the unknowns
that no answer determines in time. Here the hypothesis needs `A` before
a premise has answered, while `B` and `b` come with the answer. Give a proof
to the judgment to learn what it proves:

```lisp
(query typed ("proof:Function" ("Base") (x. (h. h))))
; (answer typed (arguments ("Fun" (x. x)) ("Arrow" ("Base") ("Base"))) ...)
(query typed ("proof:Application" ("proof:Function" ("Base") (x. (h. h)))
                                  ("proof:Function" ("Base") (x. (h. h)))))
; (queried typed refused)
```

In the second proof the function wants an argument of type `Base`, and the
argument has a function type. `(query (typed PROOF TERM TYPE))` asks whether
the proof has the given statement.

A proof by `Conversion` gives only the type `B`, and the checker searches for
the steps from `A` to `B`. `(gslt:compile-with-recorded-equality PATH THEORY LIBRARY)`
makes equality a judgment `==` with inferences of its own, so that a proof
states each step. An equation `E` gives `==:by:E`, an operation `F` gives
`==:in:F` from equal arguments to equal results, and `==:refl`, `==:symm`,
`==:trans` and `==:apply` hold at every sort. The proof of `Conversion` then
takes a proof of the equality:

```lisp
(query typed ("proof:Conversion" ("proof:==:symm" ("proof:==:by:endo" ("Base")))
                                 ("proof:Function" ("Base") (x. (h. h)))))
; (answer typed (arguments ("Fun" (x. x)) ("Endo" ("Base"))) ...)
```

A page that the compiler refuses has no checker, and some pages with a
program have none. A condition of an equation or a rewrite has no place for
the proof of a judgment, a computed judgment has no inferences to prove it,
no proof shows that a judgment has no answer (`not J(a)`), and equations that
a `Formation` judgment restricts do not hold for all terms. With recorded equality the condition of an equation may ask a
judgment, and rewrites, distinctness and collections are refused. Each
refusal names the declaration. `make test-tcalc-script-judgments_with_proofs`
checks both translations in HE and PeTTa.

#### Computing the premises of a page

A page says when its judgments hold, and leaves open how to find out.
`Conversion` above can change a type anywhere, so a search goes through all
the equal types. `lib/tcalc_gslt_computed.metta` exposes
`(gslt:compile-computing PATH THEORY LIBRARY STRATEGY)`. It reads the
inferences of a page through a second page, which computes some of its
judgments. In
[computed_premises.module](../tests/tcalc/computed_premises.module) the
theory `Typing` gives types to terms and to small programs. Among its
inferences are

```
Conversion(t:Term, A:Ty, B:Ty): if [Ty] A == B, typed(t, A) then typed(t, B);
Definition(a:Term, b:Term -> Term, A:Ty, B:Ty):
  if typed(a, A), fresh x:Term with typed(x, A) in { typed(?b[x], B) } then runs((Let a ^x.?b[x]), B);
Annotation(a:Term, A:Ty): if typed(a, A) then runs((The a A), A);
```

`Checking` extends it by judgments that compute: `type(Term) -> (Ty)` answers
with a type, `checks(Term, Ty)` compares, and `assumed(Term) -> (Ty)` is what
is known of a variable. `Kernel` extends that by the meaning of each result,
and a strategy says how the page is asked.

```
Theory Kernel {
  Checking
  Inferences {
    AssumedTyped(t:Term, A:Ty): if typed(t, A) then assumed(t, A);
    MeansType(t:Term, A:Ty): if type(t, A) then typed(t, A);
    MeansChecks(t:Term, A:Ty): if checks(t, A) then typed(t, A);
  }
}
Strategy Answers for Kernel {
  Given { runs(p, _); inhabited(A); }
  computed: typed;
  runs: all; type: all; constant: all;
  *: first;
}
```

The inferences of the outermost theory say what is told and what the results
mean, and `computed` names the judgments that are only asked through them. The
inferences of `runs` then become

```lisp
(infer Definition (($a "Term") ($b (Arrow "Term" "Term")) ($A "Ty") ($B "Ty"))
  (type $a $A) (fresh ($x "Term") (with (assumed $x $A) (type (@apply $b $x) $B))) ---
  (runs ("Let" $a (x. (@apply $b x))) $B))
(infer Annotation (($a "Term") ($A "Ty")) (checks $a $A) --- (runs ("The" $a $A) $A))
```

A premise takes the first meaning that can be asked where the premise stands:
what the computation is given is known there, and what it answers is not. The
premise `typed(a, A)` becomes `type` in `Definition`, where nothing tells `A`,
and `checks` in `Annotation`, where the program does. The inferences of
`typed` itself are left out, and the search for equal types with them.

What a premise assumes is told by an inference in the other direction. By
`AssumedTyped` an assumed `typed(x, A)` becomes `assumed(x, A)`, a judgment
that no inference concludes. The last premise of such an inference is what is
assumed there, and the ones before it have to be assumed around it:

```
AssumedValued(x:Expr, v:Expr, A:Expr): if x ∈ A, value(x, v, A) then valued(x, v, A);
```

When all required computations are present the result is
`(Compiled RULES FRAMES TEXT)`. Otherwise the original request remains
symbolic. The file compiler only writes a complete program.
`(gslt:computing-plan PATH THEORY LIBRARY STRATEGY)` exposes
`(ComputingPlan (Compiled RULES FRAMES TEXT) LEFT)`. The candidate and
the list of omitted inferences can be inspected together. One example is
`Witness`, which asks for some term of a given type:

```lisp
(LCons ("Witness" (gslt:bad "nothing computes a premise" (judgment "typed" ...))) LNil)
```

An inference with `not J(a)` is among them if `J` leads to a judgment that is
computed or that has lost an inference. A computation tells what holds, and it can
miss an answer.

`(gslt:computing-inferences PATH THEORY LIBRARY STRATEGY)` gives the same plan as
inferences for `query`, and leaves open there what the computations can miss. An
omitted inference keeps its conclusion and has the one premise `...`, for which no
search is known. An inference whose premise became a computation is written with
that computation, and once more with `...` as `Uncovered:NAME`. A question that
meets such an inference is `undecided` if nothing else answers it, and never
`refused`. `(gslt:compile-inference-answers PATH THEORY LIBRARY STRATEGY)` writes
the inferences of a complete plan without them, so its answers are those of the
computation itself. A proof checker is asked in this form.

The words `all` and `first` say which answers a question wants of a judgment.
In the program `first` is `(first)` at the end of a `mode`. Such a question
ends with the first answer in the order of the inferences. A search that needed
another one is `undecided` and never `refused`. The constant `One` has the
types `Base` and `Arrow(Base, Base)`, and the function in

```lisp
(query runs ("Let" ("Fun" ("Endo" ("Base")) (x. x)) (y. ("App" y ("One")))))
```

accepts the second. The answer is `("Endo" ("Base"))`. With the strategy
`Hasty`, which wants one type of a constant, it is `(queried runs undecided)`.

The meanings are claims about the two theories, and the compiler takes them as
they are written. If a computation gives a type that the term does not have,
the program answers with it. That each result has its meaning is to be proved
from the inferences of both theories.
`make test-tcalc-script-computed_premises` compares the answers for many
programs with their types in `Typing`, in HE and PeTTa.

#### Reading the texts of a page

A page of syntax says which texts a category has and which tree each of them
has. `lib/tcalc_gslt_texts.metta` exposes `(gslt:compile-texts SYNTAX)`, which
writes this as a program. The program derives the tree of a text from its
characters, and nothing else reads the text. `SYNTAX` is the page as
`module:language-syntax` answers it. The production
`Plus . Exp ::= Exp "+" Exp1 ;` of
[Small.module](../tests/proof_checkers/texts/Small.module) has inferences like

```lisp
(infer "Plus 10.2" (reads "Exp" (token "Name" $b $x $r) $p1 $t0) (word-at "+" $p1 $p2)
  (reads "Exp1" $p2 $e $t2) (follows "Exp" $e) ---
  (reads "Exp" (token "Name" $b $x $r) $e (Plus $t0 $t2)))
```

`(reads CATEGORY PLACE END TREE)` says that the text between the two places
belongs to the category and has this tree. A place is what comes there: here a
token `Name` with the characters `$x`, and behind it the place `$r`. So this
inference is for a sum that begins with a name, and there is one for each word
with which a sum can begin. `follows` asks whether the word at the end can stand
behind an `Exp`. The words come from the characters in the same way. For them the
program has an automaton, and it takes the longest word at each place.

`lib/tcalc_texts.metta` reads texts in a session with such a program. It tells the
session the characters as entries of a table, asks for the tree of the place in
front of all of them, and writes the answer as an atom.

```metta
(let* (($program (gslt:compile-texts $syntax)) ($session (tcalc:open $program "")))
  (tcalc:read-text $session "x = 1;" token))
```

This is `(Tree (Program ((Assign (token "Name" "x") (Number (token "Digits" "1"))))))`.
The last argument says what a token becomes: it is called with the kind and the
characters, and here it is a symbol without equations. A text with several trees
gives `(Trees (TREE ...))`. If there is none, the answer tells where the text goes
wrong and which words could stand there, which are found by `tcalc:refusals`:
`"x 1 = ;"` gives `(NoTree 2 ((Word "=")))`, with two bytes in front of the place,
and `"x = ?;"` gives `(NoWord 4)`, since no word begins there. Each text has the
budget of the program, so a program for long texts needs a line `(budget N)`.

A page can say more about a text than which words it has: that its columns matter
(`layout`), or that a string has expressions in it (`interpolation`). Such a page
is refused with the name of the declaration. The commands that check files of
Dedukti, Megalodon and MM0 read them by such programs. `make test-proof-checker-texts`
compares the trees and the places of errors with those of CeTTa's parser for the
pages of these languages.

#### Checking a schedule of receiving steps

One firing can have a path as its image. The library
`lib/tcalc_gslt_schedules.metta` accepts a written source proof and an
ordered list of phases on the same pair of theories. The following
forms show the argument order. Each stage argument pairs a module path
with a theory name.

```lisp
(gslt:transport-schedule-in VIEW (FILE1 THEORY1) (FILE2 THEORY2)
  LIBRARY SCHEDULE CLAIM (relations SOURCE...) (relations TARGET...) PROFILE)
(gslt:check-schedule-in VIEW (FILE1 THEORY1) (FILE2 THEORY2)
  LIBRARY SCHEDULE CLAIM RECEIPT (relations SOURCE...) (relations TARGET...) PROFILE)
```

The first operation returns `(Scheduled ORIGINS PATH)` on success.
Give that whole value to the second. It replays the source and checks
the supplied path against the phase proofs, then compares the origins.
Success is `(schedule-checked)`. A path with the right endpoints can
fail because a copy used a different, individually valid premise proof.
`TransportPending` reports an unresolved obligation. It supplies no
evidence that a different path cannot exist.

A schedule begins with the endpoint interpretation. The phase images
and each layout then specify how to produce the intervening proof.

```lisp
(schedule BOUNDARY
  (phase FIRST (layout ("Together" 0 0 2)))
  (phase LAST  (layout ("Together" 1 3))))
```

A layout lists zero-based source premise positions in receiving order.
The first phase here uses the proof at position zero twice. Omitted
rules retain all positions. Each phase emits one contraction. Use
`(firing IMAGE LAYOUT)` for a check local to the rules and laws used in
the selected derivation. It retains their original declaration positions,
checks the recursively cited premises and replays the projected proof.
A `phase` checks the whole projected theory.

Two optional sections follow the boundary, before the phases.

* `(permissions (route source (word (site 0 "Author"))) ...)` selects
  actual context permissions from outside to inside. The target route
  key is the phase number. A unique opening needs no word. Supply
  distinct caller positions for a nested obligation. Copying that
  caller reuses its selected authorization.
* `(joins (before 1 EQUALITY) (below 0 (joins (before finish PROOF))))`
  supplies a receiving comparison before phase one at the root and a
  final comparison at premise zero. The proofs use the scope of each
  call. A missing comparison requires agreement up to binder renaming.

In the `native` view a relation-table reply requires membership. The
`rows` view also compares how many times the chosen tuple occurs.
This includes relation reads inside conditional equality proofs.
Separate approvals of the same tuple still need their own identifiers
when individual revocation matters. In a quantified premise, bag
positions follow the permutation at the actual opening. If several
source positions coincide in a set image, the proposed proof there
must satisfy every original use.

Run `python3 -B tests/tcalc/check_ordered_schedules.py ./cetta WORK`
for written schedules and fresh verification. Related suites in
`tests/tcalc` use the same arguments. `check_routed_audit.py` combines
two binders, copied approvals and a converted child.
`check_firing_support.py` compares a local firing with a global phase.
`check_context_permissions.py` distinguishes two authorizations of
the same physical path. `check_indexed_providers.py` checks the case
where converting one argument changes the declared sort of the next.
It can return a pending index conversion even when the source fires.

#### Two readers of a copied policy

`tests/tcalc/modules/ordered/SplitPanels.module` imports the job rules
of `SplitRequests`. Its three additional declarations permit a step
inside a file and on either side of a pair. The type of a field alone
does not authorize a step there. With either side unavailable the
pair cannot finish.

The template sends a sealed policy to a pair of copies. An editor
and an argument occupy distinct binder positions in each copy. Two
phases must run in order at each position. There are six interleavings
and two allocations of the repeated guard. The histories distinguish
the interleavings. The records of which premises were used also
distinguish the two allocations.

Run the following command at the CeTTa project root.

```sh
python3 -B tests/tcalc/check_proof_schedules.py ./cetta WORK
```

The test writes the proof of each interleaving from the declared rules
and frames, replays it and asks the native interpreter to enumerate the
receiving proofs separately. It compares their complete proof readings
and checks the allocations on the open policy using the schedule
operations. A native path alone does not record which allocation it
used. `check_placements.py` takes the same arguments and checks the open
policy, its allocation and both copies in one record.
`check_silent_schedules.py` checks calls that leave no step in the
receiving theory.

#### Selecting an interpretation of a rule

`lib/tcalc_gslt_theory_maps.metta` interprets an ordinary inference theory in
another theory through well-typed term templates. Each template uses the
formal names of its source operation.

When two declarations implement the same step, a map can specify
which proof to carry. For example, the following map sends every
use of `Choose` to an application of `Again`.

```lisp
(interpret (sorts)
  (operators ("Pair" "\"Keep\"(\"Wrap\"(second),first)"))
  (judgments)
  (rewrites ("Choose" "Again")))
```

The second field can also supply a proof. In a language where
`Send` takes `A` to `C`, the following interpretation selects the
two-step path even when a shorter proof is available.

```lisp
(interpret (sorts) (operators) (judgments)
  (rewrites ("Send" (by ~>* (witness
    (prove "T" ("A") ~> ("B") (witness (rewrite "Open" (at) ("B"))))
    (prove "T" ("B") ~> ("C") (witness (rewrite "Close" (at) ("C")))))))))
```

Use `(by ~> WITNESS)` for a step or `(by ~>* (witness))` for a
zero-step image of equal endpoints. An invalid selection fails without
searching for a replacement. For a conditional rule the checker supplies
its formal parameters and ordered assumptions. The proof can cite
`(hypothesis 1)` for its first premise.

A selected proof may also be a `derivation` whose final computation
uses earlier judgments. Its ordered parents are part of the proof.
When a rule is used inside a binder, the receiver opens the binder
in those premises. When a path uses the rule twice, each use contributes
its own proof nodes. The receiver checks the resulting derivation again.
Judgment premises in a schematic proof must be stable under substitution.
For example, deriving a premise by testing that an unknown `x` differs
from `A` leaves the interpretation pending. That test fails at `x = A`.
So does a premise `not J(x)`, because `J` can have an answer at some `x`.

A theory that uses `not J(a)` itself has no interpretation in another one
(`absence-map`): the receiver could answer `J`. A route to an extension
(`gslt:compile-transform-route`) carries its derivations one by one. Each is
replayed there and refused if `J` has an answer now.

The reader checks the selected action on every typed reading
of the source declaration. For contextual templates it can replay the
named step on rigid open arguments with the original premises as
hypotheses. A successful instance at one closed input is insufficient.
Omitted images still use the ordinary search for a suitable rule or
derivation. Maps with identical actions on terms can differ on proofs.

The sort map induces the action on sort constructors and preserves their
arities and argument order. For example, when `Pair(A,B)` maps to
`Couple(X,Y)`, the optional operator template is `"Couple"(A,B)`. Its
variables come from the source declaration. Reordering or duplicating the
arguments disagrees with the sort map.

An operator template can supply sort arguments explicitly, as in
`"Build"[X,Y](X,y)`. The first `X` names a sort parameter and the second
names a term. The source declaration resolves both names before the
compiler chooses internal names. Omitting the brackets asks the same
elaborator to infer the arguments.

```lisp
(gslt:check-transform-map ("arithmetic.module" "Doubling")
    ("arithmetic.module" "Steps") LNil
    (interpret (sorts ("Even" "Nat"))
          (operators ("Zero" "\"Nil\"()") ("Twice" "\"Step\"(\"Step\"(x))"))
          (judgments ("even" "nat")))
    "")
```

When the receiving theory retains a mapped inference, the map records
the receiving occurrence. Formal parameters correspond by position in
the declaration. A change of names must respect every use in the
premises and conclusion. A partial substitution carries just the
supplied entries under the receiving names. At each use the map carries the original assignment
and the cited premises into their receiving scopes. This includes
variables that occur only in premises, such as the middle point of a
transitive path. Retaining a rule with an impossible premise is valid.
Applying it still requires evidence for that premise.

For a changed inference the observer opens its mapped formals and tries
to derive the mapped conclusion from the mapped premises. The resulting
`TheoryMapWitnesses` records both retained occurrences and derived proofs.
The target replays the transported derivation in either case.
Formation-indexed equations enter this procedure as guarded inferences.
Their ordered premises include the formation of both operands at the
same indices. Implicit dependencies of equation parameters become
explicit applications to the authored binder spines. Exact proof
premises have local proof families in the
observer. At each use, the transported computation supplies the proof of
that premise.
`(gslt:transport-theory-proof MAP DERIVATION PROFILE)` replays a source
derivation to recover its instances. It maps the terms, applies the
schematic witnesses in proof order, and replays the resulting derivation
in the target. Each schematic assumption has its own premise position.
The position selects the cited proof even when two premises have equal
images.

An interpretation can identify terms. Each structural comparison in a
source rule runs again on the mapped operands at each use of the rule.
For example, when a map sends `A` and `C` to `P` and sends `B` to `Q`,
it transports the distinction between `A` and `B` and refuses the
distinction between `A` and `C`. The check consumes no citation.

The target inference also needs a justification for any inequality it
uses. Two rule parameters can have equal instances. The map checker
examines the actual target rule occurrences and their assignments.
For ordinary constructors it tries to unify the sides of each required
inequality. Equality is impossible if unification fails or would violate
a supplied inequality. Unresolved subterms are allowed to coincide.
If the first proof needs an unsupported distinction, another proof of
the same answer may work. The observer asks for successively larger
proof families while the previous family remains open. Its first rank
is the size of the unsupported proof. Later ranks double up to the
work allowance for a query. Two ranks with equal proof counts can
still miss a taller proof. Exhausting the allowance leaves the image
pending. A remaining unproved inequality gives
`(TransportPending apartness-image RULE)`.

`(gslt:instantiate-transform-image MAP RULE ARGS DERIVATION PARENTS PROFILE)`
applies one ordinary witness using an explicit instance. `ARGS` lists the actual
target terms in formal order. `PARENTS` lists the one-based proof positions
in source premise order. The resulting derivation replays in the original
target with its primitive inferences.

Schematic premises under binders have proof functions as their images.
The temporary observer checks an application by supplying the binder
arguments and citing a proof of every local hypothesis. Whole-proof
transport applies the mapped child proof to those arguments and
hypothesis proofs. It reopens the child's binders in the receiving
context and keeps the selected primitive inferences.

The formals of a rule range over terms. Each `fresh` opening of one
premise requires a distinct local name, separate from the formals.
For example, a premise about a fresh name can use its distinction
from the constant `A`. Reusing that premise at `A` would lose the
distinction. A receiver can supply an independent proof at `A` if
one exists. A proposed proof application that identifies two openings
can leave `(TransportPending fresh-image RULE)` while a suitable proof
is still missing. A named equality observation carries its checked
computation into the receiving sequent. One computation can still
serve repeated citations.

An unconditional declared equation can have a checked chain of target
equations as its image. `(gslt:transport-theory-computation MAP CLAIM PROFILE)`
replays the source equality and carries each selected occurrence through the
operation templates. A template can copy the occurrence, erase it, or carry
it under a binder. Each copy receives an instance of the same schematic
proof. The resulting equality replays in the original receiving theory.
This reading handles ordinary ordered ports and lexical scope.

`gslt:check-transform-map` checks an unconditional source rewrite against
a schematic `~>` proof. A guarded inference can cite that image as one
proper step in the receiver.
`(gslt:check-transform-path-map FROM TO LIBRARY INTERPRETATION PROFILE)`
checks each unconditional source rewrite against a schematic
`~>*` proof in the receiving theory. The endpoints `FROM` and `TO` are
the same file and theory pairs used for inference maps.
`(gslt:transport-theory-path MAP CLAIM PROFILE)` replays a source step or
path and substitutes the checked images at its selected occurrences.
A context can duplicate or erase a place. A duplicated place receives
the image once at each copy. The receiving checker checks the composed
path, including every intermediate sort and every contextual step.
An origin-preserving theory route can then transport that same path
through a later extension or renaming.

An equation or rewrite can map directly to a receiving declaration
with the same typed schema and ordered premises after interpretation.
`(tcalc:rule-classes PROGRAM)` reads the classes of declarations up to
renaming of their local variables. The map compares the declarations in
one program, keeping temporary comparison names separate from receiving
labels. Every typed reading of the source needs an image. The original
label has priority when it covers all readings. Otherwise a single
receiving label can cover them all, or different labels can implement
different readings. For example, a rule on a bag literal can have one
image for the structural bag and another for a named collection.
Transport uses the instance selected by source replay. The endpoints
alone can coincide even when the premise uses a different collection.

The receiving declaration can use other names, one for one, and it can
have fewer premises, another order of them, or one of them twice. For
each of its premises the map selects a premise of the source and takes
the proof of that premise from the checked source step. It compares the
declaration with the selected premises with the receiver, including
the sort at each position. For instance, source domains `V, V, H` with
values `a, b, c` supply `a, c, b, a` for `V, H, V, V`. The two available
values of `V` are used in order before the first is reused. A premise
that the source does not have needs its own justification. For example,
a rule in which all members step to one common term is no image of the
rule in which each member steps to a term of its own.

Each premise carries its checked witness to the corresponding receiving
port. Suppose a map sends `A → B` to `A → Mid → B`. A rule with the
premise `x ~> B` in the receiver cannot use this path as a single step.
The premise `x ~>* B` can use it. This distinction also applies under
binders, in equations and for every member of a collection. A member's
position follows the order of the mapped carrier after substitution.

Use `(gslt:rewrite-grades MAP)` on a checked map to see its guarantee.
`steps` supplies single reductions throughout. `paths` allows a finite
computation for each reduction. A step map also witnesses a path map.
When the declarations and frames have direct images, the checker
tries the step map first. This keeps the caller's proof of a premise
even if the receiver could derive the same answer another way. A
derived step with conversions can require a path at its use.

For example, copying a bag can give
`(graded (steps "Item") (paths "Answer"))`. A move of the bag takes
two moves in the pair of copies. Every rule producing an item move
still supplies one step, so an item premise may consume it directly.

The mixed case groups instances of the same sort family. It requires
consistent readings for each declaration and a distinction between
a frame and a contraction. The checker starts with single steps. Whenever a
sort needs paths, it checks the rules again with every step premise
at that sort widened to a path. A frame passes this requirement from
the argument sort to the result sort. Each sort can change once.

A rule producing a step at a variable sort must work uniformly in
one step if any of its instances can supply a strict premise. A rule
consuming a step at a variable sort must accept paths as soon as any
possible instance needs paths. For example, adding a polymorphic
identity reduction can leave the other grades intact, while splitting
that reduction into two can affect every sort.

The distinction has to survive language growth. Two constructors of
the same sort may appear unrelated until an equation identifies them.
They share one guarantee. A single step can always serve a path
premise. A failed search can leave the map pending.

A rule of the form `if x ~> y then C[x] ~> C[y]` can lift a path through
the same context. The checker looks for the actual single-step rule
in the receiver and checks that the two sides differ only at the holes.
The native matcher recovers a function from both endpoints. For a bag
it binds the same remainder on both sides. For `Fork(x,x)` it recovers
two occurrences of one argument. Both uses of the argument move at
once on a proper rewrite. An equation moves by congruence at the two
positions in turn. The receiver replays the resulting proof.

The current construction requires a single reading at named sorts
and homogeneous receiving rewrites. A path through another sort may
leave the context undefined. A side condition on `x` may cease to hold
at the next argument. A premise with a fixed destination may be
unavailable until the last move. Such cases require separate evidence.

The comparison includes the arguments of contextual variables. For
example, a body `p` in `Many(^[u,v].p)` can depend on both names. A
rule that returns `Block(^[v,u].p)` swaps their positions. The body
`Pair(u,v)` distinguishes that rule from one which keeps the order.
The same dependencies are explicit in a derived proof of the rule.

A variadic field supplies one collection argument to an operation
template. Copying that field copies the entire collection, including
any repeated bag members. A rule with premises may occur at several
fixed positions under an enclosing operation. A path can perform the
rule once at each permitted position, carrying the premises to each
use. A one-step interpretation still requires a single firing.

Use `(gslt:transport-theory-path-in MAP CLAIM SOURCE-RELATIONS TARGET-RELATIONS PROFILE)`
or `(gslt:transport-theory-computation-in MAP CLAIM SOURCE-RELATIONS TARGET-RELATIONS PROFILE)`
when a claim depends on external relations. Each environment is a
`(relations DECLARATION ...)` atom containing relation tables, collection
membership providers or relations observed through a declared step.
Each checker verifies its own relation evidence, including the selected
member in its own carrier. A proof whose receiving premises lack evidence
is refused. An image that identifies distinct set members needs an
occurrence map for the resulting quotient.

A guarded declaration can also map to a receiving derivation from its
interpreted premises. The map opens the typed rule parameters, checks the
image under those premises and keeps their citation positions. At each
use, it instantiates the parameters and supplies the mapped premise
proofs. The receiving theory checks the resulting closed computation.
Each use of a premise keeps its position, including repeated uses.
Repeated closed premise proofs can appear once as a native proof argument.
This applies to both theory interpretations and origin-preserving stage
transport.

For an entry that uses term notation, select `(using THEORY DEFINITIONS)`
in place of `THEORY` in a stage or on either side of an interpretation.
For example, the selector for the search-tree application in
`tests/tcalc/indexed_folds.module` is

```lisp
(using "Search" ((definition "Apply" ("f" "x") "?f[x]")
                 (definition "Apply3" ("f" "x" "y" "z") "?f[x,y,z]")))
```

The definitions are the same ones accepted by
`gslt:compile-transform-using-notation`. They apply to the selected
theory after module application. A growth hop retains that notation.

`lib/tcalc_gslt_stage_search.metta` searches a supplied diagram for a path
between endpoints `(at STAGE SORT TERM)`. A stage is
`(stage FILE THEORY)`, optionally followed by its `(relations ...)`
inside the same atom. A probe supplies a common stage and two routes.
An empty `(via)` is the identity at an endpoint's stage.

Use `(stage-at INDEX STAGE)` when two objects in the diagram have the
same presentation. For example, `(stage-at 0 (stage "family.module" "M"))`
and `(stage-at 1 (stage "family.module" "M"))` can have identical
constructors and rules while the map between them changes the terms.
Both routes must reach the same index. Replay checks that index.

```lisp
(= (probes 0)
   (some (probe (stage "example.module" "Middle")
     (via (to (stage "example.module" "Middle") (extend "Grow")))
     (via))))
(gslt:search-transform-stages probes
  (at (stage "example.module" "Initial") "Term" ("Begin"))
  (at (stage "example.module" "Middle") "Term" ("End"))
  LNil (rounds 0 3 1000))
```

`(extend NAME)` applies an authored theory to the actual preceding theory.
An `(interpret (sorts ...) (operators ...) (judgments ...))` hop uses the
checked path-map construction. Each hop checks its input and receiving
presentations, then forms the mapped endpoint. A probe succeeds when both
routes reach its named common stage and plain Transform checks a path
between the two images.

The producer returns `none` or `(some PROBE)` at each natural index.
The search also accepts finitely many alternatives at one index.
`(rounds FIRST LAST UNIT)` visits inclusive diagonals of probe index plus
work level. Each native check at level `K` receives `UNIT * (K + 1)`
work units. With the same endpoints and producer, `(not-yet NEXT)`
can continue at diagonal `NEXT`. A successful result contains the probe
index, work allowance, both original endpoints, both routes and the
checked claim. Use `(gslt:check-transform-stage-path RECEIPT LIBRARY WORK)`
to check the routes and replay the claim.

An open step request may need an intermediate term that occurs in
neither endpoint. Each probe invokes the ordinary step interpreter,
which enumerates terms of the common stage's signature. Increasing
the probe's work allowance advances that search. The same holds for
an observer looking for a reachable term.

In the `Requests` theory of `tests/tcalc/stage_search.module`, the rule
`Select` asks for `Look(x) ~> Seen(y)` before returning `Pick(y)`.
The rule for `Look` admits every value, so matching its head cannot
choose `x`. To reach `Pick(Wrap(Key))`, the search eventually proposes
`Wrap(Key)`. The receiving stage checks the two ordinary rule instances.
It needs neither the proposal list nor its enumeration order.

A positive number for `UNIT` or `WORK` uses the written forms at internal
calls. To allow conversion there, use e.g.
`(rounds 0 3 (work 1000 (internal equational)))` and replay with
`(work 2000 (internal equational))`. The receiver chooses the reading
independently. Replay checks that the readings agree and allows a different
work budget. For explicit choices use
`(work 2000 (internal (presented (presentations same (show "Term" ("A") ("B"))))))`.
The listing belongs to the stage reached by the routes. The receiver
supplies it independently, in the same order.

When stages differ, use `(work 2000 (internal (by-stage reading)))`.
The caller supplies a function `(reading STAGE)` returning exactly one
of `presentation`, `equational` or `(presented LISTING)`. The receipt
records the concrete choice. The receiver may compute the same choice
by a different function. The map between two stages must still carry
source rewrites to paths for reachability to persist along that map.

A direct
`(gslt:probe-transform-stage LEFT RIGHT PROBE LIBRARY WORK)` can report
completion with no path at its named stage. Open-ended search still
reports `not-yet` until it finds a witness.

### Resuming a search for several proofs

`lib/tcalc_gslt_every_proof.metta` keeps a cursor for a path or a judgment.
Use `diagonal` to give each listed route another turn. Each turn gives
the route more work, including any unfinished preparation of its map.
The following example has two different proofs of the same result.

```lisp
!(import! &self "lib/tcalc_gslt_every_proof.metta")
(= (example) "(step one)\n(result-sort A T)\n(result-sort B T)\n(result-sort C T)\n(rewrite R1 (at T (A) ~> (B)))\n(rewrite R2 (at T (A) ~> (B)))\n(rewrite R3 (at T (B) ~> (C)))\n")
(= (question) (local-paths (example) T (A) (C)))
!(let $start (every:start (question) (every:settings 100 diagonal))
   (let (every:advanced $new $rest) (every:advance $start)
     (let $later (every:resume $rest 2)
       ($new (every:published $later) (every:status $later)))))
```

The first turn publishes nothing. The next two turns recover both paths,
one using `R1` and the other using `R2`. A saved cursor is an ordinary atom.
Keep its program, stage definitions, producers and library fixed when resuming.

On its nth turn a question tries rank n. While the family is open it
also revisits one rank with the current allowance. The retry ranks
start at 1, 2, 1, 3, 1, 2, 1, 4. Each rank therefore gets arbitrarily
large allowances, even if higher ranks are more expensive. With
`(every:settings UNIT diagonal)` use a positive unit. Each replay
gets `UNIT * n` work. The native path query pools the per-step
allowances, so a search at rank k gets `k * UNIT * n` work.
The cursor reads up to `n * n + 1` replies from each path query.
The last reply is the status. If it lies outside the prefix, the
family stays open.

Use `(local-judgment PROGRAM CLAIM)` for the native derivation listing,
`(stage-paths PROBES LEFT RIGHT LIBRARY)` for listed common stages, or
`(stage-judgment VISITS POINT LIBRARY)` for judgments at later stages.
The path key records ordered rule and equation uses. Judgment keys retain
the unfolded inference tree, including each read and member selection.
For a listed question the key also includes the listing index and the
route description. Different graph sharings of one tree yield one key.

`(open)` leaves the question unsettled. Closing the edge table alone is
insufficient. A pending conversion or unfinished proof replay prevents
local exhaustion. A later turn retries failed checks with more work.
The path cursor requests whole paths so a parent and its judgment
premises travel in one receipt. A complete family can include several
distinct proofs with zero rewrites.

A finite graph with a cycle can have infinitely many walks. A ranked
search can exclude a destination missing from the graph once every
question has settled and even the edges cut at the rank lead to
already visited typed states. If the destination occurs in the graph,
the same cutoff can conceal more proofs. The family then stays open.
Ordinary open-ended stage listings stay open as well. A finite diagram
can use a separate checked proof of separation.

#### Comparing proofs at a later stage

Two listed probes may produce different receipts that reach the same
proof after interpretation. Keep the original cursor and compare a
nonempty tuple of triples `(QUESTION FIRST SECOND)`. Each triple contains
a stage question and two of its published receipts. The questions can
differ across the tuple and must use the same library. Each source
stage gets one route for the entire comparison.

For example, given the two receipts `$a` and `$b` of `$q`, use the
diagram notation below. A shape omits the receiving cone.

```lisp
(every:meet-at (($q $a $b)) $diagram $work)
(every:find-meeting (($q $a $b)) $shape (rounds 0 5 $work))
(every:check-meeting (($q $a $b)) $shape $witness $work)
```

The first operation checks the proposed cone and returns
`(meeting IMAGES)` on agreement. `(different-at PROBE P Q)` describes
a difference at that receiver only. The second operation enumerates
cones and retries them with increasing work. It returns
`(found CONE (meeting IMAGES))` or `(not-yet NEXT)` for a bounded
miss. Supply the entire found value as `$witness` to the third operation.

Both source proofs must replay at their listed indices with the caller's
reading policy. The chosen interpretation acts on each proof before
replay at the common stage. A path keeps its conversion history. For
ordinary judgment derivations equality compares the inference tree
reachable from the conclusion, including ordered uses, reads and member
positions. When two different tables give that tree, `(same-tree P Q)`
retains both checked images in input order. Receipts carrying a separate
term table or lemma environment are compared literally.

Agreement is relative to the supplied maps. It witnesses equality in a
filtered colimit of proofs when the transitions act functorially on this
evidence. Equality of the underlying syntax actions alone does not imply
that stronger law.

### Asking a question from a module file

The family client runs an authored question and replays its answer.
From the checkout root, try the same two requests before and after the
languages meet.

```sh
./cetta --lang petta examples/tcalc_family.metta examples/TwoVisits.module Visits before 0 0 150000
./cetta --lang petta examples/tcalc_family.metta examples/TwoVisits.module Visits after 0 0 150000
```

The arguments are the file, family, question, first rank, last rank
and work unit. The first call reports `(not-yet 1)`. The second checks
the path under both binders and the judgment at D. The `reindexed`
question first maps the one-stage diagram into the square and obtains
the same two answers.

A `Family` comes before the optional root theory application. The
ordinary root and its named theories remain selectable. Values can
use earlier bindings in the same family. A file can contain several
families. The following excerpt uses the closed theory `Base` in
`examples/IndexedVisits.module`.

```text
Family Chain {
  a = stage("Base");
  id = interpret(sorts(),operators(),judgments());
  edges = each[i] arrow(index(i,a),to(index(next(i),a),id));
  p = at(index(0,a),"Nat","Zero"());
  q = at(index(1,a),"Nat","Zero"());
  ask join = generated(edges), between(p,q);
}
```

Each natural index gives another edge. The two occurrences of Base
have distinct indices. The empty routes cannot join them at rank zero.
Rank one finds the first edge.

A stage can name a theory in the same file with `stage("Base")`, or
in a neighboring module with `stage("IndexedVisits.module","Original")`.
Relative file names use the directory of the file declaring the family.
An optional final `relations(...)` field supplies the stage's providers.
`examples/LinkedVisits.module` uses a local and an imported theory in
one diagram and supplies a relation to a third stage.

```sh
./cetta --lang petta examples/tcalc_family.metta examples/IndexedVisits.module Chain join 0 1 12000
```

The `Pair` family in the same file has two arrows with the same
source, target and action. Their positions still differ. The question
`meeting` leaves the routes open and selects both positions. The search
uses the declared equation `parallel(a,b,word(0),word(1))` to make the
two routes agree. Changing one arrow on the unused constructor
`Alias` invalidates that equation.

```sh
./cetta --lang petta examples/tcalc_family.metta examples/IndexedVisits.module Pair meeting 6 6 12000
```

The constructors below use commas and parentheses in a family.
A constructor name containing punctuation or a reserved word takes
guillemets, as in `«judgment-at»` and `«rewrite»`. An object head is
a string, as in `"Zero"()`. A binder `^x.body` scopes over its body.
Use `free("Term","x")` for a rigid formal, `@0` for a caller variable
and `claim("ok",[@0])` for an application of a judgment.
Judgment names belong to the module. For example, `claim("eval",[x])`
asks about the judgment named `eval`. When the same name could invoke
a host operation, the family interface keeps the name as a string in
the returned call. Use `gslt:claim-name` for the label in either spelling.

A free object is given by its sort and its name together. An
interpretation changes the sort and keeps the name, so
`free("Term","v")` and `free("Expr","v")` are two objects that become one
where both sorts have the same image. A provider table can cite a free
object, also one that a question names at an earlier stage.
`stage("A",services)` selects A in the current file with its relation
providers. The index binder in `each[i]` scopes over a data expression.
`next(i)` is its successor and `select(i,a,b)` selects a at zero and b
otherwise. The fragment and representative searches query these expressions
at their original indices. The reader checks names and constructor
forms in both branches of `select`. Only the chosen branch is evaluated.
When an operation such as `append` has no value, `gslt:family-sample`
explains the gap. A gap can occur at zero. It never renumbers a later
entry or excuses a malformed expression in the same offer.

In `tests/tcalc/sparse_offers.module`, the route in `across` uses
generators 0 and 2, skipping a gap at 1. In `triangle` a separately
indexed equation relates the two arrows. Each supplier keeps its own
parameter, including inside a map chosen at a different index.
Sampling grants no authority over the remaining indices.

In `examples/ComposedVisits.module`, the two successive maps from
`a` to `c` send `X` to `Y` and then to `Z`. The direct map in `common`
has the same effect on every declaration. In `indirect` the second
support omits the intermediate stage `m`. The two legs must give it
one common continuation, including on the unused operation `Other`.

```sh
./cetta --lang petta examples/tcalc_family.metta examples/ComposedVisits.module Compare indirect 0 0 12000
```

The `mixed` question in `tests/tcalc/observation_frames.module` asks
for a judgment, a declared step, a compatible step and a path at one
stage. A compatible observation may look inside `Watch`. The premise
of `canStep` still uses the declared positions. The `isolated` question
tests that distinction.

For separate discovery and verification import `lib/tcalc_gslt_family.metta`.
Use `gslt:search-family FILE FAMILY QUESTION LIBRARY ROUNDS` and
`gslt:check-family FILE FAMILY QUESTION RECEIPT LIBRARY WORK`. The latter
reconstructs the named question and listing from the file. The same
library directories must resolve the imports. `gslt:family-sample`
displays one index of each listing for comparing readers.

### Several questions at a common stage

Import `lib/tcalc_gslt_ind.metta`. A cone gives one continuation from
each named stage to a common stage. A `word` lists generator positions
starting at zero. The empty word stays where it starts. In this example
both arrows run from A to B. The first arrow serves as the leg from A.

```lisp
(diagram (stages A B)
  (presented (arrows (arrow A (to B F)) (arrow A (to B G)))
             (equations (parallel A B (word 0) (word 1))))
  (cone B (proved (routes (word 0) (word))
                  (proofs (edits) (edits (use 0 (word) (word)))))))
```

The two interpretations must agree on every sort, constructor and
judgment of A. The second square also needs equality of the two words
in the indexing category. It uses equation 0 with an empty prefix and
suffix. A `use` can replace the indicated subword in either direction.
Plain `(arrows ...)` and `(cone B (routes ...))` specify the required
triangles directly. A request to check a cone or compare two maps
compares their syntax actions, up to names of bound variables.

For a path, equation or proper step, the diagram reader can also use
equations at the receiving stage. The two routes must have identical
actions on sorts and judgment ports. For each differing constructor,
including unused ones, the receiver must prove the equation at
schematic arguments of the same types. The reader also compares the
actual endpoints wherever the selected arrows can take them. An
unfinished search for these images leaves the question open. A step
still needs its own evidence of a proper step.

In `tests/tcalc/equivalent_routes.module`, two arrows send `C` to `A`
and `B`. The receiver proves `A = B`, so both choices give the same
answer to the path question. Only `A` is marked. The two arrows cannot
be interchanged for `marked(C)`, even in a batch that also asks for
the path. The question `unused` tests a disagreement on `Spare` alone.

```sh
./cetta --lang petta examples/tcalc_family.metta tests/tcalc/equivalent_routes.module Routes path 0 0 18000
./cetta --lang petta examples/tcalc_family.metta tests/tcalc/equivalent_routes.module Routes both 0 0 18000
```

A fragment `(fragment (stages A B) LISTING (indices 3 4) CONE)`
checks the indicated generators. Its routes can continue to stages
outside the fragment. The function `(LISTING N)` returns
`(some (arrow SOURCE HOP))` or `none`. For equations use
`(presented LISTING (listed LAWS))`, where `(LAWS N)` similarly offers
one parallel pair or none. To find a cone, omit it from the shape and
call `(gslt:search-transform-cone SHAPE LIBRARY ROUNDS)`. Check the
returned routes and equations against the same shape with
`(gslt:check-transform-cone SHAPE RECEIPT LIBRARY WORK)`.
A checked finite fragment establishes just those squares.

Use `(along SOURCE (legs (via ...) ...) TARGET)` to give one map from
each source stage into a receiving diagram. The continuations of the
target bring the images together. `(then-map FIRST SECOND)` composes
two maps. `(supported SHAPE LEGS TARGET)` works on a source fragment
without a source cone. `(agree-at SHAPE LEFT RIGHT TARGET)` compares
two families of legs after the shared continuations.

A composition checks each leg on the complete signature, including
operations unused by the query. If the second fragment omits the first
cone's tip, the checker tries the suffixes of its offered routes.
One continuation must work for all the legs. A missing continuation
leaves transport pending. Supplying the leg at the tip avoids that
search.

The simplest family search takes `(generated ARROWS)`. Supply the arrows
as a list or by index. The question supplies the starting stages,
including the stages of any assumptions. Repeated occurrences of a stage
share a route. The search tries composable words that reach a common
stage, then checks the whole question there. A stage where the routes
meet may lack a required rule. The search continues to later stages.

For example, run `./cetta examples/tcalc_indexed_gate.metta`. One question
asks for a change in the second field of a pair under a binder. Another
asks for a judgment using the same change. The first theory declares a
relation whose second argument depends on its first. The next theory
supplies the step that implements the relation. The example uses one
generator, no prescribed intermediate answers and no prior derivation.

Use `(refinements SHAPE)` to specify the support and any required
commuting squares explicitly. In the free fragment with no specified
squares, rank `n` completes the search through words of length at most
`n` over generator indices below `n`. The rank of a family is the
maximum of its word lengths and the successors of the indices used.
The outer rounds also allow for proof search and work per attempt.
Finite alternatives at each index and terminating generator queries
are required for this enumeration.

A family search also accepts `(fixed MAP)` or
`(representatives SHAPE SUPPLY TARGET-SHAPE)`. At a given natural
index, `(SUPPLY STAGE INDEX)` can offer alternatives of the form
`(some (via ...))` or `none`. The search combines independent choices
with possible receiving cones. A question can be a path
`(between LEFT RIGHT)`, a judgment `(judgment-at POINT)`, a sequent,
or a tuple `(together QUESTION ...)` sharing the selected family.

Here the only authored rule derives `ok(x)` from `nat(x)`. The caller
sends two distinct parameters to the same target parameter. The image
of the hypothesis therefore supplies exactly the premise of the rule.

```lisp
!(import! &self "lib/tcalc_gslt_ind.metta")
(= (demo:stage) (stage "tests/tcalc/theory_maps.module" "OpenRule"))
(= (demo:piece)
   (diagram (stages (demo:stage)) (arrows) (cone (demo:stage) (routes (word)))))
(= (demo:caller)
   (into (context (binding @4 "Nat"))
         (assign @0 "Nat" @4) (assign @1 "Nat" @4)))
(= (demo:query)
   (sequent-at (assumptions (at (demo:stage) (demo:caller) (nat @0)))
               (at (demo:stage) (demo:caller) (ok @1))))
!(gslt:search-transform-family (fixed (demo:piece)) (demo:query) LNil (rounds 0 0 10000))
```

Replace `(demo:caller)` at both uses by
`(context (binding @0 "Nat") (binding @1 "Nat"))` to keep the parameters
distinct. Then the premise is unavailable. Use `(at STAGE CLAIM)` for
a closed point. Every point is formed at its origin, and the receiving
stage checks each assignment, including unused variables and dependencies
on earlier fields. Hypotheses keep their list positions.

`(gslt:check-transform-family LISTING QUESTION RECEIPT LIBRARY WORK)`
reconstructs the selected map, all routes and the receiving context.
It replays the proof at the requested conclusion. A miss at finite
work leaves the question open as `(not-yet NEXT)`. The service can
still report an error fixed by the question's own declarations.
For example, a comparison with an undeclared constructor names that
constructor and its stage, even if a later stage adds it.

### Modal questions at a common stage

Use `(modal-at FRAMES ENDPOINT SIGN FORMULA)` in a family search,
either alone or with other goals in `together`. The sign is `yes` or
`no`. For example, the following query asks for a move to a particular
point in a theory with the rule `Start(x) → Ready(x)`.

```lisp
!(import! &self "lib/tcalc_gslt_ind.metta")
(= (demo:left) (stage "tests/tcalc/stage_search.module" "Left"))
(= (demo:fixed)
   (fixed (diagram (stages (demo:left)) (arrows) (cone (demo:left) (routes (word))))))
(= (demo:next)
   (modal-at declared (at (demo:left) "Term" ("Start" ("Seed"))) yes
     (dia (is (point "Term" ("Ready" ("Seed")))))))
!(gslt:search-transform-family (demo:fixed) (demo:next) LNil (rounds 0 0 18000))
```

The receiving leg moves the subject and every literal in the formula
together. The receipt includes the selected map, route, reading, sign
and proof. Give the same listing and question to
`gslt:check-transform-family` to replay it. Postcomposition moves the
original proof and checks it again at the receiver.

Use `(some-stage LISTING)` for an observation explicitly limited to
one visit. The caller must specify the same scope when checking the
receipt. This is useful for a diamond that holds at one stage but
becomes a two-step path later. A path question can still be searched
directly on the growing family.

A family-wide step requires evidence that every relevant arrow preserves
steps. A finite list of receiving arrows can provide that evidence when
the representatives are specified. A supplier free to change the images
at a later rank cannot. Each postcomposition retains earlier obligations.
A rule that obtains a step from a provider only needs that guarantee
at the provider's source sort. Other sorts may admit longer paths if the
premises that use them can consume paths.

A box proof or the denial of a diamond requires successor coverage.
A complete finite generator list can certify that no arrow leaves the
tip, or that each generator lifts successors. Even covering arrows can
identify points, so an inequality requires the former certificate.
These checks follow the proof. A disjunction can still succeed through
a branch that uses no step at all.

Run `./cetta --lang petta examples/tcalc_two_visits.metta` for a complete
example. The two jobs occur at distinct positions below two binders.
Stage B adds an equation and a green ticket, C implements one action
with two, and D makes two routes agree on an otherwise unused constructor.
The final check replays the path and the judgment together.

### Transporting a family receipt

To carry a particular derivation through a further map, use

```lisp
(gslt:transport-transform-family LISTING QUESTION RECEIPT NEXT LIBRARY WORK)
```

Here `NEXT` is a map out of the receiving diagram. The caller supplies
the original question and listing. The operation checks the old receipt
against them and follows the leg at the stage that witnessed the proof.
The original rank, representative choices and depth stay fixed. A
successful result is a receipt for `(postcompose LISTING NEXT)` and
the transported question. An explicit `into` assignment can change the
question. Its source names, source sorts and claim stay at the original
stage. Its receiving telescope and assigned terms follow the map. For
example, `(assign @0 "Even" ("Twice" @4))` becomes
`(assign @0 "Even" ("Step" ("Step" @4)))` when `@4` moves from
`Even` to `Nat` and `Twice` is interpreted by two applications of
`Step`. The receiving program checks the new assignment and proof.

This works for paths, judgments and sequents, including repeated uses of
a hypothesis under a binder. A `together` request carries the whole tuple
along the same map. For both `observe declared` and `observe compatible`,
a step needs a single step as its image under the chosen frame policy.
The receiving program replays the position of each action. A two-step
path can answer a reachability question while
leaving the step question at `(TransportPending proper-step-image ...)`.
Coverage and behavioral comparison require their own evidence. An
open result leaves room for an independent search to find another proof.

A member citation follows the mapped element to its receiving position.
Mapping two elements to the same set member leaves one position and one
citation for a premise quantified over the set. A bag retains both
occurrences. A selected proof can depend on the order in which the source
elements were presented. Only evidence invariant under this choice can
be interpreted as a property of the set.

See `tests/tcalc/check_presented_diagrams.py` for two independent
origins, derived operations and changing indexed families,
`tests/tcalc/check_ind_maps.py` for the transport of proofs and
`tests/tcalc/guarded_images.module` for collection citations.

### Following occurrences of a proof

A route carrying a particular bag occurrence must keep the successive
position maps. Consider `A, B`. One route swaps A and B before mapping
both to Z. Another maps both directly to Z. Both routes give `Z, Z`
and two proofs, but the original A reaches different positions. A
single stable sort agrees with the two successive sorts exactly when
the intermediate order preserves the original relative order of every
pair tied at the end. `StableOrder.compose_iff` establishes this
criterion for all local bag proof addresses under stable sorting.

An interpretation that carries a rule to a matching declaration
moves the choices of that firing. Its context determines where to
apply the declaration, and the final `choose` describes the match
there. A rule interpreted by a separately proved path uses that
path's own choices. For a check of the entire triangle, including
the proposed correspondence of occurrences, see
`tests/tcalc/check_event_maps.py`. The syntax check accepts the
triangle above. Its two proof actions disagree.

Two steps can start and finish at the same points yet use different
rules. Even two copies of the same proof can occupy different positions.
Import `lib/tcalc_gslt_event_maps.metta` to follow those positions.

```lisp
(gslt:check-transform-event-cone DIAGRAM TABLES ACTIONS LIBRARY WORK)
(gslt:check-transform-event-map MAP TABLES ACTIONS LEGS LIBRARY WORK)
```

In `(tables (at STAGE PROOF ...) ...)` each proof is a typed one-step
receipt, possibly under `scope`. The table order numbers occurrences
from zero. An entry `(at 0 1 1 0)` in `(actions ...)` says that generator
zero sends the first two occurrences to slot one and the third to slot
zero. Each image must replay as the proof at that slot. Parallel paths
must agree on positions where a path equation is declared. They may
disagree earlier and agree after a further arrow.

For example, consider two proof paths with identical terms. A direct
map keeps witnesses `a, b` of sort `V`. A path through a declaration
with just one such slot keeps `a`, then uses it twice. The resulting
proofs differ at the second slot. An arrow that forgets that slot
equalizes them. Composing proof actions therefore follows the
specified intermediate positions.

For a map, supply the receiving table as well as the source tables.
`(legs (at STAGE INDEX ...) ...)` gives a proposed action at the common
receiving stage in source vertex order. The action along a generator
followed by its receiving leg must agree with the direct leg. A diagram
used as its own map has the action of its cone. An empty route keeps
each slot, including equal copies of a proof.

To follow particular choices through a composition, use the following
forms in place of the final `legs`.

* `identity` uses the given diagram and its generator actions.
* `(through LEGS RECEIVING-ACTIONS)` gives one vector per source stage
  for an `along` or `supported` map. Its indices refer to the table at
  the destination of that representative, before the receiving cone.
  Supply the generator actions of the receiver, including any arrows
  used in the cone.
* `(then-legs FIRST SECOND)` follows the two factors of `(then-map F G)`.
  Each factor is checked on its own. The intermediate table and its
  generator actions are shared. The second map acts at the destination
  selected by the first, which can differ from the tip of its cone.

For example, if the first map sends slot zero to slot one and the
second maps slots zero and one to two and zero, the composite sends
zero to zero. Supplying only the final `legs` checks a proposed action
over the composite syntax. It cannot certify which intermediate slot
was used.

To compare two actions, supply one of the three forms above for each.
The source presentation, tables, receiving diagram and receiving
generator actions must agree.

```lisp
(gslt:compare-transform-event-maps F G TABLES ACTIONS FIRST SECOND LIBRARY WORK)
```

The checker compares all source positions at the shared receiving
stage. To look for a later agreement, use a listing that offers
`(some (compare-events F G TABLES ACTIONS FIRST SECOND))` or `none`.
Pass `same-positions` as the question to the search and replay
operations below. A successful receipt covers the listed support.
Equality of maps on an infinite diagram requires eventual agreement
on every source table.

To find a stage where several observations agree, let `LISTING` at a
natural number return `none`, `(some (events DIAGRAM TABLES ACTIONS))`
or `(some (events MAP TABLES ACTIONS LEGS))`. For example, these questions
ask about different observations of the same pair of occurrences.

```lisp
(together (coincide (source A 0) (source A 1))
          (coincide (target A 0) (target A 1)))
(together (coincide (at A 0) (at A 1)))

(gslt:search-transform-events LISTING QUESTIONS LIBRARY (rounds FIRST LAST UNIT))
(gslt:check-transform-events LISTING QUESTIONS RECEIPT LIBRARY WORK)
```

The first question compares both typed endpoints up to binder names.
The second requires a common slot. The receiver checks the listed
presentation and recomputes the positions. A finite table accounts
for its supplied occurrences. A `not-yet` reply leaves open what a later
probe might witness. See `tests/tcalc/check_event_maps.py` for executable
examples with binders, replacements and a change of index diagram.

The same test follows the proofs in `tests/tcalc/proof_positions.module`
through a square of maps. Going through `Views` selects the rule `Here`
and the direct map selects `Again`, so the two routes disagree. They agree
after the last map, which sends both rules to `Here`.

### Following a match through changes of shape

A matched collection has one subject position and one child proof per
pattern position. Use `gslt:transport-transform-match` to follow an
explicit change of positions along a route. The arguments below use
`S` for the source stage, `H` for a hop such as `(grow EXTENSION)`,
and `P` and `Q` for typed one-step claims accepted by the event reader.

```lisp
(gslt:transport-transform-match
  (at S (slot 1 P) (slot 0 Q))
  (via (place H (slot 0 (0 1) (1 0))))
  LIBRARY WORK)
```

Here the first pattern member matched subject member 1, the second
matched member 0, and both contribute to receiving slot 0. The hop must
give them the same replayed proof graph up to bound names. Equal result
terms alone are insufficient. The answer has the form
`(Ok (at DESTINATION (slot 0 PROOF)))`.

A placement lists receiving slots in pattern order. In each slot the
first number is the receiving subject position. Every pair following it
names a source pattern and subject position. Both subject orders must be
permutations starting at zero. A placement may repeat or omit a source
pair. For example, `(place H (slot 1 (0 1)) (slot 0 (0 1)))` copies the
first proof and drops the second. Every source proof must replay, even
one which is dropped. A placement with no slots erases all pairs.

Write several placements inside `via` to check intermediate matches.
A rejected merger stays rejected even if the following placement
discards it. An unfinished replay returns `TransportPending`.

Use `(infer H LEFT RIGHT)` in place of a placement to derive the
permutations from two declared operators. Supply their names as
strings. The initial slots follow declaration order on each side.
The reader evaluates both templates with distinct formal parameters,
ignores variables bound inside each template and pairs occurrences
only when their original arguments were paired. Equal values in
different positions remain distinct. Use `collapse` to collect all
the answers.

For example, an image `Keep(Keep(u,u),v)` of `Keep(u,v)` on both
sides gives two matches when the input pairs each argument with itself.
If the input exchanges the arguments, there is no match. The two
uses of `u` would have to pair with the single use of `v`.

Inference here concerns the parameter occurrences of fixed-arity
operators before a collection quotient. A `place` can describe a
further identification. Each hop checks the stage map, providers and
the indicated child proofs. A separate rewrite claim establishes
whether a particular parent rule fires.

### Proving absence at a stage

The direct probe can prove absence without enumerating all reachable
terms. For instance, each move of `Start(x)` may lead to another
`Start` with a larger payload. If all the possible results stay inside
that constructor family and equations keep the family closed,
`Ready(x)` is unreachable.

```lisp
(gslt:separate-transform-stage LEFT RIGHT PROBE LIBRARY WORK)
(gslt:check-transform-separation LEFT RIGHT PROBE
  (closed ((head "Start" 1))) LIBRARY WORK)
```

The first operation proposes an invariant or returns `none`. The second
checks the supplied invariant against the declarations. It may be
larger than the generated family. It must include the starting head,
exclude the target head and contain every possible successor. Even a
conditional move contributes a possible successor. A valid certificate
gives `(stage-path absent)`. A missing certificate leaves ordinary path
search available.

The result holds at the common stage of the supplied probe. A later
extension may add an exit. To carry an exclusion across an entire
filtered diagram, one needs two disjoint families containing the
respective endpoints, preserved by all generating arrows, with the
first family closed under local moves at every stage.

### Proving absence across stages

Run `./cetta examples/tcalc_growing_language.metta` from the repository
root. The source in `examples/Garden.module` starts with one rule that
can fire forever. It adds a binder on every step.

```text
Grow: "Bud"(x) ~> "Bud"("Branch"(^sun."Pair"(sun,x)));
```

In the initial language the bud cannot bloom. Applying the theory
`Spring` adds `Bloom`, which reaches `Flower`. Neither stage can reach
`Ash`. The client checks all three results against the original inputs.

The diagram query accepts a finite presentation or an open listing.
An explicit `(arrows ...)` declares the whole generating family for
this query. Cycles allow arbitrarily long words.

```lisp
(= (garden) (stage "examples/Garden.module" "Growing"))
(= (in-spring) (arrows (arrow (garden) (grow "Spring"))))
(= (bud) (at (garden) "Plant" ("Bud" ("Seed"))))
(= (ash) (at (garden) "Plant" ("Ash")))
!(gslt:search-transform-diagram (in-spring) (bud) (ash) LNil (rounds 0 4 500))
```

* `(found ...)` gives two routes and a witnessed path at their destination.
* `(separation (from ...) (to ...))` excludes a path at every common
  destination of the supplied arrows. Each entry is an
  `(at STAGE (head CONSTRUCTOR ARITY))`.
* `(not-yet NEXT)` leaves the question open. A finite prefix of a
  generator function can never establish absence by itself.

Supply the original arrows and endpoints again to
`(gslt:check-transform-diagram ARROWS LEFT RIGHT RECEIPT LIBRARY WORK)`.
The positive result is `(Ok CLAIM)`. For a separation the checker
reconstructs the arrows and checks both submitted regions, including
their disjointness. Success gives `(paths absent)`.

The forward region contains the input and follows possible rewrites,
both directions of equations and all changes of stage. The other
contains the target and follows changes of stage only. A path would
force the two regions to meet. This remains true even if a map
identifies two previously distinct terms. The result applies to a
filtered colimit when the supplied arrows generate its diagram.
Extensions outside the supplied family need a fresh check.

To attempt only the exclusion, use
`(gslt:separate-transform-diagram ARROWS LEFT RIGHT LIBRARY WORK)`.
It can return `none` when the constructor observation is too coarse.
An operation image that returns a formal directly may need to inspect
the payload to determine its result constructor. Failure to find a
separation gives no evidence that a path exists.

See `tests/tcalc/check_diagram_separation.py` for the cyclic and
identifying maps.

### Modal queries on a typed point

Ask about the actual outgoing transitions of a module. This example
uses the same rules for two questions. Run the expressions in CeTTa's
PeTTa mode from the checkout.

```lisp
!(import! &self "lib/tcalc_gslt_modal.metta")
(= (start) (at (stage "tests/tcalc/modules/must/Search.module" "Search") "Goal" ("Start")))
!(gslt:observe-transform-modal declared (start) (dia (is (point "Goal" ("Answer")))) LNil 1000)
!(gslt:observe-transform-modal declared (start) (box (is (point "Goal" ("Answer")))) LNil 1000)
```

The first answer is `yes`. Its witness takes `AnswerOnce` to `Answer`.
The second answer is `no`. Its counterexample takes `Wait` to `Spin`.

```text
             AnswerOnce, AnswerAgain
      Start -------------------------> Answer
        |
        | Wait
        v
       Spin
```

`(dia F)` asks whether some successor satisfies `F`. `(box F)` asks
whether all successors do. The latter is true at a terminal point.
It has the outgoing direction of `lts:box`. The right adjoint of the
forward diamond quantifies over predecessors. Eventual success on all
maximal runs is a separate question, illustrated by `tcalc:cek-must`
in section 12.

Combine formulas with `top`, `bot`, `(not F)`, `(and F G)` and
`(or F G)`. The test `(is (point SORT TERM))` compares formed points of
the same sort using conversion. A step can change the sort. Choose
`declared` for the module's contexts or `compatible` for all compatible
positions. The allowance applies to each native call.

For `(dia (is (point SORT TERM)))`, the point supplies a candidate
endpoint for the step. The same point can refute
`(box (not (is (point SORT TERM))))`. This lets a rule use the endpoint
to fill a premise even when the subject has infinitely many successors.
If the candidate yields no proof, ordinary enumeration continues.
Only complete coverage can justify a negative diamond or a positive box.

A decisive answer has the form `(modal yes QUESTION EVIDENCE)` or
`(modal no QUESTION EVIDENCE)`. Supply the whole answer as `RECEIPT`
to `(gslt:check-transform-modal FRAMES ENDPOINT FORMULA RECEIPT LIBRARY WORK)`.
Replay checks the named transition or counterexample. A coverage claim
requires a complete outgoing enumeration and evidence for each target.
Different derivations can reach the same typed target. Use `derivations`
to count proofs. A partial enumeration can already witness possibility
or refute a universal. When the evidence does not settle the question
the result is `(modal pending REASON DETAIL)`. Malformed inputs and
invalid receipts return `gslt:invalid`.

### Weights of proofs at a point

In the same library, ask whether the derivations leading to points
satisfying a formula have at least a given total weight. With the
`start` definition above, both queries below succeed.

```lisp
!(gslt:observe-transform-weight declared (start) 2 unit
    (is (point "Goal" ("Answer"))) LNil 1000)
!(gslt:observe-transform-weight declared (start) 5
    (weights ("AnswerOnce" 2) ("AnswerAgain" 3))
    (is (point "Goal" ("Answer"))) LNil 1000)
```

`unit` assigns one to each distinct native derivation. A `weights`
table assigns a natural number to each named rewrite and zero to
unlisted rewrites. The weight belongs to the contraction in the
outer witness. Its premises provide evidence for that occurrence.
For instance, two proofs of the same answer using `AnswerOnce` and
`AnswerAgain` contribute two under `unit` and five under this table.

The key is the full emitted claim up to binder names, including
addresses, conversions and premise choices. This observation refers
to the given starting point, frame policy and reading. A change of
presentation may merge proof occurrences. Preservation of the set of
reachable terms alone gives no preservation of this threshold.

Replay with `(gslt:check-transform-weight FRAMES ENDPOINT THRESHOLD
POLICY FORMULA RECEIPT LIBRARY WORK)`. The checker reconstructs the
native entries, charges each selected claim once and checks the signed
child answers. A positive selection can succeed on a partial list.
A negative receipt needs every positive-weight derivation and a closed
list. Insufficient work to recover an entry leaves the answer pending.

### Moving a modal answer to another language

Run `./cetta examples/tcalc_modal_growth.metta` to see what happens
to the bud when spring adds a second rule. The original `Grow` witness
still works. A proof that every successor is different from `Flower`
misses the new `Bloom` branch. So does the old proof of `(box top)`.
Checking the two questions again at the new stage gives `no` for the
first and `yes` for the second.

Import `lib/tcalc_gslt_modal_maps.metta` and supply the source query
and its receipt together with a route such as `(via (grow "Spring"))`.

```lisp
(gslt:transport-transform-modal ROUTE FRAMES ENDPOINT FORMULA RECEIPT LIBRARY WORK)
```

The result is a modal answer for the mapped question. Replay it with
`gslt:check-transform-modal` using the receiving endpoint and formula.
The map acts on the entire question, including literals in unchosen
branches. A diamond witness or box counterexample needs an image with
exactly one proper step. Path images with zero or several steps leave
that question open. A negative comparison is checked again because
the map can identify the two points.

Where the source relied on complete coverage, the receiver checks its
entire outgoing frontier. A row whose image takes zero or several steps
can drop out if the remaining rows cover every receiving target. Two
targets of the same sort can share a checked continuation when a
conversion proves them equal. Enumeration keeps both representatives.

An interpretation can also merge two names that a premise required
to be distinct. The corresponding inference instance is then invalid.
For a diamond witness that relied on this instance, transfer returns
`(modal pending collapsed-apartness RULE)`. A coverage proof can omit
the lost edge only if the receiver still verifies complete coverage.

For example, suppose `A` can step to either `B` or `C`. In a second
language the only route to `B` is `A → C → B`. The row for `C` still
covers all immediate successors of `A`, so a proof of `(box top)` can
travel. A witness for reaching `B` in one step cannot. The transfer
leaves that question pending. A fresh query can establish its new
answer. A changed source receipt must pass the original replay first.

If observation, replay or transport produces no service result,
`(modal pending internal-gap OPERATION)` identifies the missing outcome.
This diagnostic supplies no evidence about the formula.

### Comparing behavior

`lib/tcalc_gslt_behavior.metta` uses the same common-stage probes for
strong unlabelled bisimilarity. At every related pair, each move of
either term must have a reply from the other term leading to another
related pair. A one-state loop and a two-state loop can match. Adding
a possible move to a terminal state can distinguish them.

```lisp
(gslt:compare-transform-stages PROBES LEFT RIGHT LIBRARY ROUNDS)
(gslt:check-transform-behavior PROBES LEFT RIGHT RECEIPT LIBRARY WORK)
```

For `PROBES`, supply a listing of common stages, `(sequence ADVANCE INITIAL)`
with endpoints at natural ranks, or `(diagram ARROWS)` with endpoints at
named stages. The receiver supplies the same family. These schedules
also serve path search. Each observer checks the maps it uses.

The concrete search explores pairs of successors. It discards pairs with
unmatched moves until the relation stops changing. A receipt contains
the selected probe, endpoints, reading and a finite relation. Equal
points are related implicitly. Replay checks membership of the original
pair and asks `outgoing` for the complete moves from both points of every
listed pair. Sorts identify the points. The comparison observes the
branching structure, ignoring action names, costs and repeated edges.
The finite search can return `not-yet` on infinite systems.

Use an empty `(via)` to compare points at their own stage. For a finite
change of language, give each image in the route.

```lisp
(via (to TARGET
       (images (((point "Token" ("Before")) (point "Side" ("H")))
                ((point "Token" ("After"))  (point "Side" ("T")))))))
```

The source domain must be closed under all outgoing moves. Each source
point must have a unique image. The checker computes bisimilarity on
the whole declared domain and checks that every related pair has
bisimilar images. The comparison uses the selected reading throughout
the route. It makes no claim about states outside the declared domain.
In this example `Before` can move to `After`. The two sides of the coin
are both terminal. This map can transport behavior classes while losing
the move itself. Its reverse splits a behavior class and fails the check.
See `tests/tcalc/check_behavior.py`.

### Comparing infinite families by constructor

The same query can also find a finite proof when the terms grow forever.
Consider these rules in `tests/tcalc/stage_search.module`.

```text
Once: "Start"(x) ~> "Start"("Box"(^v.x));
First: "Begin"(x) ~> "Middle"("Box"(^v.v));
Second: "Middle"(x) ~> "Begin"("Box"(^v."Box"(^w.x)));
```

The first rule adds a binder on every step. The other rules alternate.
For comparing behavior, the three constructors form one class. The
receipt needs only the block
`(by-head (((head "Middle" 1) (head "Begin" 1) (head "Start" 1))))`.
The numbers are arities. Concrete execution still builds the full terms.

The checker finds all possible successor constructors and checks that
each is achievable for every payload. An unconditional rule on distinct
variables suffices. A more specific rule may suggest a move already
covered by a general rule. An equation may change a payload or relate
constructors outside the family. It must preserve every selected head.
If the check fails, the comparison falls back to exploring actual terms.
A receiver always reconstructs the family and checks every reply.

An interpretation can act on the family generated by several constructors.
For example, the following map from `Growing` to `Loops` wraps a payload
in a fresh binder. The compiler checks the operation templates at their
declared types. The comparison checks the image of every related pair in
the whole forward closure, which in this case includes `Middle`.

```lisp
(via (to TARGET
       (on ("Start" "Begin")
         (interpret (sorts)
           (operators ("Start" "\"Begin\"(\"Box\"(^v.x))"))
           (judgments)))))
```

This observation uses the outer constructor and arity. It applies to
ordinary signatures with unique constructor names and fixed outer
images. Payload-dependent branching can require a finer observation.

`tests/tcalc/check_behavior.py` states the verdict expected at six theories
of `tests/tcalc/stage_search.module`, and checks a step that builds a lambda
around a bound term.

### Generating routes

`lib/tcalc_gslt_growth.metta` supplies probes from authored growth. A stage
selector can be an application such as `("Grow" ("AddFlag" "Early"))`.
The module elaborator resolves it with the same parameter and scope checks
as an application inside a module. In a route, `(grow FACTORY)` applies
the factory to the preceding selector and derives the destination. It
carries the stage's relation environment through the extension's
renaming. `(grow FACTORY RELATIONS)` supplies the receiving environment
explicitly. Each route checks that the receiving table includes every
mapped tuple, including facts unused by the proposed path. It can add
facts. A collection provider must retain its mapped ports. A provider
that observes one step requires a step-preserving map.

Use `(gslt:search-transform-sequence ADVANCE SEED LEFT RIGHT LIBRARY ROUNDS)`
for a sequence. Its endpoints are `(at RANK SORT TERM)`. The function
`(ADVANCE RANK STAGE)` supplies one hop or the atom `stay`. The search
forms both routes from the adjacent hops. At probe index zero the common
rank is the larger endpoint rank, and each later index advances one rank.

Use `(gslt:search-transform-diagram ARROWS LEFT RIGHT LIBRARY ROUNDS)`
for a diagram presented by an arrow listing. Here the endpoints use stage
selectors as above. Supply `(arrows (arrow SOURCE HOP) ...)` or a function
whose application `(ARROWS INDEX)` returns `none` or
`(some (arrow SOURCE HOP))`. The producer enumerates pairs of finite words
of arrow indices. A word is usable where its arrows compose from the
specified endpoint. A pair supplies a probe when their destinations
coincide. With a filtered diagram whose arrows are generated by the
listing, this is a cofinal supply. Both modes return the same checked
path receipts and use the same search.

To check a path *in a particular diagram*, supply the original question
and your own producer. These operations reconstruct the endpoints, ask
the producer for the cited index, check membership among its alternatives,
then replay the path.

```lisp
(gslt:check-transform-stages PROBES LEFT RIGHT RECEIPT LIBRARY WORK)
(gslt:check-transform-sequence ADVANCE SEED LEFT RIGHT RECEIPT LIBRARY WORK)
(gslt:check-transform-diagram ARROWS LEFT RIGHT RECEIPT LIBRARY WORK)
```

The shorter `gslt:check-transform-stage-path` checks the two maps and
the path supplied in the receipt. It makes no claim about membership
in any independently supplied listing.

### Looking for a property across stages

When the target is unknown, the search needs one route from the input.
For example, to find any term of sort `Ticket`, give a stage-local
predicate. Here `arrows` lists the diagram and `(start)` is an
`(at STAGE SORT TERM)` point.

```lisp
(= (ticket $stage $sort $term $work) (== $sort "Ticket"))
(= (visits) (gslt:diagram-visits arrows (start) LNil))
!(gslt:observe-transform-stages (visits) (start) ticket LNil (rounds 0 3 1000))
```

`(gslt:sequence-visits ADVANCE POINT LIBRARY)` visits successive
extensions, counting from the stage supplied in `POINT`. A custom producer
can return `none` or `(some (visit STAGE (via HOP ...)))`. Give the result
to `(gslt:check-transform-observation VISITS POINT PREDICATE RECEIPT LIBRARY WORK)`.
The receiver checks the listed route and path, then applies its own
predicate to the reached stage, sort, value and available work.

A positive result witnesses a particular representative. Reading this
as OSLF reachability of a property of the whole diagram requires the
predicate to agree on equivalent terms and along the stage maps. For
eventual discovery, each true observation must succeed at all sufficiently
large work levels, the visits must be cofinal, and the local interpreter
must cover the relevant paths. An unsuccessful round gives `not-yet`.

### Looking for an inference across stages

Use the same visits for a judgment. Supply all arguments in the order
of the declaration. For example, a judgment whose last two ports depend
on the first can be asked as follows.

```lisp
(= (question)
   (at (stage "judgment_telescopes.module" "Data")
       (copied ("Zero") ("Tag" ("Zero")) ("Cert" ("Zero") ("Tag" ("Zero"))))))
(= (advance $n $stage) (grow "Relocate"))
(= (visits) (gslt:sequence-visits advance (question) LNil))
!(gslt:derive-transform-stages (visits) (question) LNil (rounds 0 1 10000))
```

Each visit checks formation at the source and after each hop. An extension
uses the original declaration sites. An interpretation maps judgment
names and applies the images of their argument terms. Search first uses
the declared inputs. If that finds no proof, it can also ask a formation
judgment for its indices given the two endpoints, and ask a local hypothesis
for its other fields given the subject. It also examines the premises
in order. An input may depend on the conclusion or an earlier answer.
Search drops inputs with unsatisfied dependencies until no more change.
These choices leave the written inferences intact.

Two calls to the same relation can need opposite directions. When input
selection alone fails, search tries the claim's arguments, nullary
constructors and a growing supply of closed terms. At depth `d` the
first `d` ranks denote variables in scope. Later ranks enumerate lambdas,
declared constructors with their arguments, and binary applications.
For a bare bag, set or vector constructor one rank selects the number
of elements and another selects their values.
The ranks describe syntax. The language still decides formation.

For example, run this from the checkout with `lib/tcalc_gslt_growth.metta`
imported. No function is given in the question. The rule `Use` needs
a function satisfying both `agrees` and `chosen`.

```lisp
(= (ops) (stage "tests/tcalc/judgment_search.module" "FunctionsInScope"))
(= (here 0) (some (visit (ops) (via))))
!(gslt:derive-transform-stages here (at (ops) (ready)) LNil (rounds 0 2 2500))
```

The first round leaves the question open. Round two finds the identity.
Each round revisits pairs of a visit index and a supply size with
increasing work for each fixed pair. A caller can replace the term
listing with a finite producer in
`(gslt:derive-transform-stages VISITS QUESTION SUPPLY LIBRARY ROUNDS)`.
The call `(SUPPLY STAGE CLAIM RANK)` returns zero or more closed terms.
Choose a supply that eventually offers jointly needed values together.

The result records the actual visit and the checked derivation, including
the selected instances. An extension carries the declaration origins
and transforms the argument values along with the sequents.
`(gslt:check-transform-derivation VISITS QUESTION RECEIPT LIBRARY WORK)`
looks up the visit, transports the question again and replays the
derivation against that exact conclusion in declaration order. It needs
neither the producer's input choices nor its suggestions. A miss at
finite work leaves the question open. This search does not enumerate
arbitrary external values or every model of a judgment.

`lib/tcalc_gslt.metta` also reads a GSLT through the clause scheme of MeTTapedia's uniform
compiler (`GSLT/Compilation/Uniform`,
`EquationRules.clausesOf` and `compile`, then `DemandTransformation.runRules`), in tcalc's own
syntax, over a set store:

```
!(import! &self "lib/tcalc_gslt.metta")
!(tcalc:gslt-write "Rho.module" "" LNil run "rho.tcalc")
!(tcalc:gslt-reach-write "Rho.module" "" LNil "Proc" "{\"PZero\"}" 2 LNil LNil "reach.tcalc")
```

| operation | answer |
|---|---|
| `(tcalc:gslt-text PATH THEORY SUPPLY RUN)` | the program as a string: the demand transforms of the clauses, and with `RUN` `run` the run's seed and commit, with `reach` those of reachability |
| `(tcalc:gslt-write PATH THEORY SUPPLY RUN OUT)` | the program written to `OUT`: `(tcalc:gslt-written OUT)` |
| `(tcalc:gslt-reach-write PATH THEORY SUPPLY SORT START N TARGETS RELATIONS OUT)` | the program whose run reaches every term within `N` moves of `START`, a term of `SORT`; an atom `(reached I)` for each of `TARGETS` reached, and `(stepped)` once a term with a move left takes a step |
| `(tcalc:gslt-query-write PATH THEORY SUPPLY SORT START N TARGETS RELATIONS OUT)` | the same program as a query: its run halts once every target is reached (below) |
| `(tcalc:gslt-run-write PATH THEORY SUPPLY SORT START RELATIONS OUT)` | the program whose run starts at `(current START)` |
| `(tcalc:gslt-clauses PATH THEORY SUPPLY)` | the clauses, `(tcalc:gslt-clauses CLAUSES)` |
| `(tcalc:gslt-place-text PATH THEORY SORT TERM)` | the place of a term at its sort, as tcalc writes it |
| `(tcalc:gslt-smoke-write PATH THEORY LIBRARY OUT)` | a program that asks one move from each transform's left side, its variables filled by the least closed terms of their sorts (a free name where a sort has none), with a marker `(fired I)` for each that takes a step, and one move from each congruence seed (below), with a marker `(congruence I)`: `(tcalc:gslt-smoke-written OUT RULES SEEDS CONGRUENCES)` |
| `(tcalc:gslt-static-write PATH THEORY LIBRARY OUT)` | the static program of the language, term formation and well-formedness (below): `(tcalc:gslt-static-written OUT SORTS ATOMS CONSTRUCTORS FORMED MISFORMED)` |
| `(tcalc:gslt-type-write-with POLICIES PATH THEORY CONTEXT TERM SORT OUT)` | a program asking whether `TERM` has `SORT` under the binder `CONTEXT` (a list of sorts, innermost first), with a marker `(typed)` once it has |
| `(gslt:read-module-in PATH THEORY LIBRARY)` | the language the module denotes, `(gslt:language LANGUAGE)`, or the refusal; `gslt:read-module-theory PATH THEORY` reads with no library |

`THEORY` is `""` for the module's entry theory, or a theory's name, applied to no arguments.
`SUPPLY` lists the labels the choices of a converse draw on (below). `LIBRARY` lists directories
where an import that is not beside its module is found. Terms are written in the module's notation
(`"NQuote"("PZero")`, `{P, ...rest}`, `^.p`, `#0`, `[q/#0]p`), and `RELATIONS` lists the atoms of the
relations premises query, each `(NAME (TERM ...))`.
A refusal is `(tcalc:gslt-invalid REASON DETAIL)`.

**Policies.** Each operation that writes a program has a form ending in `-with`
(`tcalc:gslt-reach-write-with`, `-query-write-with`, `-run-write-with`, `-write-with`,
`-text-with`, `-clauses-with`, `-static-write-with`, `-type-write-with`, and
`-type-write-language-with` for a language given as a value) that takes a list of policies first, each
`(AXIS VALUE)`; an axis it does not name takes its default, and the forms without `-with` take every
default. The program's first line names the policies it was written under.

| axis | values (default first) | what it chooses |
|---|---|---|
| `typing` | `check-open` (`check-when-scoped` on a language with an indexed family), `check-when-scoped`, `unify`, `check` | how a guard's question "has this term this sort here" is answered (below) |
| `search` | `raw`, `canonical`, `skip-internal`, `raw-classes`, `coverage` | what a reach program's atoms hold (below) |

For generative relations use [names in compiled rules](#names-in-compiled-rules).

### Adding a language

Start with two programs the language must distinguish. For instance,
`tests/tcalc/collection_alternatives.module` gives `Group` and `More` the
same argument sort and result sort. A rule for `Group` can mark its bag.
The same bag under `More` cannot be marked. The unnamed rule `Select`
admits both readings. `UseBoth` needs one of each in the same derivation.
This tests that naming a constructor, omitting a name and choosing a
different constructor at the next call have their intended meanings.

Choose the declarations for each distinction the language makes. A
single module can use several rows of this table.

| What the author specifies | What the implementation must preserve | Example under `tests/tcalc/` |
| --- | --- | --- |
| Names, binding and notation | Renaming a bound variable keeps its references. A declared operator retains its identity. | `application_roles.module` |
| Operations and reductions | Every legal contraction stays available in every declared context. Distinct derivations can have the same answer. | `collection_alternatives.module` |
| Indexed arguments | Earlier arguments determine the types of later ones. An index used in two places gets one consistent reading. | `judgment_telescopes.module` |
| Inference and local hypotheses | Shared unknowns agree across premises. A local assumption is available exactly in its scope. | `judgment_search.module` |
| Extensions and interpretations | A transported proof follows the declared operations and rule occurrences. New rules can enable new answers. | `indexed_carriers.module` |

For example, the judgment `view` asks for a value `v : TagValue n` and
a certificate of `Certificate n v`. The interpreter can use `n` to
choose candidates for `v`, then use both to choose the certificate.
Certifying `Tag(n)` does not certify `OtherTag(n)`. When formation
depends on a computation still to be performed, keep that obligation
open. A bound on search says how far the interpreter looked.

State the observation when adding control. A step filter selects legal
steps. If it preserves normal forms, it always leaves some move at a
reducible term. It can still keep just a loop and lose the exit.
A controller can have its own states and ordering, as in section 12.
Specify which answers it must find. A separately implemented proposal
can be checked against the declared rules. Such a check gives soundness
for that answer. Completeness and conclusions from absence each need
their own justification.

### Writing a module

A module says what a language is: its sorts, its constructors, which terms are equal, how a term
steps, and what holds of terms. This is ρ, the first theory of `tests/langdef/notation/guide.module`:

```text
Theory Rho {
  Types { Proc; Name; }
  Terms {
    Zero . Proc ::= "0";
    Drop . Proc ::= "*" Name;
    Quote . Name ::= "@" Proc;
    Par . Proc ::= "{" HashBag(Proc) sep("|") "}" ![flatten, unit "Zero", context];
    Send . Proc ::= Name "!" "(" Proc ")";
    Receive . Proc ::= "for" "(" x:Name "<-" Name ")" ^x.Proc;
  }
  Equations { QuoteDrop: @*n = n; }
  Rewrites { Comm: {for(x <- n) p | n!(q) | ...rest} ~> {?p[@q] | ...rest}; }
}
```

**Constructors.** A constructor is a line of grammar: its name, its sort, and how it is written.
What is not between quotes is an argument, in the order of the text. `x:Name` is the place where
the name of a binder is written, and `^x.Proc` is the body below it. If the text does not write
the name, its sort stands at the body: `Fix . Proc ::= "fix" ^x:Proc.Proc;`. If the arguments have
another order than the text, the constructor lists them behind its name, and there it can have an
argument that the text does not write: `Image(X, F, note:Note) . Set ::= "{" F:^x:Set.Set "|" X:Set "}";`.
A function that is an argument, and no body below a name, stands in brackets, `f:(Name -> Term)`.
A constructor of a family has sort parameters, `Pair[A,B] . Pair(A,B) ::= A "," B;`.

Words behind the line say how the constructor behaves. `flatten` and `unit "Zero"` are the laws of
a collection. `context` says that a step of an argument is a step of the whole, and `context 1`
says it of the first argument only. `App . Term ::= Term Term ![context];` stands for the rewrites

```text
Left: if s ~> t then (App s x) ~> (App t x);
Right: if s ~> t then (App x s) ~> (App x t);
```

Of a collection a member goes on, `{s | ...rest} ~> {t | ...rest}`. A body goes on below its
binder. If the language does not compute there, number the other arguments.

**Clauses.** Equations, rewrites and inferences are written alike, `Name: if A, B then C;`, without
`if` where nothing is asked. `Read, Write: n ~> pred n;` is one clause for each name. An inference
needs no name. Then it is called what it says, and so a proof that uses it can be read.

A clause can declare names and sort parameters, `Same[A](x:A, y:A): ...`. It seldom has to: the
places of a name give it its sort, and in `?p[@q]` the sorts of `@q` and of the whole give the one
of `p`. A name is refused if its places have different sorts, or if none of them tells its sort. The
constructors and judgments of these places stand in front of the block. If an inference asks a
judgment that only a later theory declares, its names wait for this theory. A misspelt name is a
new variable.

A step can lead to another sort. So nothing tells the sort of `r` in
`Twice: if s ~> r, r ~> t then (App s s) ~> (App t t);`, and the rewrite is read with each sort that
fits. With `Twice(r:Term): ...` it has one reading.

**Names and binders.** A name can mention the binders that stand around it. In `Comm` the process
`p` contains `x`, and `?p[@q]` is `p` with `@q` for `x`. What stands outside of a binder does not
mention it, so the highest place of a name decides: in `Eta: (Lam ^x.(App f x)) ~> f;` the function
`f` does not contain `x`. A condition of an inference is asked below the binders that its inputs
mention, and what it answers mentions them, too:

```text
Abs: if s ≡ t then (Lam ^x.s) ≡ (Lam ^x.t);
```

compares the two bodies with the same new name for `x`, as if it said
`if fresh x:Name in { ?s[x] ≡ ?t[x] } then (Lam ^x.?s[x]) ≡ (Lam ^x.?t[x])`. A condition can also
name the binder: `if x in a then new x. x = a. p ~ fail`. Binders with the same name are the same
to a name that stands below both. Where a place has binders with other names, they are counted from
the outside, so `(Lam ^y.s)` beside `(Lam ^x.s)` is the same function.

A name that the clause declares has the sort of its declaration and nothing more:

```text
Alone(y:Name): new x. x meets y ~> 0;
```

is about a meeting of `x` with another name. Without the declaration `y` can be `x` itself, too. One
that is declared and mentions a binder is a function, `y:Name -> Name`, and is written `?y[x]`. (In the
older form of this line, `Alone . y:Name |- new x. x meets y ~> 0;`, the declared `y` could be `x`.)

In a rewrite a step on a name, `if t ~> u`, is asked below the binders around `t`, and a test of all
members of `xs` below those around `xs`. Every other condition of a rewrite is asked outside of all
binders, so also `(App t a) ~> u` and a judgment about `t`. There `t` could not mention a binder, and
the rewrite would mean less than it says. It is refused if `t` stands below a binder elsewhere. Then
declare `t`, which says that it mentions none, or write the binder out, `scopedStep([Name], Term, (App
?t[#0] a), ?u[#0])`.

**Judgments.** A judgment is declared with its inputs, its outputs and its notation. The notation
holds in all clauses, as a condition and as what follows:

```text
Judgments { typed(Context, Term) -> (Type) ::= _ "⊢" _ "∈" _;  equal[A](A, A) ::= _ ≡ _; }
```

**What is only handed on.** Many clauses say nothing about the world in which they hold, or about
the store that a program changes. A judgment can name such an argument between brackets:

```text
Judgments { step([W:World], Prog) -> ([V:World], Prog); }
Inferences {
  Seq: if step(p, q) then step((Seq p r), (Seq q r));
  Skip: step((Seq (Skip) p), p);
  Save: step(W, (Save p), (Put W p), (Skip));
}
```

`Save` writes the worlds. The other two clauses leave them out, and then the world is the same on
both sides, and one that a condition changes is handed on. So a clause need not change when a
language gets a store. This is modular structural operational semantics (P. D. Mosses, *Modular
structural operational semantics*, 2004). A clause that mentions the world writes it everywhere, and
so does one with a condition behind another one that changes the world. In a notation
the brackets stand around what goes with the argument, `[W "⊢"] _ "→" _`.

**Lists.** Two constructors can make the lists of a language. `lists "(" Cons Nil ")";` among the
`Terms` reads `(a b c)` as `(Cons a (Cons b (Cons c Nil)))` and `(a b ...cs)` as a list that ends
with `cs`. `lists "[" Cons Nil sep(",") "]"` has commas. In such a language brackets around one term
are a list of this term.

`tests/tcalc/short_forms.module` has each short form beside the same thing written out, and what
is refused with it.

### Reading a module

`lib/tcalc_gslt_read.metta` parses the file with the grammar of the `.module` format
(`langdef/parsers/module_v1.cf`) by CeTTa's LBNF reader, and reads its tree declaration by
declaration as the format writes it (`ModuleSource.LbnfDecode`): a binder's name binds its
occurrences by index, `[r/#0]p` is an explicit substitution, `{..., ...rest}` a bag with a rest,
`#{...}` a set, `[...]` a vector, and a labelled BNF rule `L . C ::= ... ;` has the parameters
`argument:0`, `argument:1`, ... of its categories. The grammar reads a quoted name,
`«core-erlang-src:program»`, as the name between the guillemets, as Lean reads a quoted identifier,
where a constructor or an application is labelled: it is one label, written so, and nothing else
(`QuotedIdentifier.extension`: the expansion is a definitional extension). `(«a:b» Zero)` and
`"a:b"("Zero")` are one term, which the rule `(«a:b» x) ~> x` steps to `Zero`, and `(a Zero)` is an
application of the label `a`, which it does not (`delimited_label`, `delimited_label_spelled`,
`delimited_label_head`).

The module reader and the Transform printer share the identifier
alphabet in `lib/tcalc_gslt_ident.metta`. It applies to both module and
pattern inputs. Names such as `α`, `x₁`, `x'`, `v′`, `_π` and `𝔸` keep their
spelling. A repeated display name can receive a trailing underscore to
keep references to the outer binder unambiguous. Module notation reserves
`?` and `![` for patterns and modifiers. Other LBNF grammars retain their
own lexical policy.

Beside the format's declarations, CeTTa's grammar reads two extensions. The lexical rules of labelled BNF
that a presentation writes inside its `Terms` (the format of `lib/presentation`): `comment`,
`token NAME REGEX`, `separator` and `terminator` (with `nonempty`), `coercions C N` and `layout`
(`stop`, `toplevel`), and a list category `[C]` in a rule. They are the module's declarations, each of
its instance; as labelled BNF derives the abstract syntax from them, a list category `[C]` is a
vector of `C`, the levels `C1` ... `CN` that `coercions C N` declares are `C`, and the rest (the
regular expression of a token, a comment, a separator's string, the minimum size and layout) is
concrete syntax, which no clause reads. And an `Inductives` block, below.

The module is elaborated by its module algebra (`ModuleSource.Elaborate`;
`lib/tcalc_gslt_module.metta`). A theory is a value, its declarations in order, each with its origin:
the instance that introduced it and its name there. Applying a theory makes a fresh instance and
checks each argument is an instance of its parameter's theory: an argument built from the theory
is one (MeTTapedia's elaboration checks only this, by the instances an argument records), and so is
an argument into which the identity on names is a morphism of the theory's generic instance, the
theory applied to the generic instances of its parameters' theories (`IdentityInterface.signatureFits`):
it holds every sort with its carrier, every constructor's profile (label, category, parameters,
representation), every equation (its name aside), every rewrite and every lexical rule that the
generic instance declares (`structural_instance`). An instance of `ReaderInterface(s)` thus holds an
instance of `s`'s theory and what `ReaderInterface` adds to it. A `let` binds one value. The body extends through
the remaining joins, so `let n = Names() in P(n) \/ Q(n)` shares one
origin. Two applications create two instances. A join associates to the
right and merges declarations of the same origin. Conflicting definitions
or a label naming two origins are refused. An extension `T Blocks` adds
blocks to a value. `Exports` declare a sort or rename
it. An indexed family head from the same declaration follows the sort's rename through constructor
types, equations, and judgments. `Replacements` re-spell a constructor, keeping its origin and
following references. They match arguments by parameter name or collect a binary operation's
arguments into a collection. A binary operation becomes a bag only when it commutes, a set only when it
is also idempotent, and a collection only when it is associative with a unit. An `import "F" as q`
names the theories of the module file `F`, found beside the importing file or in a library directory,
as `q.T`. The language read is the entry `theory T(ARGS)`, or the only theory, or the theory named;
a module with several theories and no entry is a library, read a theory at a time.

Then, as elaboration reads the declarations (`ModuleSource.flatten`, `represent`, `inferSorts`): a name
written `(One)` is the nullary constructor `One` where the theory declares one; a collection
constructor that shares its carrier with another keeps its label, and so does a pending binary
algebra whose carrier another constructor holds as data, unless declared bare (`![bare]`); the
equations a replaced binary operation states of its collection constructor become its algebra
(flattening, with its unit), and leave the equations; an application of a bare collection constructor
to its collection is the collection; a metavariable filling an abstraction slot is eta-long, under the
binders of the slot's telescope; an application of an abstraction is the substitution it denotes,
`(subst ^x.b a)` is `[a/#0]b` and a chain `(subst (subst f a) b)` nested substitutions, while an
application of anything else is an application of `$eval`, which no rule reads further
(`eval_application`); a collection literal takes the kind of the position it fills; the sorts
constructors use and nothing declares are declared; the relations premises query get the argument
sorts their uses give them, learned round by round across every equation and rule
(`LanguageSortInference.inferLanguageSignatures`; `relation_signature`); and each equation and rule
has the sorts its positions give its variables, its queries read at those signatures, a declared sort
kept (`SchemaSortInference.inferTypeContext`). A constructor's evaluation policy and a sort's carrier
are read and carried by no clause, as `clausesOf` reads neither.

**Indexed families.** An `Inductives` block declares families
`F parameters (P : T, ...) indices (I : U, ...) : Type { C (field : V, ...) : R; ... }`, read as
`InductiveSyntax` reads them, and a family's sorts carry their parameters and indices as data. A type
in a telescope is quoted as a pattern. A name of the telescope is a variable, any other name is a
nullary application, and an application appends its argument. Arrows retain both endpoint sorts.
A dependent product also binds its parameter in the result. Reading a constructor signature does
not certify positivity or supply an induction principle. `F` is a constructor of the sort
`Type` whose arguments are its parameters and indices, and each `C` a constructor of `F` whose
arguments are `F`'s parameters, as a term writes them (`(Cons A n a xs)`), then its fields; each keeps
its telescope, the type of every argument and the sort of its result over the names before it. A
sort is then a name (`Nat`), a family applied to data (`Vec A (Succ n)`), or a variable of the
telescope (`a : A`, the sort its value names). A telescope that repeats a name, or names a family or
constructor visible in its block or inherited from a base theory, is refused (`IndexedNatVecSourceControls`: `shadowed_payload_rejected`,
`shadowed_global_rejected`). In a rule, an application of a constructor gives each argument the type
of its telescope at the arguments before it, so `(Cons A k x tail)` gives `x` the sort `A` and `tail`
the sort `Vec A k`, and a variable at two positions has one sort when the two sorts are one datum.
A label that heads a rule and that no constructor declares (`Add`, `Append`, `Fold`) is an
operation: its dependent type is not in the module (MeTTapedia's indexed route takes it from the
checking query, `IndexedInductiveAppendSource`), so its arguments determine no sort, the constructors
under them determine their own, and a variable that only an operation holds has none. The compiler
reads no rule's sorts, so the program of such a module is that of its rules, and a language with
equations would read them through the typing below. A sort no constructor forms (a family the block
does not declare, `List`, `Vector`, `Answer`) has atoms.

### A language's own notation

The `Terms` of a page say how its constructors are written, and a program can
read and write the terms of the language that way. `guide.module` in
`tests/langdef/notation/` has this theory, and a second one, `Unordered`,
with `+` and `*` and no order between them:

```text
Theory Calculus {
  Types { Term; }
  Terms {
    One . Term ::= "1";
    Add . Term ::= Term "+" Term;
    Mul . Term ::= Term "*" Term;
    Call . Term ::= Term "(" Term ")";
    Fun . Term ::= "fun" x:Term "=>" ^x.Term;
    priorities left Call > left Mul > left Add > Fun;
  }
  Rewrites { Beta: (fun x => b)(a) ~> ?b[a]; }
}
```

The program `guide.metta` beside it, which `make test-language-notation` runs,
reads, prints and matches texts of both:

```lisp
!(import! &self (library lang))
!(lang:use calc "tests/langdef/notation/guide.module" "Calculus")

; A text as a term, and a term as a text
!(println! (a-term (lang:parse calc "1 + 1 * 1")))
!(println! (a-text (lang:repr calc ("Mul" ("Add" ("One") ("One")) ("One")))))

; Texts as patterns and templates: $a is a variable of the program, and $b[x] is the whole abstraction x. b.
(= (twice calc#"$a"#) calc#"$a + $a"#)
(= (called calc#"fun x => $b[x]"# $a) calc#"(fun x => $b[x])($a)"#)
!(println! (a-sum (lang:repr calc (twice calc#"1 * 1"#))))
!(println! (a-call (lang:repr calc (called calc#"fun y => y * y"# calc#"1 + 1"#))))

; What cannot be read, or can be read in two ways, is refused.
!(println! (no-term (lang:parse calc "1 + * 1")))
!(lang:use loose "tests/langdef/notation/guide.module" "Unordered")
!(println! (without-an-order (lang:parse loose "1 + 1 * 1")))
!(println! (with-brackets (lang:parse loose "1 + (1 * 1)")))
```

It prints:

```text
(a-term ("Add" ("One") ("Mul" ("One") ("One"))))
(a-text "(1 + 1) * 1")
(a-sum "1 * 1 + 1 * 1")
(a-call "(fun y => y * y)(1 + 1)")
(no-term (LangTextRefusedV1 "line 1, column 5: \"*\" stands where a name, \"(\", \"fun\", \"?\", \"...\" or \"1\" can follow"))
(without-an-order (LangTextRefusedV1 "the text has two readings, (1 + 1) * 1 and 1 + (1 * 1)"))
(with-brackets ("Add" ("One") ("Mul" ("One") ("One"))))
```

**Reading.** An operator takes an operand only where a term of its sort can
stand. If two operators could take the same operand, the `priorities` line
decides: `>` goes from the tightest to the loosest, and `left` or `right`
says from which side operators of one group are taken together. Without an
order for the two, both ways count, and a text with two readings is refused.
Several lines add up, a theory can order the constructors of the theories it
joins, and lines that contradict each other are refused. An operator limits
an operand only on a side where this one is open, so `1 + fun x => x` needs
no brackets. The body of a binder goes on to the end of its row.

**Constants.** `Name ::= "let" | "let*" | "if";` in `Terms` declares constructors
without arguments that are called as they are written. The first one is
`"let" . Name ::= "let";`.

**Lists.** `xs sep(",")` is a list of any length. At the end of an operator
no word closes it: it goes on wherever its separator follows, until an outer
operator takes its operator, and of several such lists the one that began
last goes on. An operator that is itself written with the separator of a list
around it stands in brackets there.

**Names.** A name that is bound or declared is this variable, even where a
constructor without arguments is written like it. Any other word of the
notation stands for itself wherever the text can go on with it, and is a name
elsewhere. `«fun»` is always a name, and a name that is no identifier, such as
`«x-1»`, is written so. `"Add"(1, x)`, a constructor with its arguments, is a
text in every notation. The printer uses it where the notation has no text of
its own for a term, for instance if two constructors are written alike.

**Texts in a program.** `calc#"..."#` is its term where it stands, in a fact,
a pattern or a template. `$a` in it is a variable of the program, `#$a` if the
notation writes a `$` itself, and stands for a term in which no variable
bound around it occurs. `$b[x]` may use `x`; right behind the binder,
`x => $b[x]`, it is the whole abstraction. `...$rest` are the other members of
a collection. These texts are read in the `extended` profile; `lang:parse` and
`lang:repr`, which take strings, work in every profile. `lang:show` writes the
terms in any other data as texts.

**Rules.** Equations, rewrites and inferences can be written in the notation,
as `Beta` is, or with the names of the constructors,
`"Call"("Fun"(^x.?b[x]), a) ~> ?b[a]`, each rule in one of the two ways. In the
second one a name that nothing declares is a variable, unless a constructor
without arguments has this name or is written like it: `known(true)` and
`flip(true) ~> false` speak of the constructors that are written `true` and `false`.
A declared variable or a bound name hides the constructor. Where no rule of a module
is in its own notation, the format alone reads the module, and it does not know how the
constructors are written. There such a name is refused, and the clause declares it, or
calls the constructor by its name.

In an `Inferences` block, `typed ::= _ "in" _;` gives a judgment its notation.
After `not` the outputs of a judgment are written `_`, as in `not a in _`. At the beginning of a
premise `not` is a word, and a variable with this name is `«not»` there. If the language has a
word `not` of its own, `not a in B` has two readings and is refused. `(not a) in B` and
`not typed(a)` have one each. So it is with `if`, `then` and the other words of the format: where
a language has a word `then`, a step from `a then b` stands in brackets,
`if a ~> c then (a then b) ~> (c then b)`.

**Refusals.** A text that is no term is refused with its line and column and
with what can stand there, a text with two readings with both of them. All refused
clauses of a block are told at once.
`lang:repr` reads back what it writes, so a printed text is a text of this
term, up to the names of its bound variables. A term without a text, such as
one with a free name that contains `»`, is refused too.

### A purse beside every term

A `Layer` lays something beside the terms that a theory rewrites: coins, keys, a
number, time. The theory below does not know of it, and somebody else can have
written it.

```text
Theory PaidRho {
  Rho
  Types { Coins; }
  Terms { None . Coins ::= "none";  Coin . Coins ::= "coin" "." Coins; }
  Layer Paid . Account ::= Proc "with" R:Coins { Comm: coin.R ~> R; }
}
```

The head is like a line in `Terms`. It declares the constructor of the pair:
a term of the sort that steps, what stands beside it, with the name `R` for its rest,
and the sort of both together. Then come rewrites of the purse, each with the name of
the rewrite below that it goes with. A communication takes the coin on top. A rewrite
that the layer does not name leaves the purse as it is. The equations stay as they
are, and the rewrites of the theory that comes out are

```text
Comm: {for(x <- n) p | n!(q) | ...rest} with coin.R ~> {?p[@q] | ...rest} with R;
```

and nothing else. That a member of the bag can go on, the `context` of `Par`, adds no step to a
rewrite that leaves the other members as they are. So the layer leaves it out, and it gives
`...rest` to a rewrite that does not have it: `Go: a ~> b` becomes
`Go: {a | ...rest} with R ~> {b | ...rest} with R'`. This is so for a bag that flattens, unless the
layer names this rewrite, another rewrite does something else with the other members, or an equation
makes a bag equal to a single term. Any other context becomes a condition with purses,
`Left: if s with R ~> t with R' then (App s x) with R ~> (App t x) with R'`. A step inside pays from
the purse of the whole, and of several conditions that are steps each one gets what the one before
has left. So `P with R` has the steps of `P` for which the purse is enough, neither more nor fewer
(MeTTapedia, `LayeredAtSorts.modulo_iff_of_acceptsAtSorts`).

A rewrite of the purse speaks of the variables of the rewrite below.
`Write: key f, K ~> key f, K;` asks for the key of the file `f` that `Write` is
about, and puts it back. There can be conditions, too:
`Comm: if less(zero, n) then n ~> pred n;`. They are asked before those of the rewrite
below, so they know the variables of its left side only. A second layer can stand over
the first one, and it can speak of `R`.

A layer is refused, with the names of the declaration and the variable, where a purse
could not do its part:

* below, if a rewrite or a condition steps at another sort, if a condition is a path
  or asks a step of each member of a collection, if a judgment, an inference or an
  equation asks for a step, if another constructor makes a term of the sort of the
  pairs or an equation is about them, or if a rewrite has a variable `R`, `R'`, ...;
* in the layer, if the rest does not stand once on each side, if anything but
  constructors and variables stands around it, if the layer takes or asks what the left
  side of the rewrite does not have, or if there is no such rewrite, or several.

A theory with a layer is no instance of the one below, because its terms step only
beside a purse. `examples/tcalc_purses.metta` runs ρ with coins and commands with keys,
with a number and with time. `make test-tcalc-script-purse_layers` draws languages and
layers and computes the steps and what they pay by itself.

A rewrite with a condition, one with purses or one that the layer asks of the purse, costs more than
a context. Together with an equation that can be read backwards for ever, such as `@*x = x`, all
steps are found, but the search does not end. Without conditions it does: ρ with coins ends when it
has no more steps, and twice as many messages do not take more than sixteen times the work.

### The clauses

The program follows the clause layout of `clausesOf`. The compiler reads binding declarations on
source rewrites and equations before erasing the binder display names.

* the clause of each rule: its left side matched, a bag's or a set's elements picked from its list
  in turn and its rest wrapped; its premises as goals (a step premise's source instantiated at the
  premise's depth and stepped, its target matched; a relation query's request asked and its atom
  matched; a freshness condition decided; a quantified premise asked of its collection's list); its
  right side instantiated scope-correctly at depth zero (a value lifted from the depth where it is
  captured to the depth of its use, a rest spliced by unwrapping it, an explicit substitution
  instantiated). A name nothing binds is read as itself;
* the clauses of collections (pick, wrap, insert, unwrap), of scopes (numbers, lifting,
  instantiating), of lowering and abstracting, of quantified premises (none for no elements, the
  body's goals for a first element, then the others), and the two moves of a run, a step or an
  equation step at the place;
* for a language with equations, bags, sets or collection algebras: each equation's orientations at
  the sorts at which each, read as a rule, is typed (`EquationSorts.orientationSorts`), as a triple
  guarded to keep the binder representation, with its converse, which reads an instance back
  (lowering what the triple lifted, choosing what the instance leaves open, below) and is guarded to
  be an object term typed at the place; congruence, one clause per typed parameter of each
  constructor and the frames of binders, collections and lists; the laws of bags and sets at every
  type and of collection algebras at their category (`CollectionLaws`), guarded by typing; the
  clauses of typing, of object terms, of renamings, and of choice.

**Typing, by policy.** A guard asks `(typed (, CONTEXT TERM SORT))`: whether the term has the sort
under the context extended by some loose binders, with some free context (`TypingClauses.typed_iff`).
The `typing` policy says how it is answered (MeTTapedia, `SortCheckingPolicies`):

* `unify`: the Lean program's clauses: the term's constraints generated, then solved by first-order
  unification. It answers the question as asked.
* `check`: the term checked against the sort its place gives, under the context as given, with no
  binder added and no free name sorted (`checkHasType`): a bound index is looked up in the context,
  an abstraction checked at an arrow, a collection's elements at its element sort, a constructor's
  arguments at its parameters' sorts; a free name, an index beyond the context, an explicit
  substitution and an open rest have no sort. It answers another question, so `#0` in an empty
  context is typed by `unify` and not by `check` (`typing_index_unify`, `typing_index_check`), and
  with its binder supplied by both (`typing_index_bound`).
* `check-when-scoped`: checking where it settles the question, unification elsewhere
  (`directAnswer?`). On an object term (no explicit substitution, no open rest) with no free name
  and every index bound in the context, the two answer alike (`direct_iff_compiled`), and the term
  is checked; any other term, `(outside (, CONTEXT TERM))`, is unified (`typing_index_scoped`).
* `check-open`, the default on a language of simple sorts: an object term checked with an open
  context, `(infer (, CONTEXT SORT TERM OPEN))`; any other term unified. On every object term, for
  an expected simple sort and any initial context, it answers as unification
  (`OpenSortChecking.open_iff_compiled`, free names and loose indices allowed), as its clauses do
  what that checker does: a free name, and a loose index keyed by the index less the binders around
  it, is given the sort its first occurrence has and held to it at the others, in one assignment
  threaded through the term; a lookup leaves the assignment as it was; and every reading of a term
  is an alternative, each clause that matches it answering apart (`typing_free_*`,
  `typing_loose_*`, `typing_lookup_*`, `typing_nested*`, `typing_ambiguous_*`, each also under
  `unify`; the module
  format refuses a label declared twice, so two readings of one application are given as a
  language value). An indexed family is no simple sort, so a language with one defaults to
  `check-when-scoped`.

A guard of the collection laws types a collection at the empty context (`CollectionLaws`), so a bag
under a binder has indices beyond its context, which `check-when-scoped` unifies and `check-open`
checks; measured below. The check of an indexed family's constructor matches the sort's data against its result's
(`Cons` at `Vec A (Succ n)`: the term's `A` and `n` and the sort's are one datum each), checks each
argument at its type at the arguments before it, and reads a type that is a variable of the
telescope as the sort its value names (`typeSort`); the Lean program's typing has no dependent
sorts, so an indexed family is typed by checking under every policy.

Each orientation that would move a value out from under a binder is typed nowhere, so scope
extrusion read backwards is the converse of its other orientation, whose lowering
(strengthening) holds exactly when the rest does not use the bound index
(`ccs_extrusion_backward`, `ccs_extrusion_backward_uses`).

A left-side metavariable repeated under binders is checked at each occurrence. A
plain rule can compare both subterms directly when the binder depth agrees.
For example, the pattern `Pair(x, λ.x)` needs contextual matching: a free
`#0` at the first occurrence is `#1` under the lambda. Compiling it as a
literal equality test would also accept the captured `#0`. The plain rule
compiler reports `contextualMatch` for this pattern. In a declared equation,
both occurrences can use the same full permutation of the enclosing binders;
the produced side can still reorder them.

**Binding declarations** (`lib/tcalc_gslt_declared.metta`). An equation's binder names give each
metavariable its dependencies, the binders around its first occurrence on the matched side, and at
each occurrence the bound variables of those names there (`CoreReduction.coreAt`). A declaration that
gives every occurrence the capture spine of its dependencies is the capture convention, and the
equation carries none (`CoreDeclarations.canonicalDeclaration`). Any other is kept: π's restriction
exchange `PiNu(^x0.PiNu(^x1.P)) = PiNu(^x1.PiNu(^x0.P))` gives `P` the arguments `#0, #1` on the left
and `#1, #0` on the right, and its orientations, read under the declaration, hold the produced `P`
under a fresh name, the renaming `[1, 0]` of its value (`DeclaredTriples.declaredTriple`); the converse
reads the value back as a preimage. A rest beside the exchanged binders is spliced as a triple
splices it, its value renamed as a metavariable's is when it sits under them, and premises are asked
as a triple asks them, at the names the left side binds (`exchange_beside_rest`,
`exchange_with_premise`). Written with
anonymous binders, the exchange is the capture convention and relates a process only to itself
(`pi_capture_exchange`).

When the names do not specify a complete map, a positional renaming is
possible if each shared name keeps its slot and neither list repeats a
name. Thus `x y` can become `a b` or `x z`. Using `y z` would move `y`
and leave the other dependency unknown. The same check applies to
premises. Anonymous slots introduced by eta expansion remain positional.

A forward rewrite can also permute its binders. In `PermutingRule.module`,
`Start(Nu(^x.Nu(^y.p))) ~> Result(Nu(^y.Nu(^x.p)))` sends the body
`Out(#0,#1)` to `Out(#1,#0)`. Even in an equation-free presentation the emitted
step clause asks for the bound-index renaming directly. Binders inside
the captured body keep their own variables. A nontrivial declaration can
drop an input variable. Relation guards that only read binder-free patterns
over inputs captured at depth zero can precede the renaming. Declared uses
requiring other premise-site transports, a missing binder, or a permutation
not typed at the redex sorts give a `declaredBinding` refusal naming the rule.
An ordinary scoped variable-to-variable step carries the original binder
context into its output when checking the capture convention.

A forward rewrite may declare a metavariable to depend on any distinct subset of its
capture binders. Before discharging the premises, the step clause strengthens the matched
value by one `lower` goal for each omitted binder, starting with the highest index. These
goals also check variables that the right side drops. For example, at capture depth two,
`Out(#0,#0)` is admitted with dependency `[#0]` and has no match with empty dependencies.
A body containing only its own inner binders or references to the ambient context can satisfy
an empty declaration. At repeated input occurrences the declared index list and the capture
depth must agree.

Each produced occurrence supplies typed indices or constructor expressions in its use context.
For example, the images `[Join(#0,#1), #0]` for the full input spine send `Out(#0,#1)`
to `Out(Join(#0,#1),#0)`. The scope clauses lift the strengthened term into the use
context and instantiate its retained binders. Inner binders protect their own indices.
An index-only use takes the renaming path. A full input spine adds zero strengthening goals.
The two orientations of a declared equation still require full input permutations and index renamings.

In authored module text the same computation can be expressed with two ordinary applications:
`(subst (subst ^x.^y.p b) "Join"(b,a))`, beneath the new binders `a` and `b`.
The forward checker types each substitution body under an additional declared base sort
and its argument in the surrounding context. The explicit declaration representation carries
the computed arguments on the use of `p` itself. The CEK evaluator preserves
a supplied declaration when it wraps the source rule with its fresh continuation.

**Choice.** A converse reads an instance back to the other side of an equation, and some of that
side's values the instance leaves open: a variable the orientation drops (Chaos absorbing a process,
`{Chaos, P} = Chaos`, read backwards), or the value of an explicit substitution (a let's unfolding
read backwards). The goal `(choose (, SOURCE CONTEXT SORT))` is asked with the instance read back,
the place's scope and the sort of the value (a constructor's category, a variable's sort, `any` where
the equation determines none), so it is asked on demand and for one sort, and answers

* each part of the instance that is of that sort (typed there), lowered from the binders it occurs
  under: a value the instance uses occurs in it, so these are all the values that make the
  instance's occurrences (`choice_instantiation`, `choice_from_instance`);
* the data of that sort over the supply, in the place's scope: a bound variable of the scope at the
  sort, a name the supply lists, the empty collection at a collection sort, and a constructor of the
  sort whose label the supply lists, applied to data of its parameters' sorts (`choice_from_supply`).

A value the instance determines is always found; a value it leaves wholly open ranges over the data
of its sort, which the supply generates: with no supply the choice is finite, so a run within `N`
moves ends, and it ends wherever the supply generates finitely many terms of each sort asked. That is
where the GSLT's reachable set can be finite: every value an open choice may take gives its own term,
so a choice over infinitely many terms makes infinitely many reachable. Reachability is relative to
the supply, as the Lean program's data are (`DataClauses`: reachability is the union over supplies);
an instance's parts extend what a supply reaches, and every term reached is reachable.

### The demand transformation

Each clause `relation(input) = output :- goals` is the transforms of the demand transformation, over the
atoms

| atom | meaning |
|---|---|
| `(demand R x)` | the outputs of relation `R` at the input `x` are asked |
| `(answer R x y)` | `R` holds at `x` and `y` |
| `(R.i/j v ...)` | an instance of clause `i` of `R` has passed its first `j` goals, with the values `v` of the unknowns bound so far |

an entry `R.i.in` (a demand that the input matches starts an instance), per goal that asks a relation
a transform `R.i/j.ask` that asks it and a transform `R.i/j` that reads its answer, per condition one transform
`R.i/j` that checks it, and an exit `R.i.out`. Every transform only reads and makes, so a run over a set
space under step every is run in one space, by delta (`native/tcalc/tcalc_delta.c`), and from
given atoms reaches one space. A clause that is not moded would make an unknown; none is, and one
would be refused.

**The run.** With `run`, `(current x)` is the run's atom: `seed/move` asks the moves of the current
atom, and `commit/move` takes it and makes an answer of `move` current. Every firing keeps the run at
its atom or moves it along one move (`DemandTransformation.stepCorrespondence`); under `step one` and
`observe run` one run follows its moves (`lambda_run`). **Reachability.** With `reach`, the commit
reads instead of taking, with the count of moves left: from `(reach N x)`, `(reach M y)` holds for
every `y` a path of `N - M` moves reaches from `x`. The terms reached are those the runs reach within
`N` moves, since the atoms of the demand transforms only grow and each answer of `move` is a move.

**Search, by policy.** The `search` policy says what a reached atom holds (MeTTapedia,
`RepresentativeSearch`); each is an observation of its own:

| policy | `(reach M r)` holds for | observation |
|---|---|---|
| `raw` (default) | every term a path of `N - M` moves reaches | the raw endpoints after exactly `N - M` moves (`mem_atDepth_raw`) |
| `canonical` | the representative of every class a path of `N - M` moves reaches, a move that stays in its class kept as a move from the representative to itself | the classes reached after exactly `N - M` moves (`mem_atDepth_canonical`) |
| `skip-internal` | the representative of every class a path reaches with `N - M` moves between classes, a move that stays in its class not taken | the classes reachable, the moves within a class erased (`class_path_iff`) |
| `raw-classes` | as `raw`, each reached atom also read at its class, `(class M r)` | the raw endpoints read up to class, to compare with `canonical` |
| `coverage` | as `canonical`, with `(successor R C)` for each class `C` a transform step of the representative `R` reaches, and `(spelled R C X)` for each spelling `X` of `R` within two equation moves and class `C` a transform step of `X` reaches | whether the representative's steps cover its spellings' at classes (`CoversClasses`, below) |

A class here is a class modulo the presentation's equations and the laws of collections. Its
representative is computed by the program's own clauses, `(canonPlace PLACE)` and `(canon (, TYPE
TERM))`, as the normal form of the equations oriented into a terminating rewrite system modulo the
laws. Modulo the laws: each element its own representative, a bag's elements sorted, a set's sorted
with each once, and at a category with a collection algebra the nested collections of its kind
spliced, its unit left out, no element its unit and one element that element. The order is that of
atoms (by form, numbers, then strings by the rank atoms `(relation rank (cell S (cell N nil)))` the
program carries, lists in turn); the representative is a derived atom of the run, no field of a term.

No algorithm gives every presentation canonical forms of its equations: an interactive presentation
in MeTTapedia has no effective section (`historyTheory_no_effective_section`). The orientation is
partial, and a module is checked before a search by representatives is admitted on it: every
equation oriented by the measure; every critical pair of the oriented equations joined, so with
termination each class has one normal form; and every overlap of a rule with an oriented equation
covered (below). Where a check fails, `canonical` and `skip-internal` are refused with the
equation, the pair or the overlap, and `raw` and `raw-classes` remain (`raw-classes` then reads an
atom at the representative of the equations that are oriented, which may be finer than its class);
`coverage`, itself a check, asks the orientation only.

The equations are oriented from the presentation, by a decreasing measure: for each binder, the
number of its ancestors that neither bind nor are constructors with a binder parameter (a multiset,
compared as multisets), then the size. Each equation is read as one schema, by its shape:

| schema | equation | orientation |
|---|---|---|
| extrusion | `{B(^.P), ...rest} = B(^.{P, ...rest})`, `B` a constructor with one binder parameter whose body is the sort of a collection algebra | `B` outside: the binder's count falls by one, every other's stays |
| nil | `B(^.U) = U`, `U` that algebra's unit | `U`; with extrusion it gives `B(^.Q) = Q` where `Q` does not use the binder (`B(^.Q) = B(^.{U, Q}) = {B(^.U), Q} = {U, Q} = Q`), a binder fewer |
| exchange | `B(^.B(^.P)) = B(^.B(^.P'))`, the binding declaration permuting `P`'s two binders | a block of adjacent `B` binders in the order whose body is least; under the capture convention the equation relates a term only to itself |
| (trace) | no exchange permutes the block of a binder extrusion pulls out of bags | the block in the order whose body is least among those that keep the order of every two binders one component of the body uses: two binders no component shares are swapped by the equations (pulled into their components and out again, the other first), two that one component shares are not, so the orders of a block are the linearizations of its trace, and the least is its normal form |
| boundary | `D(..., B(^.P), ...) = B(^.D(..., P, ...))` | `B` outside |
| simple | a left side `C(...)` whose arguments are variables, ground terms or one level of a constructor applied to variables, at one argument position, every variable once; a right side with no binder using each variable at most once and no deeper | toward the smaller side, each side first rewritten by nil |

An equation no schema orients refuses the search: a conditional equation; a binding declaration
other than an exchange of two binders; an equation whose decreasing orientation has a collection on
its left, whose part a clause would have to match (replication's unfolding, idempotence and
distribution, `{Chaos, P} = Chaos`); or one no orientation of which the measure decreases (a
capability path, a let's unfolding).

**Critical pairs.** The oriented left sides are the schemas' (extrusion `{B(^.P), ...R}`, nil
`B(^.U)`, garbage `B(^.Q)` with `Q` closed, a boundary `D(..., B(^.P), ...)`, a simple left side), and
their overlaps are computed by unification modulo the laws of collections: each left side unified,
renamed apart, with the subterms of each other left side at the places that are no variable and
whose sort is its sort, a bag's elements in any order (AC), a rest possibly empty (the unit), and a
set's two elements possibly one (idempotence); a bag's unmatched elements go to the other side's
rest, and where both sides have a rest a fresh one is shared. Each unifier is an overlap, the
trivial one of a left side with itself at its root left out (Newman's lemma asks every peak joined,
so every overlap is checked). The overlap is instantiated with placeholders, a distinct one for
each variable: a free name where the variable is closed, and an opaque term of the body sort over
the bound index where it is a binder's body (a constructor the check adds to the language and no
rule or equation names); a rest is a placeholder element, and in a second instance empty. The pair
is joined when every equation step from the instance, in either direction, at any place, a law of
collections among them, keeps the representative. The check runs on the program's own clauses
(`tcalc:gslt-checks PATH THEORY`, which names the count beside the one the schemas' shapes give).

**Overlaps of rules.** A rule's step from a spelling is covered when a step of its representative
reaches the same class. Each rule's left side is unified with each oriented left side, either at a
place of the other of its sort, and checked under each unifier, as well as on its own: the rule's
variables placeholders of their own, a variable a premise steps (a congruence) a redex of its sort.

Admitted, among the test modules, with the critical pairs unification finds and the count the
schemas' shapes gave: ρ (`@(*N)` is `N`; no critical pair, the shapes' one being QuoteDrop's own
instance; four overlaps); CCS, with extrusion (its standard form: restrictions in front of a bag of
guarded components, the unused ones dropped, a block in its least order, a sum of no summands `0`;
eight pairs, six by the shapes: the same overlaps, a rest as a placeholder and as empty, nil and
garbage met in both orders, and no simple left side's own instance, which overlaps nothing;
twenty-five overlaps) and without, and under the capture convention (`CCSCapture`, the block in its trace order:
the two orders of restrictions no component shares are one representative); π without replication
under either convention (`PiWithoutReplication`, `PiCaptureWithoutReplication`; eight pairs, five
by the shapes); `CollectionReachability`, whose transitive rule's two elements of a set are two
placeholders, a set of two elements, on which the rule fires as on its representative; and every
module with no equation, λ and Petri nets among them. Refused: π and the ambients, for
replication's unfolding; `Absorbing`, `BinaryBag`, `ConditionalExchange`, `ExchangeBesideRest` and
`Lets`, for an equation not oriented; `TwoRestrictions` (two kinds of restriction, each extruded,
no exchange between them) for the pair of its extrusions, whose two orders no block joins; and
`CCSScopeRule` (a rule that forgets a restriction standing in a bag) for its overlap with
RestrictionNil, `{ν.0, ...}`, whose representative holds no restriction for the rule to forget. A
rule over two elements of a set also fires on the set spelled with one element twice, which its
representative holds once; that step stays within the class, and is no overlap of two left sides
but of the rule with the set's idempotence, a law of collections. An application of a label no constructor declares, an operation of a
language of indexed families, is its own representative. Replication (π, `CCSRep`, the ambients) is refused for its unfolding,
`!P = {P, !P}`; MeTTapedia's route for it is a reaction query over bounded presentations of the
replicated standard form (`PiPrenexForms.presentations`, `PiPartners.listed` with `reduces_listed`,
`Regions.Pi.exact_depth`): folding `{P, !P}` to `!P` makes a term smaller, but a run on the folded
spelling alone misses the reactions an exposed copy takes (`replication_requires_exposure`), so the
presentations expose copies up to a bound. A move that
stays in its class is kept by `canonical`: whether a class can take one more move depends on it
(`rho_internal_raw`, `rho_internal_canonical`, `rho_internal_skip`: `{0, 0}` has only moves within
its class, and a path of one move exists except when they are erased).

What a representative answers for is its class, not its spellings' moves. `mem_atDepth_canonical`
asks that the steps from a representative reach every class the steps of any of its spellings reach
(`CoversClasses`). The `coverage` search tests it at classes: from each representative it reaches,
the rule steps of the representative, `(successor R C)`, and those of its spellings within two
equation moves, `(spelled R C X)`, each read at its class; the condition holds there when every
spelled class is a successor class (`NAME.classes`). These samples and the overlaps agree on every
module of the tests, but one: the samples of `CollectionReachability` (`set_closure`) cover, since
no spelling within two moves of its classes holds an element twice, where its overlap does not. A
move of a spelling need not have a counterpart from the representative: in π, `{νx.x⟨x⟩,
0}` takes the restriction of `0` read backwards to `{νx.x⟨x⟩, νy.0}`, and its representative
`νx.x⟨x⟩` holds no `0` for that equation to act on, at any place
(`CollectionQuotientSearch.Restrictions.Pi.closed_typed_obstruction`). So a search by
representatives claims classes only: `canonical` and `raw-classes` agree up to class, never move by
labelled move. The admitted reach cases give the same classes. At a given count, `canonical`
holds every class the raw search holds, and on `rho_quote_drop`, `import_quote_drop` and
`ccs_extrusion` one more, a move sooner: from the representative a COMM fires that a spelling fires
only after an equation move (`@(*@0)` dropped to `@0`, a restriction extruded), and the raw search
counts that move. For closed ρ processes MeTTapedia proves such a
search exact at every depth: a normalizer of ρ's structural equations and an enumerator of the
classes one reaction reaches cover the classes, so the representatives at depth `n` are the classes
of the processes `n` reactions reach (`CollectionQuotientSearch.Rho.exact_depth`).

### Atoms: the correspondence with the Lean program

The Lean program's atoms are binary trees over numeric codes (`RootRewritesOnTheStep.encode`); the
tcalc atoms are the same atoms read structurally, one form per Lean form:

| Lean | tcalc |
|---|---|
| `encode (.bvar i)`, `.fvar x`, `.apply l args` | `(bv N)`, `(fv "x")`, `(ap "l" ARGS)` |
| `.lambda b body`, `.multiLambda k ns body`, `.subst body v` | `(lam O BODY)`, `(mlam K NAMES BODY)`, `(sub BODY V)` |
| `.collection kind elements rest` | `(coll vec\|bag\|set ELEMENTS O)`, `O` `none` or `(some "rest")` |
| `numeral n` | `z`, `(s N)` |
| a list, `encodeList`, `listRow`, `contextRow` | `nil`, `(cell H T)` |
| `typeRow`: a base sort, a composite type, an unknown | `(tc "Proc")`, `(ta arrow\|binder\|vec\|bag\|set ARGS)`, `(tv U)` with `U` `(fv "x")`, `(ul N)` or `(un PATH SLOT)` |
| `placeRow bound type term` | `(at CONTEXT TYPE TERM)` |
| `triple a b c`, the pairs and tuples of a relation's input | `(, A B C)`, `(, A B)` |
| `renamingRow ⟨targets, base⟩` | `(, TARGETS BASE)` |
| a relation `r` (a number) | its name: `step`, `equation`, `move`, `lift`, ... |
| `demandRow`, `answerRow`, `supplementaryRow (pair i j) values` | `(demand R x)`, `(answer R x y)`, `(R.i/j v ...)`, each unknown once |
| a clause's unknowns | `$v0`, `$v1`, ... in order of appearance in each rule |

Three conditions of the Lean program are relations it is given (`DemandRules.premiseRelations`);
tcalc decides them so:

* **freshness** of a name in a term (the source's own `checkFreshness`) is a relation of its own,
  `fresh`, by clauses over the term, a name against a name by the guard `(check (/= A B))`;
* **two names told apart** when typing binds a free name's sort (`TypingClauses.differNames`) is the guard
  `(check (/= A B))`;
* **a query** of a relation reads the relation's atoms, given with the run as `(relation NAME ARGUMENTS)`,
  and those of the relation `eq` the source provides (`Engine.builtinRelationTuples`), through one
  relation `query`; a relation's atom is read by the atom its arguments match, as for a moded relation
  (`QueryPremises.Moded`). A relation's atoms sit apart from the program's own, whatever its name
  (`relation_named_demand`, `relation_named_stage`).

**A query that stops.** `tcalc:gslt-query-write` writes the reach program with a halt atom:
`(found)` is made once every target is reached, so it asks for all of them, and `(halt (found))`
makes the space that holds it the outcome (section 1), so the run ends at its targets rather than at
the class of every term within `N` moves; the halt keeps the run by delta, where a rule's absence
check would not. The halt observes the query: whether every target is reachable within `N` moves is
answered as by the exhaustive run (`StopAtObservation.target_reachable_iff`), and nothing else the
stopped run shows is (`rho_quote_drop_found`, `rho_partial`). Several halt atoms would ask for any
target (`HaltDeclarations.seek_iff`). A target that is not reached is answered only once that
class is closed, so a negative answer costs what the exhaustive run costs.

**Observations.** `lib/tcalc_gslt_observe.metta` generalizes the query and its halt into one
declaration with parameters, an observation of a module's runs from a start:

```
!(import! &self "lib/tcalc_gslt_observe.metta")
!(tcalc:gslt-observe (observe (target (term "\"Two\"")) (modality must)) "Clock.module" "" LNil "Time" "\"One\"" LNil)
    ; (observed yes)
!(tcalc:gslt-observe (observe (ltl (then (term "\"Two\"") (term "\"Four\""))))) "Clock.module" "" LNil "Time" "\"One\"" LNil)
    ; (observed yes)
!(tcalc:gslt-observe-write OBSERVATION PATH THEORY SUPPLY SORT START RELATIONS OUT)    ; the program alone
!(tcalc:gslt-observe-policy OBSERVATION PATH THEORY SUPPLY SORT START RELATIONS)       ; its first line
```

An observation is `(observe ENTRY ...)`, each entry `(PARAMETER VALUE)`; a parameter left out takes
its default, and the defaults are the point the query writer and `(halt T)` stand at:

| parameter | values (default first) |
|---|---|
| `target` | `(term "T")`, a term in the module's notation (under canonical search, its class); `(class "T")`, its equation class; `(pattern "P")`, a tcalc pattern of the reached term; `branching`, a term with steps to two different terms (two classes); `normal-form`, a term with no step; any number of targets |
| `ltl` | a formula over targets, in place of them: `(eventually A)`, `(always A)`, `(until A B)`, `(then A B)` (A, and later or there B), or `(negation F)` of one of these, `A` and `B` targets; under `invariant`, must of its negation (no run satisfies it); under `(bounded N)`, may within `N` moves (a good prefix, or a run that ends, within them) |
| `combine` | `all`, each target (the query writer's `(found)`), or `any`, one of them (several halt atoms) |
| `modality` | `may`, some run reaches a target; `invariant`, no run does (the targets are the violations; with several each, no run meets all of them); `must`, every maximal run does (with several each, meets each); `(bounded N)`, some run does within `N` moves |
| `arrow` | `=>*` (zero steps or more), `=>+` (one or more), `=>1` (one), `=>!` (to a normal form) |
| `depth` | none, or `N` moves explored |
| `fuel` | `1000000`, or `K` units of work for the run; asked where the search is raw by default |
| `cardinality` | `first` witness, `(k N)` witnesses, or `all` |
| `returned` | `verdict`, a `witness` (or the witnesses), the `path` from the start to it, or a `count` |
| `search` | `canonical` where the module's checks admit it, `raw` otherwise; either, given, overrides |

The answer is `(observed VERDICT)` or `(observed VERDICT DETAIL)`, `VERDICT` `yes`, `no` or `unknown`,
with `(witness T)`, `(witnesses (T ...))`, `(path (T ...))` or `(counted N)`, and `(bound depth)` or
`(bound fuel)` for an `unknown`; a combination outside the family is refused with its reason: must
along `=>1` or `=>!`, a formula along an arrow other than `=>*`, or beside targets.

**The search.** An observation of spellings need not end on a module with equations, whose moves
reach every spelling of a term, without end where an equation grows a term. So an observation
that names no search is written under `canonical` where the module's checks admit it (every
equation oriented, every critical pair joined, every overlap covered), and under `raw` otherwise,
where it asks a `(fuel K)` and is refused without one; a `(search S)` given is kept. The program's
first line says which and why: `; observation: search canonical, admitted: ...`, or `; observation:
search raw, the search by representatives refused: REASON DETAIL`, or `..., given`.

The program is the query writer's: the module's clauses, an exploration, an atom per target reached,
a monitor and halt atoms. Under raw search the exploration's moves are the query writer's, a rule's
step or an equation's, so every spelling is reached and an equation move is a transition (a term
with one is no normal form); under canonical search a transition is a rule's step from a
representative, read at its class, and an equation move stays within the class. Without a depth
the exploration is a set of terms, `(seen X)`, `(after X)` for those a step reaches, `(oneStep X)`
for the start's successors and `(edge X Y)`; with a depth, the query writer's counted reach atoms,
and `(frontier)` once a term is reached with no move left.

**Monitors.** A run carries a monitor's state in atoms of its own, the product of the exploration and
the monitor, and the verdict is read off that state:

* must over several targets each: per target, the terms a path reaches without meeting it,
  `(avoid I X)`; a run misses target `I` where such a path returns to a term (`(escapes I X)`,
  `(mustFails)`) or ends at a term with no step;
* an invariant over several targets each: the set of targets a run has met, `(met (bits B1 ... BN)
  X)`, a bit set where the run meets that target; a run that has met each is the violation
  (`(metAll)`, `(violation X)`);
* a formula: the state of its automaton, `(mon Q X)`, `Q` `wait`, `armed` (for `then`: `A` met, `B`
  not yet), `good` or `bad`, read at each term of a run, the start first, by the truth of its atoms
  there: `eventually A` is good once `A` holds; `always A` bad once it does not; `A until B` good
  once `B` holds, bad once neither does; `A then B` armed once `A` holds and good once `B` does after
  it; a negation swaps good and bad. A good state is a good prefix, a bad state a bad prefix
  (LTL₃, Bauer, Leucker and Schallhart): `may` answers yes at a good prefix, `must` no at a bad one,
  and these alone halt the run. A run that ends at a term with no step, or returns to a term, with
  its monitor undecided, gives the formula the value it has on such a run, true for `always` and
  false for the others (strong until), read on the explored product at the run's end.

The atoms of a monitor are read off the targets' hits, `(hit I X)`; where an atom is false the
formula's monitor reads `(notHit I X)`, a rule's guards, so for a term or class atom the product
runs with the exploration and its prefixes halt the run, and for a pattern, a branching point or a
normal form, whose falsity has no guard, the product is formed at the run's end. The tests:
`observe_ltl_*` (a sequence that holds, `then_holds`, and one that fails, `then_fails`; eventually,
always, until and their negations on the clock, λ, CCS and ρ; unknown at the fuel),
`observe_clock_must_all*`, `observe_clock_invariant_all*`, `observe_default_*`.

An answer is returned on a prefix of the exploration when it is allowed for every completion of
that prefix, and the cut keeps that observation's answer only (`observe_clock_cut`: the run that
"reach two" cuts at two, read for "reach four", answers no, where the whole run answers yes;
`no_identity_extension`). A run grows by atoms that, once made, stay, so an atom that settles an answer
ends it by a halt; an answer that needs the whole exploration is read at the run's end, and is
`unknown` when the depth (with a term left at the frontier) or the fuel ends the run first:

| observation | the run halts at | answered at the run's end |
|---|---|---|
| may, first | `(hitAny)` or `(hitAll)`: a target reached, or each (`StopAtObservation.target_reachable_iff`, `HaltDeclarations.seek_iff`) | no |
| may, `(k N)` | `(hitK)`: `N` different terms reached, any `N` of them an allowed answer | no, with those reached |
| may, `all`; a `count` | | the witnesses; the count |
| invariant | `(hitAny)`: a violation, with its path; over several targets each, `(metAll)`: a run that met each | yes |
| must | `(mustFails)`: a cycle of steps that never meets a target (any), or one of them (each), for term and class targets (`cut_iff`, `maximal_runs_iff`) | no, at a run ending at a term with no step and missing a target, or a cycle for the other targets; yes |
| `(bounded N)` | as may | no: the `N` moves are the whole question |
| `=>!`, `normal-form` | | the normal forms, terms whose moves were asked and none came |
| may, a formula | `(ltlAccept)`: a good prefix (eventually: `A`; until: `B` after `A`; then: `B` after `A`; negated always: not `A`; negated until: neither `A` nor `B` before `B`) | no; yes on a run that ends or cycles undecided, where the formula holds |
| must, a formula | `(ltlReject)`: a bad prefix (always: not `A`; until: neither before `B`; negated eventually: `A`; negated then: `B` after `A`; negated until: `B` after `A`) | yes; no on a run that ends or cycles undecided, where the formula fails |

A term with no step is known only when every move it might have is derived, which a run of atoms that
only grow knows at its end: a monitor cannot halt at it (an absence of atoms is no atom that stays),
so must's no at such a term, the normal forms of `=>!`, and a formula's value on a run that ends
undecided are read at the run's end. A pattern target's complement has no guard (a guard reads only
variables its rule binds), so must over a pattern, a branching point or a normal form is answered at
the run's end as well. A `branching` target is a pair of steps, atoms that stay, and halts like any
other. Tests: `observe_*`, on a clock that goes from one to two to four (`Clock`), on λ (omega, a
term that grows), on CCS and on ρ.

Measured on CCS at three moves (the start and targets of `ccs_extrusion`, with the extrusion law and
without it, `ccs_without_extrusion`), the exhaustive run, on a loaded machine; with the law both
targets are reached under every policy, and without it neither:

| typing, search | with extrusion | without |
|---|---|---|
| `check-open` (the default), `raw` | 2.4 s, 200 MB | 1.7 s, 174 MB |
| `check-when-scoped`, `raw` | 67 s, 1.1 GB | 60 s, 1.0 GB |
| `unify`, `raw` | 127 s, 1.5 GB | 88 s, 1.2 GB |
| `check-open`, `canonical` | 0.02 s, 11 MB | 0.02 s, 11 MB |
| `check-open`, `skip-internal` | 0.03 s, 11 MB | 0.03 s, 11 MB |

Under `raw`, the run without extrusion holds 131,517 atoms, most of them the equation steps that move
a process within its class: a bag's elements in another order, a nested bag flattened, the unit
added or dropped, a restriction pulled in or out are each a term of their own; most of its guards
type bags under binders, which `check-when-scoped` unifies and `check-open` checks. Its endpoints
fall in one class, the start's, and with extrusion in two, the start's and that of `0` after the
reaction; the canonical search reaches the same classes, holding `0` from the first move on, where
the raw search holds it from the second, after an extrusion.

### The static program

A language's static part, term formation and well-formedness, is a program of its own:
`tcalc:gslt-static-write` writes the clauses of typing for the language's constructors (above),
read by the demand transformation, with no step. Its probes are the constructors' terms: each
constructor applied to the least terms of its parameters' sorts is asked at its category, with a
marker `(wellformed I)` once it checks, and the same application with its first argument of a base
sort replaced by an application of another sort (of a collection sort, by a collection holding one)
is asked too, with a marker `(misformed I)` were it to check. A sort no constructor forms has atoms,
a free name standing for one. For an indexed family a constructor is applied to the least data of
its telescope, each argument at its type at the arguments before it, and its term is also asked at
the sort of another constructor of its family whose data differ (`Cons Nat Zero Zero (Nil Nat)` at
`Vec Nat Zero`, `Nil Nat` at `Vec Nat (Succ Zero)`), which the index tells apart. A language with no
rule, such as a presentation, has no step program, and this is its translation
(`lexical_rules`, `indexed_nat_vec`).

### Refused, with the reason

What the reader refuses keeps its reason: a module that does not parse (the format's grammar does
not have it); a telescope that repeats a name or shadows a family or constructor
of its block; what elaboration refuses (an unknown name or
theory, an argument that is no instance of its parameter's theory, declarations that collide, a
replacement that cannot map the arguments, changes typing, or adds a law, an export renaming a sort
the theory lacks, an import of a module file found nowhere, a library read with no theory named); and
a rule or an equation whose variables, or a relation whose arguments, have no unique sort (at two
sorts, at no position that determines one, or read two ways). The compiler refuses by class and name
(`DemandRules.Refusal`): premises of a shape the clauses do not read (`premises`: a step premise's
source, or a freshness term, splicing a rest nothing before it binds; such a premise has no instance
at data, since a step whose splice stays open is no datum, so the rule never fires), a right side
with binder names (`binderNames`), a rest of a right side that nothing binds (`restOfResult`: the
reduct's splice never closes, so the rule has no step), a binding declaration the clauses do not read
(`declaredBinding`: an occurrence's arguments that are not bound variables, or a binding spine that is
no permutation), an equation neither of whose sides determines its sort (`equationSort`), typed at no
sort its sides determine (`equationUntyped`), or each of whose typed orientations leaves a variable
unbound (`equationUnbound`).

Modules of MeTTapedia's corpus that are refused, each for a defect of its own source: `Coins`
states a rule whose two sides are of different sorts (`Reveal` takes a `Coin` to a `Side`, so its
variable stands at both); `controls/Spellings` uses an undeclared `Out`; `readers/hol/HOLRStream`
declares `HOLRPrefix` twice, in `HOLRData.Data` and in `HOLRPrefix.Signature` applied to it, which
its join refuses (MeTTapedia's elaboration refuses its entry earlier, at the instance check, since
`ByteRecords.Data` is not built from `ByteRecords.ReaderInterface`); and `FeatureScene` writes a
premise `let S ~> T in`, which the format writes `if S ~> T then`. The entries of `HOLRData`,
`MeTTaToLean`, `LeanToLeanExport` and `LeanExportToMegalodon` pass arguments that are instances of
their parameters' theories by their declarations, not by construction. `MicromathKernel` compiles,
though its rules' two sides share no sort: the compiler reads no rule's sorts, as
`EquationRules.compile` does not, and the program is outside what the correctness of the clause scheme
covers, which asks a well-formed language.

### Tests and the census

`make test-tcalc-modules` runs `tests/tcalc/modules/gslt/` beside the readings by calls: per
`NAME.reach` a module, a sort, a number of moves, a start, targets, relation atoms and the labels of a
supply, and `NAME.expected` the targets reached and whether a step fires, written from the module's
semantics, with optional lines naming its policies (`typing`, `search`), an allocated relation
(`allocate`) and markers (`marker NAME PATTERN`, a tcalc pattern of an atom the run may make); per
`NAME.query` the same written as a query; per `NAME.type` a typing question under a policy, and per
`NAME.lang` one about a language given as a MeTTa value; per `NAME.observe` an observation and its
answer; per `NAME.checks` a module's critical pairs and overlaps, checked; per `NAME.classes` a
reach case run under `coverage`; per `NAME.run` one run's end; per `NAME.static` a module's static
program, and in `NAME.expected` how many of its probes check; per `refused_NAME.module` its refusal.
The process calculi and lambda modules are MeTTapedia's (`Rho`, `CCS`, `Pi`, `AmbientNu`,
`AmbientComm`, `FullLambda`, `Petri`, `CollectionReachability`); `CCSWithoutExtrusion`,
`CCSCapture`, `CCSScopeRule`, `TwoRestrictions`, `PiWithoutReplication`,
`PiCaptureWithoutReplication` and `PiCaptureExchange` vary them.

| case | what it shows |
|---|---|
| `rho_quote_drop` | channels equal only modulo QuoteDrop, at sort Name inside a process: one equation move, then a communication to `{0}` |
| `rho_apart_channels` | different channels: no communication and no `{0}` within three moves |
| `ccs_extrusion`, `ccs_without_extrusion` | a reaction that needs scope extrusion, lifting the rest under the binder; without the law, none |
| `ccs_extrusion_backward`, `ccs_extrusion_backward_uses` | extrusion read backwards lowers a rest that does not use the bound name, and only such a rest |
| `ambient_nu_open`, `ambient_comm_open`, `ambient_apart` | an ambient opened after extrusion; an ambient of another name never |
| `lambda_beta`, `lambda_under_binder`, `lambda_self_application`, `lambda_run` | β-reduction, under a binder with the index lowered, twice in succession, and one run |
| `petri_one_move`, `petri_two_moves` | a rule consuming bag elements; the bag law |
| `set_closure`, `vector_rest`, `vector_empty` | the transitive rule over a set and its law; a vector rest in order |
| `forall_all`, `forall_not_all`, `forall_empty`, `forall_under_binder`, `forall_under_binder_not_all` | a quantified premise over a bag, its elements captured where the bag is |
| `fresh_apart`, `fresh_occurs` | a freshness premise |
| `inferred_sort` | an equation whose variable declares no sort |
| `pi_exchange`, `pi_exchange_comm`, `pi_restriction_comm`, `pi_capture_exchange` | the written exchange swaps to `PiOut(#1, #0)` and COMM follows, with replication and without; read by the capture convention it never swaps |
| `ccs_capture_order`, `pi_capture_restriction` | the capture convention: a reaction beside a component of another restriction, whose other order is no move away; a block whose component uses both names keeps its order |
| `ccs_capture_one_class`, `ccs_capture_one_order` | the capture convention by representatives: two restrictions no component shares, in either order or each around its own components, have one representative; a component using both keeps their order, the other order another class |
| `ccs_scope_forget`, `two_restrictions` | a rule that fires on a restriction standing in a bag; two kinds of restriction in one bag |
| `observe_*` | observations: may, invariant, must and bounded, over one target, any or each; `=>1`, `=>+`, `=>*` and `=>!`; a term, a class, a pattern, a branching point and a normal form as targets; formulas (eventually, always, until, then and their negations); a witness, `k` witnesses, a path and a count; unknown at the fuel and at the depth; the cut of one query read for another; the search chosen and why (`Clock`, λ, CCS, ρ, π) |
| `checks_*` | the checks of a module: its critical pairs joined and its overlaps covered (CCS under either convention, π without replication under either, ρ, λ), an equation not oriented (π), a pair not joined (`TwoRestrictions`), an overlap not covered (`CCSScopeRule`) |
| `exchange_beside_rest`, `exchange_with_premise`, `exchange_without_premise` | the exchange beside a rest in a parallel composition, and under a premise that holds or does not, read under its declaration |
| `import_quote_drop` | the rho calculus read through an import of `Rho.module` |
| `assembled_comm`, `assembled_apart` | a calculus assembled from theories with parameters, a `let`, a join and an extension |
| `exports_rename` | an export renames a sort for the theory built on it |
| `replacement_bag` | a binary composition with commutative monoid laws re-spelled as a bag: the bag's algebra is the monoid's |
| `labelled_rules` | labelled BNF rules, their parameters `argument:0`, ... |
| `subst_chain`, `eval_application` | two binders applied in turn; an application of a term that is no abstraction stays one of `$eval` |
| `relation_signature` | a variable only queries sort, sorted by the relation's signature |
| `quoted_names` | constructors labelled by quoted names |
| `structural_instance`, `generic_instance` | an argument not built from its parameter's theory that holds every declaration of the theory's generic instance, also where the theory has a parameter of its own |
| `lexical_rules` | the static program of labelled BNF with lexical rules: list categories, precedence levels, tokens as atoms |
| `indexed_nat_vec`, `indexed_append` | vectors indexed by their length: the index as data in the typing, and append unfolding at the root (no congruence is stated, so what it leaves inside takes no step) |
| `typing_index_*` | `#0` in an empty context under each typing policy, with its binder supplied, and with a binder of another sort |
| `typing_free_*`, `typing_loose_*`, `typing_lookup_*`, `typing_nested*`, `typing_ambiguous_*` | open checking and unification: a free name at two sorts and at one, a loose index met under different numbers of binders at one sort and at two, a lookup between two uses of a free name, nested binders, and two readings of one label, the second typing what the first does not |
| `*_canonical`, `*_skip`, `rho_internal_*` | the search policies: the targets of the ρ and CCS cases reached by representatives; a class with only internal moves keeps a path of one move unless they are erased |
| `classes_*` | the coverage of the representatives' steps, sampled at classes, on ρ, π without replication under either convention, λ, Petri, CCS under either convention and `TwoRestrictions`; a class missed for `CCSScopeRule`; the coverage search refused on π with replication and on the ambients |
| `rho_quote_drop_found`, `rho_partial` | queries: `(found)` once every target is reached, and not with a target never reached |
| `delimited_label*` | a quoted label is one label |
| `RhoWithNew.module` | The allocation checks run directly through Transform, covering both private communication and explicit disclosure. |
| `choice_from_instance`, `choice_from_supply`, `choice_instantiation` | choices a converse leaves open, from the instance and from the supply, and a let read backwards |
| `unbound_name`, `relation_named_demand`, `relation_named_stage`, `reach_edges` | the modules of the reading by calls, read by steps: a name nothing binds, relations named like the reading's atoms, a relation with a cycle |
| `refused_*` | each refusal: an import found nowhere, an export of a renamed sort used under its old name, two instances joined, an argument that lacks a declaration of its parameter's theory, a repeated field name, a shadowing telescope, a library read with no theory named, a variable at two sorts or at none, each class of the compiler |

`tests/tcalc/modules/gslt_census.sh CETTA WORK DIR...`, run by hand, compiles every `.module` under
the directories and runs it once: per module the program compiled, with its count of rules, and a
smoke reach, whether the run finishes and how many of its seeds take a step; for a module with no
rule, its static program and how many of its probes check; or the first refusal with its reason.
The seeds are each rule's left side, its variables filled by the least closed terms of their sorts
(in a language of indexed families, in the order of the rule's context, each at its sort at the
values before it), and the congruence seeds, of depth 2: a rule whose premise steps a variable of its
left side has that variable filled by a redex of its sort, the filled left side of a premise-free
rule of that sort, so the congruence rule fires on a term whose step is inside it. A rule that
queries a relation has its seed run with the atoms its query premises ask, their arguments filled as
its left side is, so it fires where the relation holds. A library is read theory by theory;
`CENSUS_LIBRARY` lists directories for imports not beside their modules.

### Ordered answers from separate derivations

Import `lib/tcalc_gslt_cek_occurrences.metta` to query an authored evaluation
strategy with `(tcalc:cek-answers REQUEST ROUNDS PATH THEORY LIBRARY STRATEGY SORT START)`.
`first`, `(take N)` and `all` observe returned values in source-contraction
rounds. Each path contributes an occurrence. Two rules that produce the same
value therefore give two entries. Branches that need different numbers of
internal frame transitions reach the same round at equal source depth.

The response `(tcalc:answers VALUES STATUS)` reports `satisfied` when the
requested quota has been met, `exhausted` after closing every remaining branch,
and `pending` when further work is outstanding. For a looping branch beside
two proofs of Answer, taking two can be satisfied while all remains pending.
The entry checks closed constructor inputs at the submitted sort, including bound
variables under constructor binding fields. The must query uses the same check
for its input and its requested value. In `MixedRulePlacements.module`,
`Start(B)` returns `Result(B), Result(A), Result(B)` in source order. The
same module returns the identity abstraction `Under(^.#0)` from
`Pair(Under(^.#0),B)`. Writing that input binder as `^x.x` gives the same
answer. A single binder with index 1 is out of scope.
For a premise-free rule that needs a substitution or index shift, the
occurrence query runs the generated `instantiate` or `lift` goals with the
ordinary Transform scope clauses. Each guest rule has its own output
relation. In `SharedLambdaBody.module`, two rules apply when the bodies of
the two lambdas agree. The all-answers query returns `Ok` twice, and
unequal bodies give an exhausted empty answer list. A beta loop can keep
an empty answer list pending.

The clause representation uses `ask` as a data constructor. If the calling
space gives `ask` an executable meaning, import the compiler into a named
space and evaluate its query there with `(evalc QUERY SPACE)`.
The runnable example is `tests/tcalc/modules/occurrences/space-answers.metta`.

A range-restricted first-order
contraction can have a sequence of positive external query premises. An
optional final argument supplies an ordered, complete provider snapshot:

```metta
(closed (LCons ("pick" (LCons "\"Blue\"" LNil))
        (LCons ("pick" (LCons "\"Red\"" LNil)) LNil)))
```

Each atom of the snapshot must match a relation name, arity and argument sorts
inferred from the source module. The provider offers the same finite table for
every request to that relation. The contraction joins these atoms as actual
Transform reads and puts their ordinals into its edge in premise order. Thus a
single rule `pick(x) |- Start ~> Answer` can return Answer twice. Adding a third
atom identical to the first gives another occurrence. A later `pair(x,y)`
must agree on the previously bound `x`. Within one source rule the
lexicographic tuple of ordinals determines the order.

Omitting the snapshot uses an empty external table. With `(open ATOMS)`,
known values from earlier layers remain available. A request still open
at the first frontier with a matching query-bearing contraction becomes
pending. A terminal input can therefore exhaust immediately, and a zero
quota is already satisfied. Built-in equality, collection
permutations, binding operations and mixed auxiliary witnesses have separate evidence requirements.
For constructor rules whose recursive premises step captured operands, the
guest answer table records a rule ordinal and the ordered keys of its children.
Two proofs with the same result remain distinct, including in a conjunction
that joins on one output. A head can be a declared value for the caller while
a rule premise still asks for its raw guest reducts. The ordinary
reach query continues to observe distinct endpoints.

MeTTapedia's `QueryOccurrences.derive_exact` recovers the ordered source
witnesses after erasing provider ordinals. `IndexedQueryCompiler.fires_exact`
characterizes a Transform firing at specified ordinals.
`IndexedQuerySaturation.complete_table` reaches all such edges together
and proves their support closed under further firings. Sorting the tagged
edges recovers rule and premise order; erasing tags then gives the original
source word, with multiplicity.

## 12. Declared control and transactional search

`lib/tcalc_gslt_control.metta` installs control from a declaration and a GSLT module.
An agenda declaration gives the judgment and its successful result. The installer
turns the module's inference premises into pending goals. Each new goal retains
its own context arguments. An evaluation declaration gives the value constructors
and the ordered strict positions of a constructor. The installer generates the
corresponding contextual steps and value guards. The resulting program uses the
ordinary GSLT-to-tcalc compiler. The control fixtures include the same lambda
rules under different argument orders and different observations of one branching
proof search.

### Writing a term evaluation strategy

A sequential Strategy block refers to fields as they are named in the guest
theory. Pass the block as a string to `tcalc:cek-observe`, `tcalc:cek-answers`
or `tcalc:control-observe` in the declaration argument. For example:

```text
Strategy CallByValue for Lambda {
  Value { Lam(_); Ok; }
  Eval  { seq App(function, argument); }
}
```

Here `Lam(_)` accepts a lambda with any body. The wildcard count is checked
against the constructor's arity. The function field is evaluated before the
argument field. Writing `seq App(function);` gives call by name on the same
beta theory. If the signature puts `argument` first and `function` second,
the latter declaration resolves to slot 1 and continues to demand the function.
An unknown or ambiguous field is a generation error. A binder field requires
its own semantics and is refused by `seq`. A standalone string supplies one block for
the selected theory. The equivalent positional declarations below can also
be passed as ordinary MeTTa atoms. A block kept in its own file can be
passed as `(fs:read-text "CallByName.strategy")` from its directory.

You can also write the evaluation contexts themselves.

```text
Strategy CallByValue for Lambda {
  Value { Lam(_); Ok; }
  Focus {
    App(Value, ■);
    App(■, _);
  }
}
```

A hole `■` selects an operand that still needs evaluation. `Value` requires
that operand to have returned a declared value. A wildcard `_` leaves the
field alone, including any binder it contains. The first clause above can
select the argument only after the function has returned. Both clause orders
derive the same left-to-right sequence. To obtain call by name, keep only
`App(■, _);`. For right-to-left call by value, use `App(_, ■);` and
`App(■, Value);`. Separate constructors can have different sequences.

Each clause has the arity of its constructor and exactly one hole. Both the
hole and every field tested with `Value` must be ordinary fields. The
sequential compiler counts each written clause occurrence. With
`App(■, _);` and `App(_, ■);`, two clauses can act when fields 0 and 1
are pending. The diagnostic reports that pair. With `App(■, Value);` and
`App(Value, ■);`, neither can act in that state. The diagnostic lists the
settled fields of a witness, here the empty list. These witnesses concern
field readiness. Realizing a particular witness as a closed guest term also
depends on the guest grammar. A theory path can be qualified, as in
`for u.Lambda`, and guillemets quote an identifier such as `«apply-term»`.

### Selecting a strategy from its module

Place a `Strategy` block inside the `Module` braces, after the theory
definitions and before the optional `theory` entry. A module can declare
several strategies for one theory.

```text
  Strategy ByValue for Lambda {
    Value { Lam(_); Ok; }
    Eval { seq App(function, argument); }
  }
  Strategy ByName for Lambda {
    Value { Lam(_); Ok; }
    Focus { App(■, _); }
  }
  theory Lambda()
```

Pass `(strategy "ByName")` in the same argument as a standalone strategy.
The following example runs the completed module from the CeTTa checkout.

```sh
./cetta -e '!(import! &self "lib/tcalc_gslt_cek.metta")' \
  -e '!(tcalc:cek-observe (observe (target (value "\"Ok\"")) (fuel 4000))
          "tests/tcalc/modules/cek/LocalStrategies.module" "" LNil
          (strategy "ByName") "Term" "\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))")'
```

This returns `(observed yes)`. Selecting `ByValue` returns `(observed no)`.
The reference also works with the congruence and linear generators, answer
and must queries, and `(focus (cek (strategy "ByName")))` in an execution
profile. The explicit theory argument can be a qualified path such as
`"base.Lambda"`.

`(tcalc:module-strategies PATH)` inspects the ordered declarations as
`NamedStrategy` or `FocusStrategy` data. It requires no evaluator and
performs no field resolution. Lookup uses the selected theory and local
strategy name together. A missing reference reports its key; an ambiguous
one also reports its occurrence count. An ill-typed field gives a diagnostic
when its block is selected. Plain `gslt:read-module` and `tcalc:theory-def`
load the theory with no strategy selected. Imports bring theory definitions
into scope. A strategy for `base.Lambda` lives in the document that writes
that block. Each evaluation call reads the root presentation and its strategy
catalogue from the same parsed document.

A theory of judgments is asked questions, and a `Strategy` block can say how.

```text
  Strategy Answers for Adding {
    Given { sum(a, _, c); less(a, b); }
    computed: less;
    sum: all;
    *: first;
  }
```

`Given` names, for each judgment, the arguments that a question supplies. An
underscore stands for an argument that the answer supplies. The words after
it belong to the program that asks: here `less` is only ever computed, `sum`
wants every answer, and every other judgment wants one. The block changes
which questions find an answer. It never changes what the theory derives.
`tcalc:module-strategies` returns it as `(QuestionStrategy NAME THEORY GIVEN
WORDS)`. It evaluates no term, so an evaluator does not select it, and a
strategy for terms may have the same name.

If the theory has inferences for numbers in binary digits, two more blocks
after `Given` describe the representation and operations.

```text
  Strategy Answers for Numbers {
    Given { sum(a, b, _); less(a, b); gives(t, a, b, _); }
    Digits { (Zero); Even; Odd; (Off); (On); }
    Arithmetic {
      sum(a, b, _) by sum;
      less(a, b) by less;
      gives((Digitwise i j k), a, b, _) by digitwise;
    }
    *: first;
  }
```

`Digits` names the constructors for zero, for twice a number and for twice a
number and one. The constants for the digits 0 and 1 follow if an operation
takes digits. A constructor without an argument stands in brackets. A line of
`Arithmetic` names a judgment and an operation from
[Numbers in binary digits](#numbers-in-binary-digits). The operation
takes each distinct input variable once in written order and finds the
arguments marked `_`. The compiler checks the constructors, the operation
signature, the input positions and the number sort of the outputs.
The source inferences implement the arithmetic. In
`tests/tcalc/numbers_on_a_page.module`, the three valid strategies produce
identical Transform programs, including their first-answer selection.
The dedicated binary arithmetic machine has a separate cost test in
`tests/tcalc/check_computed_numbers.py`.

For recursive data, mark each field that must itself contain a value. The
following strategy returns a pair after visiting its right field and then
its left. An envelope may carry an unevaluated annotation.

```text
Strategy RightFirst for Data {
  Value { Ok; Pair(Value, Value); Envelope(Value, _); }
  Eval { seq Pair(right, left); seq Envelope(payload); seq Use(item); }
}
```

The CEK and linear generators accept these value patterns with either named
demand or a sequential family of one-hole contexts. For each data head the
demand order must cover exactly its required fields. The CEK generator
uses the existing continuation frames to visit them. The linear generator
emits a recursive value judgment. It also checks a constructed strict
operand in a guest rule, so `Use(Pair(Ok, Stuck))` cannot match its way past
an unfinished pair. In the example, `Pair(Fork, Ok)` can return while a
sibling computation keeps taking the `Spin` rule. The first-answer query
succeeds, the exhaustive query remains pending at its bound, and the
all-runs eventual-value query finds the avoiding cycle. The example runs from `tests/tcalc/modules/cek/RecursiveValues.module`.

Counting transitions along the CEK observer path includes the final halt.
For an already-ready value, `Ok` takes 2 transitions, `Pair(Ok, Ok)` takes 7,
and `Envelope(Ok, annotation)` takes 5 regardless of the annotation. The
raw Transform work budget counts different operations. MeTTapedia's
`metta/gslt/tools/check_native_value_returns.py` checks the value and frame
rules emitted by a live CeTTa binary against the selected strategy.

From a MeTTapedia checkout with the checker's Lean modules built, run the
following command with the path to the CeTTa executable.

```sh
python3 metta/gslt/tools/check_native_value_returns.py path/to/cetta \
  metta/gslt/examples/evaluation/RecursiveValues.module Term RightFirst LeftFirst Mixed
```

### Interpreting an authored strategy

From a Lean file in MeTTapedia's Lean package, export the rules of the
declared strategy and run them with `cetta --lang tcalc lambda.tcalc`.
The source and output paths are relative to the Lean file.
The export carries the strategy's words and constructor fields as
declarations. The interpreter uses the same rules for each declared word.

```lean
import Mettapedia.GSLT.Compilation.PrivateCalls.Export

#export_transform_strategy "../../metta/gslt/examples/evaluation/LocalEvaluationWords.module"
  "" "Normal" "lambda.tcalc"
```

In the emitted program, `PcCtor0` is the lambda constructor and
`PcCtor1` is application. A query can reduce below an enclosing binder.

```lisp
(query evaluate PcUnlimited PcSort0
  (PcCtor0 (outer. (PcCtor1 (PcCtor0 (inner. (PcCtor0 (ignored. inner)))) outer))))
```

The value is `(PcCtor0 (lam (PcCtor0 (lam ^1))))`. The history records the
field visit and the beta contraction. With zero contraction allowance,
the guest reports `PcPending` and the focused subject closed over the
binders visited on the way to it. A completed root miss is a scoped
absence premise in the emitted program.

The same exporter selects a declared comparison theory with
`comparing "Conversion"` following the four arguments. The
`MegalodonConversion.module` example uses `"Computation"` as the theory
and `"WeakHead"` as the strategy. Its `compare-observe` answers include
the chosen reductions, definition ranks and comparison evidence.

### Running an authored strategy in a space

Import `lib/tcalc_gslt_local_words.metta` and call `tcalc:word-generate`
with the module, theory, imports, strategy and sort. The last field of
`(tcalc:word-generated $lang $key $sort $code)` is an ordinary Transform
program. A receiver added during execution can act on its results.
In `tests/support/check_acting_modules.py`, the ByName strategy reduces
an application. A receiver that arrives during the run takes the answer
just as a fixed receiver would. A quoted receiver stays data.

### Private-call observers from earlier exports

The separate `tcalc:word-install` interface loads an existing library
that observes one term. It has no space in which a receiver could arrive.
The builder in `tools/rulec/build_private_call_observer.py` is parked.
It expects exported entry points and a constructor prefix that current
programs omit.

The following example describes the earlier packet format for the
`Normal` strategy from `LocalEvaluationWords.module`.

```lean
import Mettapedia.GSLT.Compilation.PrivateCalls.Export

#module_tree "LocalEvaluationWords.module" as Input
#export_private_evaluation Input "calculus.Lambda" "Normal" "normal.calls.json"
```

A compatible library built from this packet contains the selected call program and its constructor layout.
An installation keeps a pattern reader and reads source terms against this
layout. The installation represents the snapshot compiled into the library.

```metta
!(import! &self "lib/tcalc_gslt_private_calls.metta")
!(let $program (tcalc:word-install "./normal.so")
   (let* (($report (tcalc:word-run $program "Term"
                     "\"App\"(\"Lam\"(^x.x), \"Ok\")" (limits 1 8000)))
          ($_ (tcalc:word-close $program)))
     $report))
```

The report names the selected theory, strategy and query sort and carries the
observer's JSON value. A table report contains its status, paid work, ordered
replies and a shared term graph. A scoped reply also records unused guest
fuel and either `done` or `guest-pending`. The unmetered guest form
`(table WORK)` supplies a native work budget for either constructor class.
The form `(limits GUEST WORK)` also limits guest contractions on metered
artifacts, including first-order artifacts from the authored export. `pending`
on the table means the native work allowance ended before table completion.
A completed answer table can coexist with an infinite avoiding source run.

Use `(answers first WORK)`, `(answers (take K) WORK)` or `(answers all WORK)`
for publication in guest-contraction order. The observer completes successive
guest depths and compares equal-depth histories by source rule and ordered
premise proof. A finite quota yields `satisfied`. Completion with a smaller
answer list yields `exhausted`. A native work cut yields `pending` with the
answers from the last completed depth. In particular, a cheap discovery in
an unfinished depth cannot take precedence over an earlier source occurrence.
The ordinary `(table WORK)` report exposes discovery order.

Earlier libraries built with `--root-journal` also support `(root-journal WORK)`. This
runs the compiled guest-step service and records the first demand for each
request and each newly published proof tuple. Root arguments, replies and
ordered proof keys share a term graph in the report. The earlier builder
left this recording disabled by default.

For ordinary constructor rules, each proof refers to earlier entries in
the journal. A completed report covers every demand and output of the
source premise scan, including calls with empty replies.

A closed table from a `(limits GUEST WORK)` query lists the source replies,
including distinct proof occurrences and the redexes at guest cuts. A work
cut keeps the replies already present. Guest proofs are chronological and
omit administrative visit paths.

For evidence behind an ordered query, use `(answers-checkpoint DEMAND WORK)`.
It carries the same status, work and published answers as `(answers DEMAND WORK)`.
The report also contains the last complete guest depth and its full wave
before quota truncation, plus any interrupted depth and its available
replies. Each of these records may be absent. All term references share
one DAG. Proof occurrences are in guest order. A prefix published before a
work cut is retained.

With a provider built using `--schedule-journal`, `(answers-schedule DEMAND WORK)`
adds the native call schedule to that same checkpoint report. The journal
records nested table boundaries, requests, reply counts at reads, FIFO polls,
first publications, drains and admitted or denied work ticks. A completed
table has serviced every request and its last scans have current reply
counts. The outer tables correspond to successive guest depths and the
reported work to the successful ticks. The journal carries opaque term
identities for a single run.

`(answers-nested-roots DEMAND WORK)` adds term and proof readback for the
isolated root probes inside that schedule. Each probe uses the remaining
work of its enclosing activation. A miss is closed only after a drain with
an empty reply menu. An interrupted probe leaves the negative judgment
pending.

`(answers-root-calls DEMAND WORK)` also carries the inline guest calls in
the evaluator's shared table. Each recorded read supplies the ordered
reply prefix the caller saw at that point.

`(answers-caller-schedule DEMAND WORK)` adds evaluator call keys and the
structured receipts of their publications. The reads preceding each
publication determine the deliveries of named fields, root results, and
private suffix calls. Each opened level is read at the depth of the visit.
Every public answer carries a corresponding delivery from the last
completed native root table.

A provider built with both journal options also supports `(root-scans WORK)`
for the ordinary first-order guest-step service. It connects a root journal
and a scheduler journal using their native request and reply identities. A
completed activation records its premise reads with multiplicity, the
source replies, and the charge for the poll and the premise candidates. At
a work cut the observed reads and replies refer to the input snapshot.

### Observing the generated frame machine

The occurrence query `tcalc:cek-answers` measures breadth in guest
contractions. In `tests/tcalc/modules/cek/PublicationOrder.module`, both
alternatives require one guest rewrite. The envelope comes first in rule
order even when the pair reaches its CEK publication in fewer transitions.
A caller that enumerates raw CEK states breadth-first gets the pair first.

Pass `(limits FRONTIERS WORK)` in the breadth argument to bound how much
native work is spent opening each frontier. The usual integer argument
sets only the breadth allowance and uses the runtime's default work
budget. A work cut preserves the ordered answers from earlier frontiers
and reports `pending`. A finite demand satisfied by that prefix reports
`satisfied`. A zero work allowance opens no frontier. Use an optional
final integer on `tcalc:cek-replay` to bound the work of each replayed
frontier. An exhausted replay allowance reports `tcalc:replay-pending`.

The `tcalc:cek-must` query loads the same generated strategy and private
tables as `tcalc:cek-observe`. Its work budget covers the construction
of the full reachable graph. A completed graph supports a universal
verdict and, for a negative, a path to an avoiding terminal or a path
with a nonempty avoiding cycle.

Pass the strategy to the generator alongside the source module. For the lambda
example, `(evaluation (values "Lam" "Ok") (strict "App" 0 1))` declares that
`Lam` and `Ok` are values by their outer constructor. The numbers are zero-based
operand positions. On `App`, evaluate the function (0), then the argument (1).
Once both are values, the application is ready for its root rewrite. Write
`(strict "App" 1 0)` to reverse that order, or `(strict "App" 0)` to demand
only the function. For a known non-value constructor, an empty row such as
`(strict "App")` has the same effect as omitting the row. Its label must still be unique.
The source module supplies the rewrite rules in all three cases.

Run this example from the CeTTa checkout. It asks whether `(λx. Ok) (Ok Ok)`
can reach `Ok` under two strategies over the same beta rule.

```sh
./cetta -e '!(import! &self "lib/tcalc_gslt_cek.metta")' \
  -e '(= (ask-ok $strategy)
         (tcalc:cek-observe (observe (target (value "\"Ok\"")) (fuel 4000))
           "tests/tcalc/modules/control/CallByValue.module" "" LNil
           $strategy "Term" "\"App\"(\"Lam\"(^. \"Ok\"), \"App\"(\"Ok\", \"Ok\"))"))' \
  -e '!(ask-ok (evaluation (values "Lam" "Ok") (strict "App" 0 1)))' \
  -e '!(ask-ok (evaluation (values "Lam" "Ok") (strict "App" 0)))'
```

After the import returns `true`, the first query returns `(observed no)`.
It demands `Ok Ok`, a stuck application. The second returns `(observed yes)`.
It fires the outer beta rule, whose body discards the argument.

A sort may have no declared values. In `UnreturningOperand.module`, `Tick`
steps to `Still` and `Work` steps to `Done`. With
`(evaluation (values "Done" "Ok") (strict "Pair" 0 1))`, `Pair(Tick,Work)`
reaches `Pair(Still,Work)`. The first operand cannot return a value of its
sort, so the second operand stays at `Work` and the pair cannot fire its
root rule. Reversing the order exposes `Pair(Tick,Done)` first. Adding
`"Still"` to the values allows the root rule to return `Ok`.

The execution profile interface in `lib/tcalc_gslt_profile.metta` accepts
the same call-by-name order as the focus of a profile.

```metta
(exec-profile (focus (cek (values "Lam" "Ok") (strict "App" 0)))
              (valuation boolean) (resolver first-commit) (effects pure))
```

Pair this data with the theory using `tcalc:profile-def`. Use
`tcalc:profile-observe` to ask what the focused computation reaches.
`tcalc:profile-resolve` is a separate call that applies the declared policy
to the alternatives supplied by its caller.

A binding field may give its domain and body sort explicitly. For example,
`^body:[Key -> Expr]` binds a `Key` in a body of sort `Expr`. The control and
CEK generators keep this body under its binder while evaluating a strict
sibling. In `BindingBodySorts.module`, forcing the key of
`Keep(Later, ^.From(#0))` leaves `^.From(#0)` in the resulting box.
Both generators accept a single binder with this annotation. Requesting
strict evaluation of the binding field itself, a deeper arrow telescope,
or several names in that field yields a generation refusal.

### Reading a guest operand in the compiled term

`(gslt:operand-at WIRE PATH)` reads a path of zero-based application operands
in a term produced by `gslt:encode`. It returns `(some (at-port PORTS PART))`
with the native operand path and the selected encoded term. Both paths use
`LNil` and `LCons`. For example, on `And(False, And(True, Boom))` the guest
path `[1]` selects `And(True, Boom)`. Its encoded address is `[1, 1, 0]`:
enter the argument list, follow one tail and take its head. An absent operand,
an invalid index or a descent through the body of an abstraction returns
`none`. The caller's evaluation strategy determines whether it may contract
the term at a successful address.

### Eventual values on every maximal evaluation path

Import `lib/tcalc_gslt_cek_must.metta`. The two entries accept an authored
strategy or a previously emitted CEK module with its declared naming stem.

```metta
!(tcalc:cek-must (value "\"Answer\"") 5000 "Search.module" "" LNil
   (evaluation (values "Answer")) "Goal" "\"Start\"")
!(tcalc:cek-must-emitted any-value 5000 "Evaluator.module" "" LNil
   "Cek" "Goal" "\"Start\"")
```

`any-value` accepts every final state of the selected object sort.
`(value "TERM")` accepts a final state carrying that exact closed object
term. Initialization and observation use the module's actual eval, halt and
done constructors. For example, a value that appears as an argument in a
pending continuation does not yet satisfy the goal.

The response is `(tcalc:must yes)` when every maximal path reaches a matching
value. A negative carries either `(terminal PATH)` or `(cycle PREFIX LOOP)`.
The prefix begins at the loaded state. The loop begins and ends at the
same state and contains at least one transition. All certificate states
avoid the goal. In the search fixture, two rules publish Answer on
different derivations. The branch that remains at Spin forever still gives
a negative universal verdict.

The query uses raw physical moves, an empty relation environment and empty
name supply. It requires an equation-free module and closed constructor
trees at the supplied object sort for the start and an exact target.
The emitted entry checks the signatures of the constructors it uses.
A completed native Transform table supplies the reachable edges and the
deadlock check. An unfinished table returns `(tcalc:must pending)`.
The nonnegative integer budget counts native Transform work, including
administrative firings. Weak or strong fairness would restrict the infinite
paths by a condition on when enabled moves must occur.

For a checked, root-only evaluation strategy on ranked constructor trees,
MeTTapedia's `RootExecution.physical_value_must` identifies this final-state
observation with universal source evaluation. At a well-sorted loaded state,
`EvaluationCommitMust.compiled` carries the result to the committed runs of
the emitted Transform clauses. Its uniform case assumes that external
relation facts satisfy the declared sorts and data predicates. A finite maximal
commit trace cannot produce another committed move. An infinite trace
follows one run with infinitely many commits. The native suite separately
exercises strict frames with a nested value that is subsequently replaced.

In CeTTa's PeTTa dialect, `(tcalc:commit-first PLAN ANSWER)` runs a plan on
live named spaces. Import `(library lib_tcalc_control)`. A plan is an ordered
list. Its operations are:

| Operation | Effect on the current candidate |
| --- | --- |
| `(read S P)` | Select a matching atom in space S, keep it and bind P in the remaining plan and answer. |
| `(take S P)` | Select and consume one matching occurrence. Equal copies count separately. |
| `(make S T)` | Add the instantiated term T as data. |
| `(absent S P)` | Continue if no visible atom matches P. Bindings established earlier apply to P. |
| `(choose LEFT RIGHT)` | Try alternative plans with the remaining suffix in each candidate. |
| `(fail)` | Abandon this candidate, including its tentative writes. |

```metta
!(import! &self (library lib_tcalc_control))
!(bind! &stock (new-space))
!(bind! &sales (new-space))
!(add-atom &stock (item a))
!(add-atom &stock (item b))
!(add-atom &stock (eligible b))
!(tcalc:commit-first
    ((take &stock (item $x)) (make &sales (sold $x)) (read &stock (eligible $x)))
    (accepted $x))
```

This returns `(accepted b)`. The space keeps `(item a)` and the ledger gets
one atom, `(sold b)`. Reads, takes and absence tests see the candidate's earlier
writes, including writes through a space alias. Only a complete answer publishes.
Exhausting the alternatives gives no answer and restores all touched spaces.
A malformed control spine yields `InvalidTransformPlan` before execution. Host
exceptions unwind the transaction. Candidate order comes from the active PeTTa
search engine. Location revisions, transaction isolation and publication use
CeTTa's working spaces and shared transaction boundary.

`tests/tcalc/control_publication.metta` composes a generated logical observation
with a live transaction. A positive proof observation permits the attempt. A
negative or fuel-limited observation is returned with its original verdict.
The ticket is consumed only if the live publication conditions also hold.

`make test-tcalc-control-schemas` checks installation, generated programs and
the observation/publication example. `make test-tcalc-control-effects` compares
live results and final space bags with exhaustive executions of ordinary tcalc
rules and exercises contention for one occurrence.
