# Theory spaces and profiles

Fresh Prime spaces use `prime-common`, the proved shared material fragment.
Its laws have constructive graph, hyperset and well-founded interpretations.
Foundation, anti-foundation, classical logic, choice and universe strength
remain explicit commitments. Selecting another profile in one space does not
select it in another.

A space's theory belongs to one namespace. Prime's native higher-order logic
alone is selected with `(hol:profile base)` and judged with `hol:`. Every set
profile is a set theory over that base logic, selected with `(set:profile …)`
and judged with `set:`: the material fragment `prime-common` and its siblings,
and the HOTG set theory `megalodon-hotg`. `(set:signature base-logic)` names the
logic a set theory is over, `(hol:profile base)` for all of them; it is checked
on the profile's signature, which includes the base logic's declarations and
rules. A judgment of the other namespace is not interpreted in a space and
stays as written.

A program can declare its interpretation as ordinary, inspectable space data:

```metta
(set:profile megalodon-hotg)
!(set:of Empty)
```

This returns `set` in the preserved guest profile. The common profile states
existence of an empty set without declaring the guest's named constant `Empty`.
For a named space that already exists, use ordinary space operations:

```metta
!(add-atom &sets (set:profile megalodon-hotg))
!(set:of &sets Empty)
```

The libraries [hol.metta](../lib/profiles/hol.metta) and
[megalodon_hotg.metta](../lib/profiles/megalodon_hotg.metta) supply the same
declarations. Importing one into a fresh named space selects that space's
interpretation. The existing import rules still apply: `import!` creates a new
named destination or imports into `&self`.

## The preserved checking environments

The common profile contains membership and equality, empty-set existence,
pairing, union, infinity and extensionality. It also admits these precise
first-order schemata, universally closed over the indicated parameters:

```metta
!(set:known-proposition corePairing)
!(set:known-proposition (boundedSeparation 0 (set:eq 0 0)))
!(set:known-proposition (strongCollection 0 (set:eq 0 1)))
!(set:known-proposition (subsetCollection 0 (set:eq 0 1)))
```

Formula variables are indices. A Separation body has `n+1` free variables;
Strong Collection has `n+2`; Subset Collection has `n+3`. Bounded Separation
accepts `set:bottom`, `set:eq`, `set:mem`, `set:and`, `set:or`, `set:imp`,
`set:all-in` and `set:exists-in`. Collection uses the separate full formula
grammar: the same atomic and logical constructors, with `set:all` and
`set:exists` as its quantifiers. Bounded quantifiers in a Collection formula
must be expressed through membership guards and these full quantifiers.
Every index is checked at
its binder depth. Arbitrary predicates and unbounded Separation are not
admitted by the bounded grammar. Operational exhaustion is reported separately
from malformed source and does not refute the underlying law.

The [prime_common.metta](../lib/profiles/prime_common.metta) library makes the
default selection explicit. Three additional profiles reuse the same core:

| Profile | Additional law |
| --- | --- |
| `foundation-common` | First-order Foundation |
| `classical-common` | Excluded middle |
| `classical-foundation-common` | Both |

These are named theory fragments. Foundation here is not a claim of full
constructive membership induction, and the common fragment is not a complete
CZF, ZF, or AFA implementation. Finite cyclic graph values use the separately
qualified readouts described below.

`base` contains `prop`, `imp`, `all`, `eq`, defined `Falsum`, and the native
logical proof rules. It adds no set constants or set-theoretic axioms. The
existing declaration, datatype, and proof facilities can be used in this
explicit logical environment.

Datatype admission in this environment does not cite a HOTG set model. The
preserved concrete set-model witnesses and their model-derived laws are
available only in `megalodon-hotg`.

`megalodon-hotg` preserves the existing higher-order set signature: `In`,
`Empty`, `Union`, `Power`, `Sep`, `Repl`, `Eps_set`, and `UnivOf`. Its eleven
laws include membership induction and the four laws of the least-universe
operator. `Eps_set` is typed; its choice law remains an additional explicit
assumption, as in the preserved curricula.

This is an opt-in presentation of well-founded sets. It does not select
Prime's ambient membership, universe policy, or replacement foundation.
An interpreted hyperset membership is a different relation from this
well-founded host membership; the profile does not identify them.

The preserved C guest is not identical to Megalodon's preamble. In particular,
the C guest seeds Separation, declares `Eps_set` without its choice law, and
does not seed the preamble's function and proposition extensionality laws.
The spelling is preserved for the existing curricula; the manifest exposes
the exact presentation rather than treating its name as proof of fidelity.

## Inspecting the foundation

```metta
!(set:signature profiles)
!(set:signature manifest)
!(set:signature base-logic)
```

The profile list names every profile with the atom that selects it; in a
space of the logic, `(hol:signature manifest)` gives that space's manifest.
The base logic is the atom that selects the logic the space's theory is over:
`(hol:profile base)`.

The manifest records the profile name and digest, exact source signature
(including laws, schemata, definitions and checking rules), current adopted
capabilities, identity interpretations, and admitted context assumptions and
definitions. It also records the active native identity policy, regional
identity assumptions, typed context declarations and currently admitted type
computation rules. Admitted datatype and family constructions retain their
own origin and appear separately. Typed declarations are separate from admitted
set axioms: a declared inhabitant can itself be an assumption used by a proof. The
profile-source digest identifies the set signature rather than these additional
checking commitments.
`set:signature` without an operand retains its declaration view.
One proof's `pf:rests-on` view lists its logical assumption leaves; the manifest
also exposes capabilities that do not appear as such leaves.

The shared material sentences, their substitution and deduction
interpretations, and their logical compilation are kernel-checked in
Mettapedia. The native schema adapter is separately compared against the
checked compiler's outputs. These certificates concern the material fragment;
they do not establish a constructive interpretation of every operation of the
larger higher-order checker. Individual model proofs report host dependencies:
the existing HSet and ZFSet Strong Collection constructions use host Choice,
while the constructed-witness graph interpretation does not extract a witness
from erased existence. No native choice law follows from that host dependency.

## Changing a context

A proof receipt records the checking signature. A theorem checked under one
profile is not automatically reusable under another, even when its conclusion
uses only shared vocabulary. An explicit bridge or fresh checking must justify
that use. Independently authored logical proofs can check in both environments.

The rule covers every way of citing a theorem by name: a proof that cites it,
a recheck of it, the native package of a proof that cites it, and the use,
normalization or link of a package. Under another profile each is refused, and
the reason names the profile the theorem or package was checked under:

```metta
(Undetermined (hol:checked-under-profile self-imp-hotg megalodon-hotg))
(Undetermined (set:native-package-profile base))
```

A receipt of the other namespace is refused the same way: a set space that
cites a theorem of the logic answers `(set:checked-under-profile name base)`.

A native package cites an earlier theorem as a declared constant whose type is
that theorem's statement. Its receipt still requires the originating theorem
and its current dependency context; the package does not incorporate that
theorem's proof body.
Within one profile, a citation also needs the theorem to be published in the
same space and still current there, with everything it was checked against.

Removing the profile declaration returns the space to `prime-common`.
Restoring the original declaration permits reuse of retained proofs whose
other dependencies are still available. Conflicting declarations and unknown profile names select
no interpretation; no theory is silently chosen to resolve them. Repeated
declarations of the same profile agree.

An unsupported selection such as `(set:profile none)` keeps a space
uninterpreted. Withdrawal of a used rule invalidates the affected direct and
transitive citations and saved native packages. The same applies to declarations
and admitted type computation rules selected by the checker, including support
hidden behind a witness function or a definition. Local binders contribute no
unrelated global declarations. Schematic type and construction templates retain
their repeated-variable correlations under consistent renaming; publication pins
the exact stored artifact. Rechecking an imported theorem
also requires its record to pin every dependency actually used; rechecking
cannot turn a stripped dependency footprint into a reusable receipt.
Only an explicit axiom origin admits a new assumption through recheck.
Datatype, family and definition origins require their actual construction
admission and current profile; arbitrary origin labels confer no authority.

The profile declaration is context data, rather than a process-wide pragma.
It can be inspected, imported, or withdrawn using the existing space operations.
No global command-line switch is required.

## Qualified finite graph readings

The same retained graph can have several explicit readings:

```metta
!(set:interpret finite-graph aczel
    (equal (graph 0 ((0))) (graph 0 ((1) (0)))))
!(set:interpret finite-graph presentation
    (equal (graph 0 ((0))) (graph 0 ((1) (0)))))
```

These return `True` and `False`: Aczel equality identifies bisimilar roots,
while the presentation reading retains the authored graph. The
[qualified graph example](../examples/prime/sets/qualified_graph_readouts.metta)
also compares Scott identity, partial Foundation readings, member witnesses
and origin receipts.

`raw-unfolding` compares the complete rooted unfolding trees. The
`scott-canonical` reading repeatedly identifies equal raw unfoldings,
removes duplicate quotient edges and compares again. Kernel theorems prove
termination, the final Scott-extensional graph, coherent equality across
presentations and preservation of membership in both arguments. This is a
finite reading rather than a complete Scott anti-foundation universe.
`foundation` admits accessible roots, including those with unreachable
cycles elsewhere in the presentation. Reachable cycles are outside that
readout's domain.

Material member lists retain the first authored child in each material
class. Their order is presentation data, rather than a canonical order on
sets. `observed` retains the graph, returned result or fault, scope and
origin ledger. An origin receipt retains the complete source and its
occurrence index. Identifying material values does not identify those
receipts or make separate proof paths independent observations.

Known malformed closed input is refuted, open or unsupported input is
undetermined, and work or storage exhaustion is incomplete. Unknown
interpreters stay unevaluated. Selecting a readout does not adopt its full
set-theory profile. Unresolved origin indices and optional work budgets are
undetermined; a later binding can resolve them. A fixed nonnumeric input
shape is malformed even when its children contain variables.

Catalogue entries with different signatures remain separate theories.
Appearing in the catalogue does not make an entry a stronger extension of
the common material fragment; that comparison requires a proved interpretation.

The source deduction compiler has exact typed recovery of its retained HOL
target proof tree. Its typed receipt retains source declarations, adoptions,
origins, context and variable interpretation; bytes alone do not authorize
those assumptions. Structural logical equality requires the explicit
`hol-equality` rule bundle. Its native proof packages preserve their selected
ordinary or rule-constant representation, and dependent reuse checks their
current authority. Source interpretation, typed recovery and native replay
have separate qualification records.

## Bubbles: definitional equality per space

A theory space carries its own definitional equality, and the kernel
converts terms with that equality only. Two declarations shape it.

A definition admitted by `set:define` computes in its space. With addition
admitted by its two recursion equations, a vector of length `n` is, by
conversion alone, a vector of length `(add n zero)`, and the equation is
available as the identity proof `(refl n)`. A space with the same signature
in which `add` is only declared has no such conversion: there the vector moves
to length `(add n zero)` only by `id:eliminate` along an identity proof. The
recursion equations alone do not make `(add zero n)` compute at a variable.

`(set:irrelevant F J)` makes any two inhabitants of every instance of the
declared family `F` definitionally equal in its space and nowhere else. It is
admitted only when `J` checks against the identity it would make definitional,

```metta
(-> (x1 : A1) ... (xn : An) (p : (F x1 ... xn)) (q : (F x1 ... xn))
    (id (F x1 ... xn) p q))
```

so the space gains no equality its own declarations do not already prove. When
`J` is a declared assumption, the bubble rests on that assumption, as an
identity region rests on its uniqueness assumption. The published rule
`(type:rule (Irrelevant F) Irrelevant () J)` records `J` and appears in the
manifest with the other admitted rules. It rewrites nothing; only typed
conversion reads it. With `Even` declared irrelevant, `(pair zero p)` and
`(pair zero q)` are equal elements of `(sigma (k : nat) (Even k))` for any two
proofs `p` and `q`, by `refl`; in a space without the declaration the same
identity needs `J`. A declaration whose `J` does not check is not admitted and
stays unevaluated.

[bubble_arithmetic.metta](../tests/prime/theory_profiles/bubble_arithmetic.metta)
and [bubble_subset.metta](../tests/prime/theory_profiles/bubble_subset.metta)
show both, inside and outside the bubble.

## Validation and mathematical scope

The default correctness gate includes the portable common-profile, schema
resource and dependency-withdrawal fixtures. With a Mettapedia checkout,
`make lean-alignment-prime-common-set-profiles` rebuilds the mathematical compiler,
checks generated-source freshness, verifies its source and artifact hashes,
and compares native observations on all three evaluation routes. A retained
export is accepted only if it matches a fresh export from those checked sources.

`make test-prime-material-fixtures` replays the finite readouts and their open,
malformed, resource and authority controls without requiring Lean.
`make test-prime-typing-rule-context` checks isolation and restoration of the
checking API's admitted rule context. The Lean-dependent catalogue, finite
graph and source-proof checks are `lean-alignment-prime-profile-catalogue`,
`lean-alignment-prime-finite-graph-readouts` and
`lean-alignment-prime-profile-native-proofs`.
They retain checked source and proof-artifact hashes and distinguish native
replay from the generic mathematical contracts.

`make test-prime-profile-megalodon-hotg` runs the preserved HOTG fixtures.
`make test-prime-profile-megalodon-hotg-proof-export-v1` checks their exported
proofs with Megalodon, including rejection controls. Native default coverage is
kept separate from this profile's coverage.

The Lean model profile lives under
`ParameterizedPiSigmaId.Instances.MegalodonHOTG`; its concrete query and stream
integrations live under `PrimeComparisons.MegalodonHOTG`. Candidate imports of
either profile are forbidden by the foundation boundary gate. Generic Henkin,
set-model, universe-closure, and hyperset mathematics remain available under
their stated hypotheses. The existence of such a conditional model does not
select a native foundation.

The remaining foundation question concerns the language's required mathematical
environments, identity and observation, universe growth, and bridges between
extensional meaning, dependent judgments, and operations. Preserving this profile
supplies a comparison case; it does not answer that question.
