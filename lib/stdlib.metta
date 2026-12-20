; CeTTa Standard Library — precompiled into binary at build time.
; These equations are loaded into &self before user code.
; They are introspectable via (match &self (= ...) ...).

; ── Type declarations ─────────────────────────────────────────────────
(: id (-> $t $t))
(: if (-> Bool Atom Atom $t))
(: if (-> Bool Atom %Undefined%))
(: noeval (-> Atom Atom))
(: atom-subst (-> Atom Variable Atom Atom))
(: car-atom (-> Expression %Undefined%))
(: cdr-atom (-> Expression Expression))
(: ErrorType Type)
(: Error (-> Atom Atom ErrorType))
(: if-decons-expr (-> Expression Variable Variable Atom Atom %Undefined%))
(: if-error (-> Atom Atom Atom %Undefined%))
(: return-on-error (-> Atom Atom %Undefined%))
(: filter-atom (-> Expression Variable Atom Expression))
(: filter-atom (-> Expression Atom Expression))
(: map-atom (-> Expression Variable Atom Expression))
(: empty (-> Atom))
(: unique (-> Atom %Undefined%))
(: union (-> Atom Atom %Undefined%))
(: intersection (-> Atom Atom %Undefined%))
(: subtraction (-> Atom Atom %Undefined%))
(: unique-atom (-> Expression Expression))
(: remove-all-atom (-> Atom Expression Expression))
(: sort-numbers-atom (-> Expression Expression))
(: union-atom (-> Expression Expression Expression))
(: intersection-atom (-> Expression Expression Expression))
(: subtraction-atom (-> Expression Expression Expression))
(: =alpha (-> Atom Atom Bool))
(: if-equal (-> Atom Atom Atom Atom %Undefined%))
(: sealed (-> Atom Atom Atom))
(: capture (-> Atom Atom))
(: quote (-> Atom Atom))
(: unquote (-> %Undefined% %Undefined%))
(: switch-internal (-> Atom Expression Atom))
(: import! (-> Atom Atom (->)))
(: select (-> Atom %Undefined%))
(: hyperpose (-> Expression %Undefined%))
; An Expression codomain is a source-metatype demand in HE: a caller can
; retain the collection call as syntax. Use collapse's ordinary completion.
(: reify (-> Atom %Undefined%))
(: collect (-> Atom Expression))
(: fold (-> Atom Atom Variable Variable Atom %Undefined%))
(: fold-by-key (-> Atom Atom Variable Variable Atom Atom %Undefined%))
(: reduce (-> Atom Atom Variable Variable Atom %Undefined%))
(: once (-> Atom %Undefined%))
(: work-new (-> Atom Expression))
(: work-take (-> %Undefined% Number Expression))
(: work-budget (-> %Undefined% Number Expression))
(: work-cancel (-> %Undefined% Expression))
(: work-record (-> %Undefined% Expression))
(: work-route (-> %Undefined% Atom Expression))
(: work-count (-> %Undefined% Expression))
(: work-exists (-> %Undefined% Expression))
(: search-policy (-> Atom Atom))
(: new-space (-> SpaceType))
(: new-space (-> Atom SpaceType))
(: new-space (-> Atom Atom SpaceType))
(: new-space (-> Atom Atom Atom SpaceType))
(: space-set-backend! (-> SpaceType Atom (->)))
(: space-set-match-backend! (-> SpaceType Atom (->)))
(: space-len (-> SpaceType Number))
(: space:stack:peek (-> (Space stack) %Undefined%))
(: space:stack:pop (-> (Space stack) %Undefined%))
(: space:stack:get (-> (Space stack) Number %Undefined%))
(: space:stack:truncate (-> (Space stack) Number (->)))
(: space:queue:peek (-> (Space queue) %Undefined%))
(: space:queue:pop (-> (Space queue) %Undefined%))
(: space:queue:get (-> (Space queue) Number %Undefined%))
(: space:queue:truncate (-> (Space queue) Number (->)))
(: space:priority:peek (-> (Space priority) %Undefined%))
(: space:priority:pop (-> (Space priority) %Undefined%))
(: space:priority:get (-> (Space priority) Number %Undefined%))
(: space:priority:truncate (-> (Space priority) Number (->)))
(: space:map:shape (-> (Space map) Atom))
(: step! (-> SpaceType Number))
(: step! (-> SpaceType Number Number))
(: is-function (-> Type Bool))
(: type-cast (-> Atom Type SpaceType %Undefined%))
(: match-types (-> Type Type Atom Atom %Undefined%))
(: first-from-pair (-> Atom Atom))
(: match-type-or (-> Bool Type Type Bool))
(: get-type (-> Atom %Undefined%))
(: get-metatype (-> Atom Atom))
(: get-type-space (-> SpaceType Atom Atom))
(: _minimal-map-atom (-> Expression Variable Atom %Undefined%))
(: _minimal-retain-top-k-by-number (-> Expression Number Variable Atom %Undefined%))
(: _minimal-foldl-atom (-> Expression Atom Variable Variable Atom SpaceType %Undefined%))
(: _minimal-foldl-llist (-> Atom Atom Variable Variable Atom SpaceType %Undefined%))
(: _minimal-space-contains-exact (-> Atom Atom Bool))
(: _minimal-space-revision (-> SpaceType Number))
(: _collapse-add-next-atom-from-collapse-bind-result (-> Expression Expression Atom))
(: foldl-atom-in-space (-> Expression Atom Variable Variable Atom SpaceType %Undefined%))
(: foldl-atom (-> Expression Atom Variable Variable Atom %Undefined%))
(: add-reducts (-> SpaceType %Undefined% (->)))
(: add-atoms (-> SpaceType Expression (->)))
(: @doc (-> Atom DocDescription DocInformal))
(: @doc (-> Atom DocDescription DocParameters DocReturnInformal DocInformal))
(: @desc (-> String DocDescription))
(: @param (-> String DocParameterInformal))
(: @param (-> DocType DocDescription DocParameter))
(: @return (-> String DocReturnInformal))
(: @return (-> DocType DocDescription DocReturn))
(: @doc-formal (-> DocItem DocKindFunction DocType DocDescription DocParameters DocReturn DocFormal))
(: @doc-formal (-> DocItem Atom DocType DocDescription DocFormal))
(: @kind (-> Atom %Undefined%))
(: @item (-> Atom DocItem))
(: @type (-> Type DocType))
(: @params (-> Expression DocParameters))
(: get-doc (-> Atom %Undefined%))
(: get-doc (-> SpaceType Atom %Undefined%))
(: get-doc-single-atom (-> SpaceType Atom %Undefined%))
(: get-doc-function (-> SpaceType Atom Type %Undefined%))
(: undefined-doc-function-type (-> Expression Type))
(: get-doc-params (-> Expression Atom Expression (Expression Atom)))
(: get-doc-atom (-> SpaceType Atom %Undefined%))
(: __cetta_builtin-available (-> Atom Bool))
(: help! (-> Atom (->)))
(: help! (-> (->)))
(: help-space! (-> SpaceType (->)))
(: help-param! (-> Atom (->)))
(: module-space-no-deps (-> SpaceType SpaceType))
(: for-each-in-atom (-> Expression Atom (->)))
(: noreduce-eq (-> Atom Atom Bool))
(: sort-atom (-> Expression Expression))
(: retain-top-k-keyed-atom (-> Expression Number Expression))
(: unkey-atom (-> Expression Expression))
(: sort-strings (-> Expression Expression))
(: repr (-> Atom String))
(: sha256 (-> String String))
(: parse (-> String Atom))
(: parse-first (-> String Atom))
(: assertAlphaEqual (-> Atom Atom (->)))
(: assertAlphaEqualMsg (-> Atom Atom Atom (->)))
(: assertAlphaEqualToResultMsg (-> Atom Atom Atom (->)))
(: max-atom (-> %Undefined% Number))
(: min-atom (-> %Undefined% Number))
(: MathDomainError (-> Number Atom ErrorType))
(: ModuleImportCycle (-> String ErrorType))
(: ModuleParseFailed (-> String ErrorType))
(: pow-math (-> Number Number Number))
(: sqrt-math (-> Number Number))
(: abs-math (-> Number Number))
(: log-math (-> Number Number Number))
(: trunc-math (-> Number Number))
(: ceil-math (-> Number Number))
(: floor-math (-> Number Number))
(: round-math (-> Number Number))
(: sin-math (-> Number Number))
(: asin-math (-> Number Number))
(: cos-math (-> Number Number))
(: acos-math (-> Number Number))
(: tan-math (-> Number Number))
(: atan-math (-> Number Number))
(: isnan-math (-> Number Bool))
(: isinf-math (-> Number Bool))
(: size (-> %Undefined% Number))
(: size-atom (-> Expression Number))
(: index-atom (-> Expression Number Atom))
(: range-atom (-> Number Expression))
(: range-atom (-> Number Number Expression))
(: repeat-atom (-> Number Atom Expression))

(= (id $x) $x)

(@doc sort-strings
  (@desc "Sorts expression which contains strings in alphabet order")
  (@params (
    (@param "List of strings")))
  (@return "Sorted list of strings"))

(@doc sort-atom
  (@desc "Stable shortlex sort of an expression's children by their common parseable atom syntax. Use a typed list comparator when numeric or domain-specific order is intended.")
  (@params (
    (@param "Expression whose children should be ordered")))
  (@return "Expression containing the same child occurrences in canonical shortlex order"))

(@doc retain-top-k-keyed-atom
  (@desc "Retains the entries with the greatest numeric keys from an expression of (key payload) pairs. Original occurrence order is preserved, and earlier occurrences win boundary ties.")
  (@params (
    (@param "Expression of numeric-keyed entries")
    (@param "Maximum number of entries to retain")))
  (@return "Selected keyed entries in their original occurrence order"))

(@doc unkey-atom
  (@desc "Projects an expression of exact (key value) pairs to its values, preserving occurrence order and multiplicity.")
  (@params (
    (@param "Expression of keyed entries")))
  (@return "Expression containing each value in source order"))

(@doc repr
  (@desc "Reader-style representation of one atom in the active language. Prime emits its compact syntax; HE retains its established syntax. Native handles are debug text and are not guaranteed to parse back.")
  (@params (
    (@param "Atom to render")))
  (@return "Textual representation of the atom"))

(@doc parse
  (@desc "Strict parser for one atom in the active language. The string must contain exactly one atom, apart from surrounding whitespace or comments.")
  (@params (
    (@param "String containing the atom text")))
  (@return "Parsed atom"))

(@doc parse-first
  (@desc "Parser-stream style reader for the first atom in a string, ignoring any later text, including malformed trailing text.")
  (@params (
    (@param "String beginning with an atom")))
  (@return "First parsed atom"))

(@doc _collapse-add-next-atom-from-collapse-bind-result
  (@desc "Adds atom from collapse-bind result to the passed list")
  (@params (
    (@param "List to add an atom into")
    (@param "collapse-bind result to extract atom from, should be a pair of atom and bindings")))
  (@return "List with new atom as a head"))

(@doc superpose
  (@desc "Branches over the elements of one expression datum without first-class collection semantics. (superpose ()) produces computation zero; (superpose (())) produces one occurrence whose value is unit. Prime preserves ordinary Empty and fault occurrences rather than treating them as sentinels.")
  (@params (
    (@param "Expression whose elements become answer occurrences")))
  (@return "Nondeterministic answer occurrences"))

(@doc collapse
  (@desc "Compatibility spelling for reify in HE, PeTTa, and Prime. It batch-materializes a finite answer traversal as one expression datum. New portable code should use reify; use let, case, or fold when answers should remain streaming computations rather than collection data.")
  (@params (
    (@param "Computation whose visible occurrences are materialized")))
  (@return "One expression datum containing the visible occurrence sequence"))

(@doc reify
  (@desc "Canonical answer-observation boundary. Batch-materializes a finite answer traversal as one expression datum. The datum preserves visible occurrence multiplicity but promises no traversal order, completion receipt, or implementation-control representation. Dialect observation rules determine whether compatibility sentinels such as HE's Empty are visible.")
  (@params (
    (@param "Computation whose visible occurrences are reified")))
  (@return "One expression datum containing the visible occurrence sequence"))

(@doc select
  (@desc "HE-extended committed choice over nondeterministic results. The primary form (select results) returns one occurrence of the results: a declared search policy decides which, and without one it may be any. HE compatibility profiles omit their Empty sentinel; Prime treats Empty and faults as ordinary retained occurrences. The extended forms (select k results), (select (search-policy lane) results), and (select k (search-policy lane) results) expose bounded selection and explicit search-lane choice.")
  (@params (
    (@param "Result expression to evaluate")))
  (@return "Selected result, or a bounded packet in the two-argument extended form"))

(@doc collect
  (@desc "Compatibility collector over nondeterministic results. Evaluates the result fan-out and packages the visible occurrence sequence into one expression. HE compatibility profiles omit their Empty sentinel; Prime retains Empty and fault occurrences. Prefer reify in new code when no explicit search policy is needed. The policy form (collect (search-policy lane) results) keeps the lane choice explicit; neither form promises a semantic result order.")
  (@params (
    (@param "Result expression to evaluate")))
  (@return "Collected expression of surviving result occurrences"))

(@doc hyperpose
  (@desc "HE-extended nondeterministic branch interface with the same pure result frontier as superpose. Reify and the HE compatibility spelling collapse expose the active traversal without promising a semantic result order. For syntactically eligible static branch lists, (pragma! num-threads N) or --num-threads N with N greater than 1 enables OS-threaded branch execution for once/select 1 and collection. Branches that depend on named registry handles, nonportable grounded values, or external/global runtime interfaces stay on the sequential fallback. Ordinary visible effects such as println! remain user responsibility.")
  (@params (
    (@param "Expression containing branch expressions")))
  (@return "Nondeterministic branch results"))

(@doc fold
  (@desc "HE-extended fold over nondeterministic results. Evaluates a result fan-out and folds its visible occurrences into one accumulator without first packaging them into an expression. HE compatibility profiles omit their Empty sentinel; Prime folds an inert Empty datum normally and does not silently discard fault occurrences. The primary form is (fold results init $acc $item step). The policy form (fold (search-policy lane) results init $acc $item step) keeps the same lane and ordering controls as select and collect. Each fold step must produce exactly one result under the active profile. If the step is order-sensitive, the final value follows engine/policy traversal order rather than a semantic ordering guarantee.")
  (@params (
    (@param "Result expression to evaluate")
    (@param "Initial accumulator value")
    (@param "Accumulator binder")
    (@param "Current item binder")
    (@param "Step expression that yields the next accumulator")))
  (@return "Final accumulator value after folding the surviving results"))

(@doc fold-by-key
  (@desc "HE-extended grouped fold over nondeterministic results. Evaluates a result fan-out, computes one grouping key per visible occurrence, and folds each group into its own accumulator without first packaging the full result set by key in user code. HE compatibility profiles omit their Empty sentinel; Prime treats inert Empty as ordinary data and does not silently discard fault occurrences. The primary form is (fold-by-key results init $acc $item key step). The policy form (fold-by-key (search-policy lane) results init $acc $item key step) keeps the same lane and ordering controls as select, collect, and fold. The key and step expressions must each produce exactly one result under the active profile. Results are emitted as two-element expressions (key accumulator), one for each key, as a bag; a declared search policy fixes their order.")
  (@params (
    (@param "Result expression to evaluate")
    (@param "Initial accumulator value for each key")
    (@param "Accumulator binder")
    (@param "Current item binder")
    (@param "Key expression that yields the grouping key for the current item")
    (@param "Step expression that yields the next accumulator for the current item's key")))
  (@return "Grouped fold results as two-element expressions of key and final accumulator"))

(@doc reduce
  (@desc "Compatibility alias for fold. Prefer (fold results init $acc $item step) in new code. The policy form (reduce (search-policy lane) results init $acc $item step) remains supported for legacy call sites.")
  (@params (
    (@param "Result expression to evaluate")
    (@param "Initial accumulator value")
    (@param "Accumulator binder")
    (@param "Current item binder")
    (@param "Step expression that yields the next accumulator")))
  (@return "Final accumulator value after folding the surviving results"))

(@doc once
  (@desc "Compatibility alias for select. Prefer select in new code. The policy form (once (search-policy lane) results) is supported for legacy call sites that still want explicit search-lane choice.")
  (@params (
    (@param "Result expression to evaluate")))
  (@return "First visible occurrence encountered under the active traversal policy"))

(@doc work-new
  (@desc "HE-extended retained computation. Answers a handle on the computation of its argument, which is not evaluated yet: a native handle of kind work, owned by whatever holds it, so the computation is released with its last holder or by work-cancel. The handle's other forms advance the computation by prefixes, budget it, cancel it and describe its route; unlike select, taking a prefix commits nothing.")
  (@params (
    (@param "Computation to retain")))
  (@return "Work handle"))

(@doc work-take
  (@desc "Advances a retained computation until it has given k more answers, completed, or spent its budget. Answers (taken (a1 ... aj) state), the state being more-possible, complete or paused; the answers after the prefix stay with the handle, each to be taken once. Effects happen when their answers are produced, never again.")
  (@params (
    (@param "Work handle")
    (@param "Number of answers to take")))
  (@return "(taken prefix state)"))

(@doc work-budget
  (@desc "Bounds each later take of a retained computation to n transitions of its machine; a take that reaches the bound pauses at an answer boundary and the next take continues there. Zero removes the bound.")
  (@params (
    (@param "Work handle")
    (@param "Transitions per take")))
  (@return "Unit"))

(@doc work-cancel
  (@desc "Releases a retained computation before its last holder does. Its handle names no computation afterwards (a WorkReleased error); effects it already made stay.")
  (@params (
    (@param "Work handle")))
  (@return "Unit"))

(@doc work-record
  (@desc "The route a retained computation runs on, as data: (route-record (route R) (strategy G) (law L) (modes M) (observer O) (footprint F) (work W) (retained B) (owner H) (state S) (taken N) (transfers T)). The route is general for the general machine and completed for a computation evaluated whole; work counts machine transitions and retained the bytes its residual holds.")
  (@params (
    (@param "Work handle")))
  (@return "Route record"))

(@doc work-route
  (@desc "Chooses depth-first, fifo, ratio or completed for unstarted work. Suspended depth-first work can transfer its remaining search to fifo or ratio when its captured state admits independent continuations. The delivered prefix stays delivered and repeated equal answers remain separate; the remaining answer order may change. A refused route leaves the computation intact. Use collapse to retain a refusal as data in HE.")
  (@params (
    (@param "Work handle")
    (@param "Route symbol")))
  (@return "Unit, or a route refusal"))

(@doc search-policy
  (@desc "Search-policy literal constructor for explicit controlled-search calls. The current native CeTTa lane is recursive-dependent-proof, and it supports result-order control through (search-policy recursive-dependent-proof), (search-policy recursive-dependent-proof (order reverse)), (search-policy recursive-dependent-proof (order lex)), and (search-policy recursive-dependent-proof (order shortlex)). The lex mode orders results by canonical rendered-atom bytes. The shortlex mode orders results by canonical rendered-atom length first, then bytewise lexical order. ATP and solver lanes are named here for future explicit oracle work, but are not executed by the native evaluator yet.")
  (@params (
    (@param "Search lane name such as recursive-dependent-proof")))
  (@return "Opaque policy atom consumed by select, fold, fold-by-key, collect, or once"))

(@doc pragma!
  (@desc "Session-local evaluator/configuration interface. Pragma keys select optional modes or limits for the active evaluation session; they do not redefine the core language/profile semantics of spaces or queries. For example, (pragma! search-table-mode variant) enables the current variant-table memoization mode for repeated search in this session, while other backends or future language interfaces may realize the same user-visible behavior differently.")
  (@params (
    (@param "Pragma key as a Symbol")
    (@param "Requested mode, limit, or payload for that key")))
  (@return "Unit when the pragma is accepted, or the original pragma form when the active language/profile leaves that key uninterpreted"))

(@doc with-space-snapshot
  (@desc "CeTTa / HE-extended snapshot-binding interface. Binds a frozen copy of a space to the first parameter while evaluating the body, so reads see the snapshot while writes can still target the live space explicitly.")
  (@params (
    (@param "Binder or pattern that receives the snapshot space")
    (@param "Live source space to snapshot")
    (@param "Body evaluated with the snapshot binding in scope")))
  (@return "Results produced by evaluating the body against the snapshot-bound space"))

; Notes on a priority space that the documentation below leaves out.
; - A space among its atoms stands by the serial it was made with; a state,
;   a capture and a foreign value stand by their address within a run.
; - The order reads a list stored as anything but a plain expression (a list
;   value, a list pattern, cons cells with an open tail or an improper end)
;   as the list it spells, as msort does: a rest before the end, the end
;   before a further element.  A search reads atoms the same way, so every atom
;   has its place and is found by a search, however it is stored and however
;   many such atoms there are.
; - A pattern is matched by the atoms that begin with its ground front and by
;   the atoms whose first variable stands at a node of that front: as an
;   element, or as the rest of a list ending there.  Those atoms are counted
;   by node (and, for a rest, by the list it ends), and each such band is one
;   search, sought only where it holds an atom.
; - In HE a number is found by its value, not by a search of the order: a
;   pattern whose ground front holds one is read from the element before
;   it, or through the general indexes in a full space.
; - The general indexes of a full space take a list stored as cells, or any
;   value headed by an internal tag, as standing for anything at its place:
;   they never prune by its encoding, and the matcher decides.
; - For a key past the front, an index of a full space says how many atoms it
;   would hand over without reading them.  A read that may stop at its first
;   answer walks the order and counts the atoms it passes; once they reach
;   that number it takes the index's atoms standing past its place, which
;   costs at most twice the cheaper way whatever the read goes on to take.
;   A read that takes every answer pays the cheaper outright.  Reads that
;   walk for want of an index pay their atoms toward one: it is built once
;   they reach the space's atoms, so each build is paid for by its own size.
; - Equations and declarations may be held; popping or removing one
;   contracts the atoms, which costs the atoms after it.
; - Memory: the order takes 16 bytes an atom beyond the atom itself; a space
;   read while atoms are removed from it keeps 4 bytes an atom of removal
;   serials from then on.
; - PeTTa's remove-atom removes every atom its argument unifies with; HE's
;   removes one atom equal to it, or the one atom that is the same but for
;   its variables' names.  A transform's take removes the stored atoms its
;   match met.
(@doc new-space
  (@desc "Creates a fresh mutable space. The HE-compatible form is (new-space). The extended form accepts semantic kinds such as stack, queue, priority, hash, or set, and also explicit engine selectors such as native or pathmap. Stack and queue produce ordered spaces with explicit peek/pop/get/truncate behavior under their chosen discipline. A priority space holds a bag of atoms with an order of its own, the standard order of terms (variables, numbers by value, strings, symbols by their bytes, then expressions by their elements in turn, the shorter of two that begin alike first; the whole atom is the key, a list is read as the list it spells however it is stored, and variables count by where they first occur): peek and pop give the least atom, get the atom of a rank, truncate keeps the least. The order depends on the atoms held and not on how they arrived. A read of an ordered space (match, a transform's reads) answers in the kind's order: a stack newest first, a queue oldest first, a priority space least first; get-atoms lists the atoms and promises no order. Hash, set and plain spaces have no order. Adding, peeking, popping and reading by rank cost a search of the order, in either profile. A match is read from the order too. A pattern's ground front is what it holds before its first variable, read left to right at any depth; the atoms that begin with that front are found by a search, as are atoms holding a variable where the front has a term, so (job $j), ((w $a) $c) and a ground atom cost a few searches and the atoms they may match. What stands after the first variable does not narrow the search: in a strict space (k $y 7) reads the atoms that begin with k, and a pattern that a variable begins, such as ($w y), reads every atom; a first answer costs the atoms read before it. A full space also keeps general indexes and reads by one where it would hand over fewer atoms than the walk passes, a first answer costing at most twice the cheaper of the two, so there (k $y 7) and ($w y) cost about the atoms they may match. In HE a number is compared by its value and so ends the front: (job 5) is read as (job $n) is, and (5 $x) has no front; a full space reads both through its indexes. To read a strict space by a later key in less, make it full or key a second space by that key. Hash-space keeps unordered atomspace semantics but adds efficient exact-membership and nodup support for stable closed atoms. A set space holds each atom once: adding an atom it already holds, or an alpha-variant of one, changes nothing. A map space holds at most one atom for each key: the key of an expression of two elements or more is its first element, the key of any other atom the atom itself, and keys that differ only in variable names are one key. Adding an atom that holds its key already, or an alpha-variant of it, changes nothing; an atom whose key another atom holds is refused with DuplicateKey under the policy refuse, the default of (new-space map) and (new-space map refuse), and takes that atom's place under (new-space map replace). Its atoms stand in the order their keys were first added: a replacement keeps the place, a removal closes the atoms up, and a read answers in that order, oldest first. A kind may be followed by a profile (after a map's policy): strict keeps only what the kind needs and reads its atoms for a general match; full also keeps the general indexes. Stack, queue and priority are strict unless made full, the other kinds full unless made strict; both profiles answer every read with the same bag. The MORK lane is no longer constructed through generic new-space: use (mork:new-space) from lib/mork.metta when you want the explicit MORK API.")
  (@params (
    (@param "Optional selector such as stack, queue, hash, native, or pathmap in extension profiles")))
  (@return "Fresh space value"))

(@doc space-set-backend!
  (@desc "Preferred compact spelling for the low-level backend mutation interface.")
  (@params (
    (@param "Space to mutate")
    (@param "Backend symbol such as native, pathmap, or the diagnostic lane native-candidate-exact")))
  (@return "Unit on success"))

(@doc space-set-match-backend!
  (@desc "Legacy longer spelling for the low-level backend mutation interface. This remains available for compatibility, but new code should prefer space-set-backend!. The MORK lane is no longer reachable here: use lib/mork.metta for explicit MORK handles instead.")
  (@params (
    (@param "Space to mutate")
    (@param "Backend symbol such as native, pathmap, or the diagnostic lane native-candidate-exact")))
  (@return "Unit on success"))

(= (space-set-match-backend! $space $backend)
  (space-set-backend! $space $backend))

(@doc space-len
  (@desc "Returns the current number of stored items in a space. Unlike count-atoms, this is an explicit structured-space interface.")
  (@params (
    (@param "Space to inspect")))
  (@return "Current item count as a Number"))

(@doc size
  (@desc "Returns the size of a concrete expression or space. On expressions it matches size-atom; on spaces it returns the current number of stored items. This is CeTTa's clean extension spelling; size-atom remains the HE-compatible expression alias, while space-len and count-atoms remain transitional space aliases.")
  (@params (
    (@param "Expression or space to inspect")))
  (@return "Element count for expressions, or stored item count for spaces"))

(@doc space:stack:peek
  (@desc "Reads the current next element of an ordered space without mutating it. Stack-spaces peek at the top; queue-spaces peek at the front; priority spaces peek at the least atom in the standard order of terms. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Current top, front or least element"))

(@doc space:queue:peek
  (@desc "Reads the current next element of an ordered space without mutating it. Stack-spaces peek at the top; queue-spaces peek at the front; priority spaces peek at the least atom in the standard order of terms. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Current top, front or least element"))

(@doc space:priority:peek
  (@desc "Reads the current next element of an ordered space without mutating it. Stack-spaces peek at the top; queue-spaces peek at the front; priority spaces peek at the least atom in the standard order of terms. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Current top, front or least element"))

(@doc space:stack:pop
  (@desc "Removes and returns the current next element of an ordered space. Stack-spaces pop from the top; queue-spaces dequeue from the front; priority spaces remove the least atom in the standard order of terms, so popping until empty gives the atoms sorted. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Removed top, front or least element"))

(@doc space:queue:pop
  (@desc "Removes and returns the current next element of an ordered space. Stack-spaces pop from the top; queue-spaces dequeue from the front; priority spaces remove the least atom in the standard order of terms, so popping until empty gives the atoms sorted. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Removed top, front or least element"))

(@doc space:priority:pop
  (@desc "Removes and returns the current next element of an ordered space. Stack-spaces pop from the top; queue-spaces dequeue from the front; priority spaces remove the least atom in the standard order of terms, so popping until empty gives the atoms sorted. Empty ordered spaces return a kind-specific runtime error.")
  (@params (
    (@param "Target ordered space")))
  (@return "Removed top, front or least element"))

(@doc space:stack:get
  (@desc "Reads the element at a zero-based index of an ordered space. For stack and queue spaces the index is the position in their storage; for a priority space it is the rank, the number of atoms before it in the standard order of terms, so index 0 is what peek reads. Out-of-bounds indices return an IndexOutOfBounds runtime error.")
  (@params (
    (@param "Target ordered space")
    (@param "Zero-based index")))
  (@return "Stored element at that index"))

(@doc space:queue:get
  (@desc "Reads the element at a zero-based index of an ordered space. For stack and queue spaces the index is the position in their storage; for a priority space it is the rank, the number of atoms before it in the standard order of terms, so index 0 is what peek reads. Out-of-bounds indices return an IndexOutOfBounds runtime error.")
  (@params (
    (@param "Target ordered space")
    (@param "Zero-based index")))
  (@return "Stored element at that index"))

(@doc space:priority:get
  (@desc "Reads the element at a zero-based index of an ordered space. For stack and queue spaces the index is the position in their storage; for a priority space it is the rank, the number of atoms before it in the standard order of terms, so index 0 is what peek reads. Out-of-bounds indices return an IndexOutOfBounds runtime error.")
  (@params (
    (@param "Target ordered space")
    (@param "Zero-based index")))
  (@return "Stored element at that index"))

(@doc space:stack:truncate
  (@desc "Drops all ordered-space elements at indices greater than or equal to the given zero-based length, preserving the prefix [0, len). For a priority space the prefix is by rank: the len least atoms stay.")
  (@params (
    (@param "Target ordered space")
    (@param "New retained length")))
  (@return "Unit on success"))

(@doc space:queue:truncate
  (@desc "Drops all ordered-space elements at indices greater than or equal to the given zero-based length, preserving the prefix [0, len). For a priority space the prefix is by rank: the len least atoms stay.")
  (@params (
    (@param "Target ordered space")
    (@param "New retained length")))
  (@return "Unit on success"))

(@doc space:priority:truncate
  (@desc "Drops all ordered-space elements at indices greater than or equal to the given zero-based length, preserving the prefix [0, len). For a priority space the prefix is by rank: the len least atoms stay.")
  (@params (
    (@param "Target ordered space")
    (@param "New retained length")))
  (@return "Unit on success"))

(@doc space:map:shape
  (@desc "The shape a map space shares with every map of the same keys in the same order: (MapShape ID KEYS), the shape's number and its count of keys, while the space's keys are names (symbols or strings) added one after another, none removed, up to 32 of them; MapTable while it keeps a table of its own keys. A representation only: two maps that answer every match alike may differ here.")
  (@params (
    (@param "A map space")))
  (@return "(MapShape ID KEYS) or MapTable"))

(@doc step!
  (@desc "Low-level stepping interface. The one-argument form performs one step. The two-argument form performs up to the given non-negative step count. Ordinary native/pathmap spaces report NoStepSemantics. Explicit MORK workflows should use mork:step! from lib/mork.metta by default; if you enable (pragma! mork-space-sugar allow), overlapping generic space operations elaborate onto explicit MorkSpace helpers instead of introducing a separate generic MORK space kind.")
  (@params (
    (@param "Target space")
    (@param "Optional non-negative step count")))
  (@return "Number of steps actually performed"))

(@doc include
  (@desc "Loads a module into a space transactionally. The one-argument form (include spec) merges into &self. The two-argument form (include &dst spec) merges into an already-existing named space; on failure the target space is rolled back unchanged. Relative specs may resolve to .metta or .act files through the generic CeTTa loader. Raw .mm2 files stay on the explicit MORK lane for ordinary CeTTa spaces; with (pragma! mork-space-sugar allow), include on an explicit MorkSpace elaborates to the native mork:include! helper instead of lowering through generic CeTTa materialization.")
  (@params (
    (@param "Module spec or path to include, or an explicit destination space reference followed by the module spec")))
  (@return "Unit on success, or an Error value on failure"))

(@doc import!
  (@desc "Imports a module into &self or a fresh &name. In HE a MeTTa module is loaded once into its own space, with its own tokens: &self then reads the module, and the modules it imports, after its own atoms, while listing and removal through &self see only its own atoms; a fresh &name denotes the module's space. Other languages and module formats load the module into &self or the fresh space transactionally; fresh compiled .act imports may stay attached as compiled PathMap spaces instead of reparsing. Raw .mm2 files are not imported through the generic CeTTa module syntax: import! rejects .mm2 specs, while explicit MorkSpace workflows use include with sugar enabled or the direct mork:include! helper. Loader failures can report ModuleImportCycle, ModuleParseFailed, or a module-format-specific load error.")
  (@params (
    (@param "Destination space reference: &self or a fresh &name")
    (@param "Module spec or path to import")))
  (@return "Unit on success, or an Error value on failure"))

(@doc get-type
  (@desc "Returns the type notation of the input atom. CeTTa first consults visible type annotations, grounded builtin type declarations, and operator-driven function-type inference; if no type can be found, the result is %Undefined%.")
  (@params (
    (@param "Atom to inspect")))
  (@return "Type notation for the input atom, or %Undefined% when no type is known"))

(@doc get-type-space
  (@desc "Returns the type notation of the second argument relative to the specified space given as the first argument. This is the explicit-space version of get-type and lets you query a chosen module or temporary space rather than the ambient &self.")
  (@params (
    (@param "Space where type annotations and type-relevant atoms will be searched")
    (@param "Atom to inspect")))
  (@return "Type notation for the input atom in the provided space, or %Undefined% when none is known there"))

(@doc get-metatype
  (@desc "Returns the structural metatype of the input atom. Typical results are Symbol, Variable, Expression, or Grounded.")
  (@params (
    (@param "Atom to inspect")))
  (@return "Metatype of the input atom"))

(@doc MathDomainError
  (@desc "Structured runtime error constructor for invalid real-domain math calls. The first argument is the 1-based argument index, and the second is a symbolic domain constraint tag.")
  (@params (
    (@param "1-based argument index that violated the domain")
    (@param "Symbolic domain constraint tag, such as NonNegativeReal or PositiveRealNotOne")))
  (@return "ErrorType payload describing the violated real-domain contract"))

(@doc ModuleImportCycle
  (@desc "Structured runtime error constructor for cyclic module imports.")
  (@params (
    (@param "Resolved module path, shown relative to the active script or project root when possible")))
  (@return "ErrorType payload describing the detected import cycle"))

(@doc ModuleParseFailed
  (@desc "Structured runtime error constructor for malformed module files that fail CeTTa's file parser checks.")
  (@params (
    (@param "Resolved module path, shown relative to the active script or project root when possible")))
  (@return "ErrorType payload describing the module parse failure"))

(@doc sqrt-math
  (@desc "Square root over the reals. Negative input returns (MathDomainError 1 NonNegativeReal) instead of a silent NaN.")
  (@params (
    (@param "Input real number")))
  (@return "Square root as a Number when the input is within the real domain"))

(@doc log-math
  (@desc "Logarithm over the reals. The base must be positive and not equal to 1, and the input must be positive; otherwise CeTTa returns a MathDomainError.")
  (@params (
    (@param "Logarithm base")
    (@param "Input value")))
  (@return "Logarithm result as a Number when both arguments are in the real domain"))

(@doc asin-math
  (@desc "Inverse sine over the reals. Inputs outside [-1, 1] return (MathDomainError 1 ClosedUnitInterval).")
  (@params (
    (@param "Input real number in the closed unit interval")))
  (@return "Inverse sine as a Number when the input is within the real domain"))

(@doc acos-math
  (@desc "Inverse cosine over the reals. Inputs outside [-1, 1] return (MathDomainError 1 ClosedUnitInterval).")
  (@params (
    (@param "Input real number in the closed unit interval")))
  (@return "Inverse cosine as a Number when the input is within the real domain"))

(@doc pow-math
  (@desc "Exponentiation over the reals. Negative bases require integral exponents, and zero cannot be raised to a negative power; invalid combinations return MathDomainError.")
  (@params (
    (@param "Base")
    (@param "Exponent")))
  (@return "Exponentiation result as a Number when the arguments are within the real domain"))

; ── Equations ─────────────────────────────────────────────────────────

; if: canonical stdlib definition. Lazy branch handling now comes from the
; evaluator following the function type `(-> Bool Atom Atom $t)` plus the
; ordinary equation dispatcher, so these equations are both introspectable
; and executable.
(= (if True $then $else) $then)
(= (if False $then $else) $else)
(= (if True $then) $then)
(= (if False $then) (empty))

; `noeval` preserves syntax through ordinary function application, and
; `atom-subst` uses it to substitute into templates without reducing the
; replacement atom first.
(= (noeval $x) $x)
(= (atom-subst $atom $var $templ)
  (function
    (chain (eval (noeval $atom)) $var
      (return $templ))))

; Public fold wrapper: CeTTa keeps the HE interface by calling the compatibility
; alias `_minimal-foldl-atom`, while `foldl-atom-in-space` remains the clearer
; explicit-space extension name over the same grounded engine.
(= (foldl-atom $list $init $a $b $op)
  (function
    (chain (context-space) $space
      (eval (_minimal-foldl-atom $list $init $a $b $op $space)))))

; quote itself is evaluator-backed so it preserves syntax without evaluating
; its body. Once that syntax is preserved, unquote can stay as an ordinary
; stdlib equation.
(= (unquote (quote $atom)) $atom)

(= (if-decons-expr $atom $head $tail $then $else)
  (function
    (eval
      (if-equal $atom ()
        (return $else)
        (chain (decons-atom $atom) $list
          (unify $list ($head $tail)
            (return $then)
            (return $else)))))))

(= (if-error $atom $then $else)
  (function
    (chain (eval (get-metatype $atom)) $meta
      (eval
        (if-equal $meta Expression
          (eval
            (if-equal $atom ()
              (return $else)
              (chain (decons-atom $atom) $list
                (unify $list ($head $tail)
                  (eval (if-equal $head Error (return $then) (return $else)))
                  (return $else)))))
          (return $else))))))

(= (return-on-error $atom $then)
  (function
    (eval
      (if-equal $atom Empty
        (return (return Empty))
        (eval
          (if-error $atom
            (return (return $atom))
            (return $then)))))))

(= (switch-internal $atom (($pattern $template) $tail))
  (function
    (unify $atom $pattern
      (return $template)
      (chain (eval (switch-minimal $atom $tail)) $ret
        (return $ret)))))

(= (is-function $type)
  (let $mtype (get-metatype $type)
    (unify $mtype Expression
      (let $size (size-atom $type)
        (unify $size 0
          False
          (let ($h $t) (decons-atom $type)
            (unify $h -> True False))))
      False)))

(= (match-types $type1 $type2 $then $else)
  (function
    (eval
      (if-equal $type1 %Undefined%
        (return $then)
        (eval
          (if-equal $type2 %Undefined%
            (return $then)
            (eval
              (if-equal $type1 Atom
                (return $then)
                (eval
                  (if-equal $type2 Atom
                    (return $then)
                    (unify $type1 $type2
                      (return $then)
                      (return $else))))))))))))

(= (first-from-pair $pair)
  (function
    (unify $pair ($first $second)
      (return $first)
      (return (Error (first-from-pair $pair) "incorrect pair format")))))

(= (match-type-or $folded $next $type)
  (function
    (chain (eval (match-types $next $type True False)) $matched
      (chain (eval (or $folded $matched)) $or
        (return $or)))))

; Small public stdlib wrappers that HE exposes over existing tuple/nondeterministic
; primitives. These are lightweight compatibility interfaces rather than new engines.
; Prime intercepts the nullary (empty) form as computation zero before this
; HE-compatible sentinel equation is considered.
(= (empty) Empty)

(= (unique $arg)
  (let $c (reify $arg)
    (let $u (unique-atom $c)
      (superpose $u))))

(= (union $arg1 $arg2)
  (let $c1 (reify $arg1)
    (let $c2 (reify $arg2)
      (let $u (union-atom $c1 $c2)
        (superpose $u)))))

(= (intersection $arg1 $arg2)
  (let $c1 (reify $arg1)
    (let $c2 (reify $arg2)
      (let $u (intersection-atom $c1 $c2)
        (superpose $u)))))

(= (subtraction $arg1 $arg2)
  (let $c1 (reify $arg1)
    (let $c2 (reify $arg2)
      (let $u (subtraction-atom $c1 $c2)
        (superpose $u)))))

(= (assertAlphaEqual $actual $expected)
  (assertAlphaEqualToResult $actual (reify $expected)))

(= (assertAlphaEqualMsg $actual $expected $msg)
  (assertAlphaEqualToResultMsg $actual (reify $expected) $msg))

(= (type-cast $atom $type $space)
  (function
    (chain (eval (get-metatype $atom)) $meta
      (eval
        (if-equal $type $meta
          (return $atom)
          (chain (eval (collapse-bind (eval (get-type $atom $space)))) $collapsed
            (chain (eval (map-atom $collapsed $pair (eval (first-from-pair $pair)))) $actual-types
              (chain (eval (foldl-atom $actual-types False $a $b (eval (match-type-or $a $b $type)))) $is-some-comp
                (eval
                  (if $is-some-comp
                    (return $atom)
                    (return (Error $atom BadType))))))))))))

(= (add-reducts $space $tuple)
  (foldl-atom $tuple () $a $b (add-atom $space $b)))

(= (add-atoms $space $tuple)
  (foldl-atom $tuple () $a $b (add-atom $space $b)))

(= (for-each-in-atom $expr $func)
  (if (noreduce-eq $expr ())
    ()
    (let $head (car-atom $expr)
      (let $tail (cdr-atom $expr)
        (let $_ ($func $head)
          (for-each-in-atom $tail $func))))))

(= (noreduce-eq $a $b)
  (== (quote $a) (quote $b)))

(= (module-space-no-deps $space)
  $space)

(= (get-doc $atom)
  (case (__cetta_builtin-available $atom)
      ((False Empty)
       (True
         (case (context-space)
           (($space
              (case (eval (get-doc $space $atom))
                ((Empty Empty)
                 ($doc $doc))))))))))

(= (get-doc $space $atom)
  (if (__cetta_builtin-available $atom)
    (let $meta-type (get-metatype $atom)
      (case $meta-type (
        (Expression (get-doc-atom $space $atom))
        ($_ (get-doc-single-atom $space $atom)) )))
    Empty))

(= (get-doc-single-atom $space $atom)
  (let $type (get-type-space $space $atom)
    (if (is-function $type)
      (get-doc-function $space $atom $type)
      (get-doc-atom $space $atom))))

(= (undefined-doc-function-type $params)
  (if (== () $params)
    (%Undefined%)
    (let $params-tail (cdr-atom $params)
      (let $tail (undefined-doc-function-type $params-tail)
        (cons-atom %Undefined% $tail)))))

(= (get-doc-params $params $ret $types)
  (let $head-type (car-atom $types)
    (let $tail-types (cdr-atom $types)
      (if (== () $params)
        (let (@return $ret-desc) $ret
          (() (@return (@type $head-type) (@desc $ret-desc))))
        (let (@param $param-desc) (car-atom $params)
          (let $tail-params (cdr-atom $params)
            (let ($params' $result-ret) (get-doc-params $tail-params $ret $tail-types)
              (let $result-params (cons-atom (@param (@type $head-type) (@desc $param-desc)) $params')
                ($result-params $result-ret)))))))))

(= (get-doc-function $space $name $type)
  (let $docs
    (reify
      (match $space (@doc $name $desc (@params $params) $ret)
        (let $type' (if (== $type %Undefined%) (undefined-doc-function-type $params) (cdr-atom $type))
          (let ($params' $ret') (get-doc-params $params $ret $type')
            (@doc-formal (@item $name) (@kind function) (@type $type) $desc (@params $params') $ret')))))
    (if (== $docs ())
      Empty
      (car-atom $docs))))

(= (get-doc-atom $space $atom)
  (let $type (get-type-space $space $atom)
    (let $docs
      (reify
        (match $space (@doc $atom $desc)
          (@doc-formal (@item $atom) (@kind atom) (@type $type) $desc)))
      (if (== $docs ())
        (let $fallback (get-doc-function $space $atom %Undefined%)
          (if (== $fallback Empty) Empty $fallback))
        (car-atom $docs)))))

; format-args reads its argument tuple as written in HE, while Prime evaluates
; it.  The doc printers render each atom to text first, so both print the
; same line.
(= (help! $atom)
  (case (get-doc $atom) (
    ((@doc-formal (@item $item) (@kind function) (@type $type) (@desc $descr)
                  (@params $params)
                  (@return (@type $ret-type) (@desc $ret-desc)))
      (let* (($i (repr $item)) ($t (repr $type)))
        (let () (println! (format-args "Function {}: {} {}" ($i $t $descr)))
          (let () (println! (format-args "Parameters:" ()))
            (let () (for-each-in-atom $params help-param!)
              (let $r (repr $ret-type)
                (let () (println! (format-args "Return: (type {}) {}" ($r $ret-desc)))
                  ())))))))
    ((@doc-formal (@item $item) (@kind function) (@type $type) (@desc $descr))
      (let* (($i (repr $item)) ($t (repr $type)))
        (let () (println! (format-args "Function {}: {} {}" ($i $t $descr)))
          ())))
    ((@doc-formal (@item $item) (@kind atom) (@type $type) (@desc $descr))
      (let* (($i (repr $item)) ($t (repr $type)))
        (let () (println! (format-args "Atom {}: {} {}" ($i $t $descr)))
          ())))
    (Empty (let $a (repr $atom)
      (println! (format-args "No documentation found for {}" ($a)))))
    ($other (Error $other "Cannot match @doc-formal structure")) )))

(= (help!)
  (function
    (chain (context-space) $space
      (chain (eval (help-space! $space)) $done
        (return $done)))))

(= (help-space! $space)
  (let $_
    (reify
      (match $space (@doc $name (@desc $desc) $params $ret)
        (let $n (repr $name)
          (let () (println! (format-args "{}\n\t{}" ($n $desc)))
            (empty)))))
    (let $_
      (reify
        (match $space (@doc $name (@desc $desc))
          (let $n (repr $name)
            (let () (println! (format-args "{}\n\t{}" ($n $desc)))
              (empty)))))
      ())))

(= (help-param! $param)
  (let (@param (@type $type) (@desc $desc)) $param
    (let $t (repr $type) (println! (format-args "  {} {}" ($t $desc))))))

; Higher-order list combinators from HE stdlib. These depend on `sealed` so
; recursive calls do not accidentally capture the user variable.  A sequence
; of any kind is read through its elements: the empty one ends the recursion
; and is itself the empty result, so a list filters or maps to a list.
(= (filter-atom $list $var $filter)
  (function
    (chain (eval (size-atom $list)) $size
      (eval
        (if-equal $size 0
          (return $list)
          (chain (decons-atom $list) $ht
            (unify ($head $tail) $ht
              (chain (eval (sealed ($var) $filter)) $sealedfilter
                (chain (eval (filter-atom $tail $var $sealedfilter)) $tail-filtered
                  (chain (eval (atom-subst $head $var $sealedfilter)) $filter-expr
                    (chain $filter-expr $is-filtered
                      (eval (if $is-filtered
                        (chain (cons-atom $head $tail-filtered) $res (return $res))
                        (return $tail-filtered)))))))
              (empty))))))))

(= (filter-atom $list $filter)
  (function
    (chain (context-space) $space
      (chain
        (eval (filter-atom $list $__filter_atom_item
          (metta ($filter $__filter_atom_item) %Undefined% $space)))
        $result
        (return $result)))))

(= (map-atom $list $var $map)
  (function
    (eval (_minimal-map-atom $list $var $map))))

; The evaluator may discharge the whole map through its generated pure
; machine.  When admission declines, this equation remains the authoritative
; relational definition, including failure, nondeterminism, and multiplicity.
(= (_minimal-map-atom $list $var $map)
  (chain (eval (size-atom $list)) $size
    (eval
      (if-equal $size 0
        (return $list)
        (chain (decons-atom $list) $ht
          (unify ($head $tail) $ht
            (chain (eval (sealed ($var) $map)) $sealedmap
              (chain (eval (map-atom $tail $var $sealedmap)) $tail-mapped
                (chain (eval (atom-subst $head $var $sealedmap)) $map-expr
                  (chain $map-expr $head-mapped
                    (chain (cons-atom $head-mapped $tail-mapped) $res
                      (return $res))))))
            (empty)))))))


(@doc work-count
  (@desc "Consumes remaining answer occurrences until completion or the work budget, returning (counted N state law). N counts only occurrences consumed by this call. A paused call keeps the remaining computation. Qualified factor counts publish atomically after validating their read; mutation during a paused count reports failure. A count preserves duplicate answers and executes effects as normal evaluation does.")
  (@params ((@param "Work handle")))
  (@return "(counted N state law)"))

(@doc work-exists
  (@desc "Observes whether retained work has a next answer, keeping that actual answer for its next take or count. Returns (exists True state), (exists False complete), or (exists unknown state) when suspended or failed. Repeated observations do not repeat the witness's effects. A later take delivers the saved witness before continuing the producer.")
  (@params ((@param "Work handle")))
  (@return "(exists decision state)"))
