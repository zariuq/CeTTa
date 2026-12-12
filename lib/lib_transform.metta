; CeTTa's HE transform operation.  The full authored HE implementation is kept
; as a test-only reference; this module exposes the native operation while
; leaving its public equations editable.
;
; (transform SPACE SOURCES TEMPLATE) returns the instances of each firing.
; (transform SPACE SOURCES TEMPLATE DESTINATION) routes them at the commit.
; A space receives them and the answer is their count; a function is applied
; to each; tf:caller evaluates each instance as match evaluates its template.
;
; Sources are one conjunct, a conjunction (, c1 ... cn), or () for one empty
; match.  p reads, (take [S] p) consumes, (absent [S] p) requires no match,
; (unique c) requires one, (collect c C) collects every match, (let P E)
; evaluates before the commit, (all c) fires every extension, and (once c)
; commits the first extension that holds.  A template (, t1 ... tn) gives n
; instances per firing by its own syntax.
;
; Proposals are made once against the store at entry.  Each becomes one
; branch; a branch fires only when continued, against the store then current.
; Reads alone answer as match.  Takes validate occurrence multiplicity before
; the commit, and nothing runs between validation and the commit.  Proposals,
; firings and collect keep occurrence order; collected reads-only answers are
; a bag where the consumer takes every answer.  HE's remove-atom removes one
; copy, so a firing removes exactly the copies it takes.
;
; A firing's takes and makes commit together.  A take remove-atom would
; refuse, or a make add-atom would refuse (a sealed head, a name the space
; may not spell), is refused before the firing takes anything: the firing
; answers the refusal and the store is unchanged, every occurrence in its
; position, so a later `once` chooses as it would have.  A failure no check
; can foresee (an allocation as an atom is removed or added) puts back the
; atoms the firing took, after the atoms that stayed.  An atom the space
; does not take back, or a made atom the destination does not give up, is
; never dropped silently: the firing then answers (Error TEMPLATE
; (TransformUndoIncomplete CAUSE (lost (SPACE ATOM COPIES) ...) (left (SPACE
; ATOM COPIES) ...))), CAUSE the error it met.

(: transform (-> Atom Atom Atom %Undefined%))
; Rules are held data. Fuel counts complete rounds, including the last
; no-change round that establishes completion.
(: saturate (-> %Undefined% Atom Number %Undefined%))
(: tf:saturate (-> %Undefined% Atom Number %Undefined%))
(= (saturate $space $rules $fuel) (tf:saturate $space $rules $fuel))
(: transform (-> Atom Atom Atom Atom %Undefined%))
(= (transform $space $sources $template) (tf:run $space $sources $template tf:caller))
(= (transform $space $sources $template $destination)
   (tf:run $space $sources $template $destination))

; Internal carriers hold syntax. In particular an empty guide is data,
; and a source-level let must not run while its carrier is being inspected.
(: tf:cand (-> Atom TfData))
(: tf:cs (-> Atom TfData))
(: tf:fired (-> Atom TfData))
(: tf:run (-> Atom Atom Atom Atom %Undefined%))
(: tf:split (-> Atom Atom %Undefined%))
(: tf:propose (-> Atom Atom Atom %Undefined%))
(: tf:fire (-> Atom Atom Atom %Undefined%))
(: tf:fire-into (-> Atom Atom Atom Atom %Undefined%))

; Native relation availability, not authored implementations.  The host
; handles each head before relation search; an unhandled call has no fallback.
(= (tf:run $a $b $c $d) (empty))
(= (tf:split $a $b) (empty))
(= (tf:propose $a $b $c) (empty))
(= (tf:fire $a $b $c) (empty))
(= (tf:fire-into $a $b $c $d) (empty))
