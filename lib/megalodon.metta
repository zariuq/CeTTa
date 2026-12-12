; Native Megalodon (Mathdata) proofs.  Import with (import! &self megalodon).
;
; Theories, authority, theorems and sessions are opaque values: they print
; as (Sealed megalodon-theory), (Sealed megalodon-authority), (Sealed
; megalodon-theorem) and (Sealed megalodon-session), and no printed text,
; number or data rebuilds one.  Every other value is ordinary data in the
; wire syntax of the Lean contract (NativeSyntaxWire, NativeCursorWire):
;   types       (Tp.var I) (Tp.prop) (Tp.base I) (Tp.arr A B) (Tp.all A)
;   terms       (Tm.db I) (Tm.named "N") (Tm.prim I) (Tm.app F X)
;               (Tm.lam A B) (Tm.imp P Q) (Tm.all A B) (Tm.typeApp M A)
;               (Tm.typeLam M) (Tm.typeAll M)
;   proofs      (Pf.hyp I) (Pf.known "N") (Pf.termApp D M) (Pf.proofApp D E)
;               (Pf.proofLam P D) (Pf.termLam A D) (Pf.typeApp D A)
;               (Pf.typeLam D)
;   contexts    (Megalodon.context DEPTH (types A0 ..) (hypotheses H0 ..)),
;               innermost first
;   atoms        (Megalodon.atom (Megalodon.judgment CONTEXT P) WITNESS
;                              (parents ADDRESS ..) ORIGIN),
;               stored in a space as (Megalodon.node ADDRESS ATOM)
; Judgments: under lazy conversion (the default; see mg:set-conversion) a
; theorem states its judgment in source form, convertible to the reference
; rule's normal-form judgment, which is never built; every rule decides up
; to conversion with the reference verdict.  Its portable evidence ends in
; (conversion lazy) and is rechecked by a lazy session.
; Only the native kernel creates theorems: the functions below are callers
; of checked operations, and a refused rule is an error
; (Error CALL (MegalodonRefused "reason")).  Exhausted budgets, resource
; stops, denied or conflicting publication and unfinished sessions have
; their own error heads; none of them is a refusal.  docs/megalodon.txt
; describes the document checker built on these operations.

; A Megalodon file read by the syntax presentations of langdef/megalodon/,
; compiled to C when CeTTa is built: its tokens, (Megalodon.tokens T ...),
; as the presentations build them (MgTk... terms); or its document items,
; (Megalodon.items I ...), after the signature files SIGNATURES, an
; expression of paths read in order.  A file the presentations have no
; reading of is an error (MegalodonSyntax ...).
(: mg:gslt-tokens (-> %Undefined% Atom))
(: __cetta_lib_megalodon_gslt-tokens (-> Atom Atom))
(= (mg:gslt-tokens $path)
   (function (chain (eval (__cetta_lib_megalodon_gslt-tokens $path)) $result (return $result))))
(: mg:gslt-items (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_gslt-items (-> Atom Atom Atom))
(= (mg:gslt-items $signatures $path)
   (function (chain (eval (__cetta_lib_megalodon_gslt-items $signatures $path)) $result (return $result))))
(: mg:try-gslt-tokens (-> %Undefined% Atom))
(: __cetta_lib_megalodon_try-gslt-tokens (-> Atom Atom))
(= (mg:try-gslt-tokens $path)
   (function (chain (eval (__cetta_lib_megalodon_try-gslt-tokens $path)) $result (return $result))))
(: mg:try-gslt-items (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-gslt-items (-> Atom Atom Atom))
(= (mg:try-gslt-items $signatures $path)
   (function (chain (eval (__cetta_lib_megalodon_try-gslt-items $signatures $path)) $result (return $result))))

; A Megalodon document checked by the elaborator with the kernel, after its
; signatures: (Megalodon.document THEORY AUTHORITY VERDICT SUMMARY ENTRIES),
; the theory it built, verified, not-verified or (failed MESSAGE), the
; counts, and each axiom and theorem with its verdict.  OPTIONS: (theory
; egal|hf|mizar|hoas|setmm), prove-aby (aby steps proved by search),
; (theorem-work N) (each theorem's budget; 0: none), (aby-steps N),
; allow-document-axioms.
(: mg:check-document (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_check-document (-> Atom Atom Atom Atom))
(= (mg:check-document $signatures $path $options)
   (function (chain (eval (__cetta_lib_megalodon_check-document $signatures $path $options)) $result (return $result))))
(: mg:try-check-document (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-check-document (-> Atom Atom Atom Atom))
(= (mg:try-check-document $signatures $path $options)
   (function (chain (eval (__cetta_lib_megalodon_try-check-document $signatures $path $options)) $result (return $result))))

; A fresh theory of PROFILE (hf egal mizar hoas setmm custom): (Megalodon.theory THEORY AUTHORITY).
(: mg:new-theory (-> %Undefined% Atom))
(: __cetta_lib_megalodon_new-theory (-> Atom Atom))
(= (mg:new-theory $profile)
   (function (chain (eval (__cetta_lib_megalodon_new-theory $profile)) $result (return $result))))

; The same, recording a theory revision LABEL.
(: mg:new-labeled-theory (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_new-labeled-theory (-> Atom Atom Atom))
(= (mg:new-labeled-theory $profile $label)
   (function (chain (eval (__cetta_lib_megalodon_new-labeled-theory $profile $label)) $result (return $result))))

; The selected profile: primitives, reserved names, Proofgold theory identity.
(: mg:profile (-> %Undefined% Atom))
(: __cetta_lib_megalodon_profile (-> Atom Atom))
(= (mg:profile $theory)
   (function (chain (eval (__cetta_lib_megalodon_profile $theory)) $result (return $result))))

; Every live declaration, in admission order.
(: mg:inventory (-> %Undefined% Atom))
(: __cetta_lib_megalodon_inventory (-> Atom Atom))
(= (mg:inventory $theory)
   (function (chain (eval (__cetta_lib_megalodon_inventory $theory)) $result (return $result))))

; The live revision.
(: mg:revision (-> %Undefined% Atom))
(: __cetta_lib_megalodon_revision (-> Atom Atom))
(= (mg:revision $theory)
   (function (chain (eval (__cetta_lib_megalodon_revision $theory)) $result (return $result))))

; The live declaration(s) named NAME; no answer if none.
(: mg:declaration (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_declaration (-> Atom Atom Atom))
(= (mg:declaration $theory $name)
   (function (chain (eval (__cetta_lib_megalodon_declaration $theory $name)) $result (return $result))))

; Declarations whose source name is SOURCE (imports name objects by content
; hash).  A declaration made again under another name is one object with both
; names: the first is its (source "N"), the later ones its (also "N" ..), and
; either finds it.
(: mg:lookup (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_lookup (-> Atom Atom Atom))
(= (mg:lookup $theory $source)
   (function (chain (eval (__cetta_lib_megalodon_lookup $theory $source)) $result (return $result))))

; The names a declaration's admission consulted.
(: mg:dependencies (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_dependencies (-> Atom Atom Atom))
(= (mg:dependencies $theory $name)
   (function (chain (eval (__cetta_lib_megalodon_dependencies $theory $name)) $result (return $result))))

; Select and admit a parameter (authority only).
(: mg:parameter (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_parameter (-> Atom Atom Atom Atom))
(= (mg:parameter $authority $name $type)
   (function (chain (eval (__cetta_lib_megalodon_parameter $authority $name $type)) $result (return $result))))

; Select and admit an axiom (authority only).
(: mg:axiom (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_axiom (-> Atom Atom Atom Atom))
(= (mg:axiom $authority $name $prop)
   (function (chain (eval (__cetta_lib_megalodon_axiom $authority $name $prop)) $result (return $result))))

; A checked definition.
(: mg:define (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_define (-> Atom Atom Atom Atom Atom))
(= (mg:define $theory $name $type $body)
   (function (chain (eval (__cetta_lib_megalodon_define $theory $name $type $body)) $result (return $result))))

; Withdraw a declaration and everything that consulted it.
(: mg:withdraw (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_withdraw (-> Atom Atom Atom))
(= (mg:withdraw $authority $name)
   (function (chain (eval (__cetta_lib_megalodon_withdraw $authority $name)) $result (return $result))))

; Allow or forbid publication from now on.
(: mg:permit-publication (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_permit-publication (-> Atom Atom Atom))
(= (mg:permit-publication $authority $permitted)
   (function (chain (eval (__cetta_lib_megalodon_permit-publication $authority $permitted)) $result (return $result))))

; Decide theorem items by reference normal forms or lazily (same verdicts).
(: mg:set-conversion (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_set-conversion (-> Atom Atom Atom))
(= (mg:set-conversion $authority $mode)
   (function (chain (eval (__cetta_lib_megalodon_set-conversion $authority $mode)) $result (return $result))))

; A proof tree checked in an explicit context: a theorem.
(: mg:check (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_check (-> Atom Atom Atom Atom))
(= (mg:check $theory $context $proof)
   (function (chain (eval (__cetta_lib_megalodon_check $theory $context $proof)) $result (return $result))))

; The same under a work LIMIT (exhaustion is not refusal).
(: mg:check-bounded (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_check-bounded (-> Atom Atom Atom Atom Atom))
(= (mg:check-bounded $theory $context $proof $limit)
   (function (chain (eval (__cetta_lib_megalodon_check-bounded $theory $context $proof $limit)) $result (return $result))))

; Check, admit and publish a closed theorem in one transaction.
(: mg:prove (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_prove (-> Atom Atom Atom Atom Atom))
(= (mg:prove $theory $name $claim $proof)
   (function (chain (eval (__cetta_lib_megalodon_prove $theory $name $claim $proof)) $result (return $result))))

; Publish a closed theorem as the known NAME.
(: mg:publish (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_publish (-> Atom Atom Atom Atom))
(= (mg:publish $theory $theorem $name)
   (function (chain (eval (__cetta_lib_megalodon_publish $theory $theorem $name)) $result (return $result))))

; Publish under a stated CLAIM that normalizes to the theorem.
(: mg:publish-claim (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_publish-claim (-> Atom Atom Atom Atom Atom))
(= (mg:publish-claim $theory $theorem $name $claim)
   (function (chain (eval (__cetta_lib_megalodon_publish-claim $theory $theorem $name $claim)) $result (return $result))))

; A published known (axiom or theorem) as a theorem value.
(: mg:known (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_known (-> Atom Atom Atom))
(= (mg:known $theory $name)
   (function (chain (eval (__cetta_lib_megalodon_known $theory $name)) $result (return $result))))

; LCF hyp: the INDEX-th hypothesis of CONTEXT.
(: mg:hyp (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_hyp (-> Atom Atom Atom Atom))
(= (mg:hyp $theory $context $index)
   (function (chain (eval (__cetta_lib_megalodon_hyp $theory $context $index)) $result (return $result))))

; LCF known: a known proposition in CONTEXT.
(: mg:known-in (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_known-in (-> Atom Atom Atom Atom))
(= (mg:known-in $theory $context $name)
   (function (chain (eval (__cetta_lib_megalodon_known-in $theory $context $name)) $result (return $result))))

; LCF termApp: instantiate a term quantifier.
(: mg:term-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_term-app (-> Atom Atom Atom))
(= (mg:term-app $theorem $term)
   (function (chain (eval (__cetta_lib_megalodon_term-app $theorem $term)) $result (return $result))))

; LCF proofApp: modus ponens, in this order.
(: mg:proof-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_proof-app (-> Atom Atom Atom))
(= (mg:proof-app $implication $antecedent)
   (function (chain (eval (__cetta_lib_megalodon_proof-app $implication $antecedent)) $result (return $result))))

; LCF termLam: generalize the innermost term variable.
(: mg:term-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_term-lam (-> Atom Atom))
(= (mg:term-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_term-lam $theorem)) $result (return $result))))

; The same, stating the binder TYPE.
(: mg:term-lam-at (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_term-lam-at (-> Atom Atom Atom))
(= (mg:term-lam-at $theorem $type)
   (function (chain (eval (__cetta_lib_megalodon_term-lam-at $theorem $type)) $result (return $result))))

; LCF proofLam: discharge the innermost hypothesis.
(: mg:proof-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_proof-lam (-> Atom Atom))
(= (mg:proof-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_proof-lam $theorem)) $result (return $result))))

; The same, stating the discharged SOURCE proposition.
(: mg:proof-lam-of (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_proof-lam-of (-> Atom Atom Atom))
(= (mg:proof-lam-of $theorem $source)
   (function (chain (eval (__cetta_lib_megalodon_proof-lam-of $theorem $source)) $result (return $result))))

; LCF typeApp: instantiate a type quantifier.
(: mg:type-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_type-app (-> Atom Atom Atom))
(= (mg:type-app $theorem $type)
   (function (chain (eval (__cetta_lib_megalodon_type-app $theorem $type)) $result (return $result))))

; LCF typeLam: generalize the innermost type variable.
(: mg:type-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_type-lam (-> Atom Atom))
(= (mg:type-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_type-lam $theorem)) $result (return $result))))

; The judgment (Megalodon.judgment CONTEXT PROPOSITION): read-only data.
(: mg:statement (-> %Undefined% Atom))
(: __cetta_lib_megalodon_statement (-> Atom Atom))
(= (mg:statement $theorem)
   (function (chain (eval (__cetta_lib_megalodon_statement $theorem)) $result (return $result))))

; The proved proposition.
(: mg:proposition (-> %Undefined% Atom))
(: __cetta_lib_megalodon_proposition (-> Atom Atom))
(= (mg:proposition $theorem)
   (function (chain (eval (__cetta_lib_megalodon_proposition $theorem)) $result (return $result))))

; The judgment's context.
(: mg:context (-> %Undefined% Atom))
(: __cetta_lib_megalodon_context (-> Atom Atom))
(= (mg:context $theorem)
   (function (chain (eval (__cetta_lib_megalodon_context $theorem)) $result (return $result))))

; Profile, revision, origin and validity of a theorem.
(: mg:theorem-info (-> %Undefined% Atom))
(: __cetta_lib_megalodon_theorem-info (-> Atom Atom))
(= (mg:theorem-info $theorem)
   (function (chain (eval (__cetta_lib_megalodon_theorem-info $theorem)) $result (return $result))))

; True exactly for theorem values.
(: mg:is-theorem (-> %Undefined% Atom))
(: __cetta_lib_megalodon_is-theorem (-> Atom Atom))
(= (mg:is-theorem $value)
   (function (chain (eval (__cetta_lib_megalodon_is-theorem $value)) $result (return $result))))

; Whether a theorem is valid in its theory's live snapshot.
(: mg:is-valid (-> %Undefined% Atom))
(: __cetta_lib_megalodon_is-valid (-> Atom Atom))
(= (mg:is-valid $theorem)
   (function (chain (eval (__cetta_lib_megalodon_is-valid $theorem)) $result (return $result))))

; Portable evidence: the derivation as ordinary atoms.
(: mg:evidence (-> %Undefined% Atom))
(: __cetta_lib_megalodon_evidence (-> Atom Atom))
(= (mg:evidence $theorem)
   (function (chain (eval (__cetta_lib_megalodon_evidence $theorem)) $result (return $result))))

; Recheck portable evidence: a theorem.
(: mg:check-evidence (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_check-evidence (-> Atom Atom Atom))
(= (mg:check-evidence $theory $evidence)
   (function (chain (eval (__cetta_lib_megalodon_check-evidence $theory $evidence)) $result (return $result))))

; The beta-eta-delta normal form.
(: mg:normalize (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_normalize (-> Atom Atom Atom))
(= (mg:normalize $theory $term)
   (function (chain (eval (__cetta_lib_megalodon_normalize $theory $term)) $result (return $result))))

; The same under a work LIMIT.
(: mg:normalize-bounded (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_normalize-bounded (-> Atom Atom Atom Atom))
(= (mg:normalize-bounded $theory $term $limit)
   (function (chain (eval (__cetta_lib_megalodon_normalize-bounded $theory $term $limit)) $result (return $result))))

; The type of a term in a context.
(: mg:infer (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_infer (-> Atom Atom Atom Atom))
(= (mg:infer $theory $context $term)
   (function (chain (eval (__cetta_lib_megalodon_infer $theory $context $term)) $result (return $result))))

; Whether two well-typed terms of CONTEXT are beta-eta-delta convertible.
(: mg:convertible (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_convertible (-> Atom Atom Atom Atom Atom))
(= (mg:convertible $theory $context $left $right)
   (function (chain (eval (__cetta_lib_megalodon_convertible $theory $context $left $right)) $result (return $result))))

; The same under a work LIMIT.
(: mg:convertible-bounded (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_convertible-bounded (-> Atom Atom Atom Atom Atom Atom))
(= (mg:convertible-bounded $theory $context $left $right $limit)
   (function (chain (eval (__cetta_lib_megalodon_convertible-bounded $theory $context $left $right $limit)) $result (return $result))))

; Observe conversion from a checked closed theorem to a formed claim.
(: mg:conversion-trace (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_conversion-trace (-> Atom Atom Atom Atom Atom Atom))
(= (mg:conversion-trace $theory $compiler $theorem $claim $limit)
   (function (chain (eval (__cetta_lib_megalodon_conversion-trace $theory $compiler $theorem $claim $limit))
                    $result (return $result))))

; The context under a term binder (hypotheses shifted).
(: mg:term-binder (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_term-binder (-> Atom Atom Atom Atom))
(= (mg:term-binder $theory $context $type)
   (function (chain (eval (__cetta_lib_megalodon_term-binder $theory $context $type)) $result (return $result))))

; The context with a hypothesis added (in the theory's judgment form: as stated under lazy conversion, normalized under reference conversion).
(: mg:proof-binder (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_proof-binder (-> Atom Atom Atom Atom))
(= (mg:proof-binder $theory $context $prop)
   (function (chain (eval (__cetta_lib_megalodon_proof-binder $theory $context $prop)) $result (return $result))))

; The fresh context under a type binder.
(: mg:type-binder (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_type-binder (-> Atom Atom Atom))
(= (mg:type-binder $theory $context)
   (function (chain (eval (__cetta_lib_megalodon_type-binder $theory $context)) $result (return $result))))

; A retained checking session over the atoms of SPACE (exact atoms: each states its rule's reference judgment).
(: mg:session-begin (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-begin (-> Atom Atom Atom))
(= (mg:session-begin $theory $space)
   (function (chain (eval (__cetta_lib_megalodon_session-begin $theory $space)) $result (return $result))))

; The same with MODE exact or lazy (lazy atoms state a formed judgment convertible to the rule's, as lazy evidence does).
(: mg:session-begin-mode (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-begin-mode (-> Atom Atom Atom Atom))
(= (mg:session-begin-mode $theory $space $mode)
   (function (chain (eval (__cetta_lib_megalodon_session-begin-mode $theory $space $mode)) $result (return $result))))

; Check SCHEDULE's atoms (bound and work limit 0 = unlimited).
(: mg:session-advance (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-advance (-> Atom Atom Atom Atom Atom Atom))
(= (mg:session-advance $session $space $schedule $bound $limit)
   (function (chain (eval (__cetta_lib_megalodon_session-advance $session $space $schedule $bound $limit)) $result (return $result))))

; Continue with the session's exact unfinished suffix.
(: mg:session-resume (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-resume (-> Atom Atom Atom Atom Atom))
(= (mg:session-resume $session $space $bound $limit)
   (function (chain (eval (__cetta_lib_megalodon_session-resume $session $space $bound $limit)) $result (return $result))))

; The retained checkpoint's report (read-only).
(: mg:session-inspect (-> %Undefined% Atom))
(: __cetta_lib_megalodon_session-inspect (-> Atom Atom))
(= (mg:session-inspect $session)
   (function (chain (eval (__cetta_lib_megalodon_session-inspect $session)) $result (return $result))))

; True when the submitted batch finished.
(: mg:session-is-done (-> %Undefined% Atom))
(: __cetta_lib_megalodon_session-is-done (-> Atom Atom))
(= (mg:session-is-done $session)
   (function (chain (eval (__cetta_lib_megalodon_session-is-done $session)) $result (return $result))))

; A checked atom's judgment.
(: mg:session-judgment (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-judgment (-> Atom Atom Atom))
(= (mg:session-judgment $session $address)
   (function (chain (eval (__cetta_lib_megalodon_session-judgment $session $address)) $result (return $result))))

; Adopt the space's new revision if every checked atom is unchanged.
(: mg:session-rebase (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-rebase (-> Atom Atom Atom))
(= (mg:session-rebase $session $space)
   (function (chain (eval (__cetta_lib_megalodon_session-rebase $session $space)) $result (return $result))))

; Move to the live theory if the checkpoint's footprint agrees.
(: mg:session-revalidate (-> %Undefined% Atom))
(: __cetta_lib_megalodon_session-revalidate (-> Atom Atom))
(= (mg:session-revalidate $session)
   (function (chain (eval (__cetta_lib_megalodon_session-revalidate $session)) $result (return $result))))

; Release the checkpoint.
(: mg:session-cancel (-> %Undefined% Atom))
(: __cetta_lib_megalodon_session-cancel (-> Atom Atom))
(= (mg:session-cancel $session)
   (function (chain (eval (__cetta_lib_megalodon_session-cancel $session)) $result (return $result))))

; A closed root of a finished batch, as a theorem of CLAIM.
(: mg:session-finish (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_session-finish (-> Atom Atom Atom Atom))
(= (mg:session-finish $session $root $claim)
   (function (chain (eval (__cetta_lib_megalodon_session-finish $session $root $claim)) $result (return $result))))

; Natively check a megalodon -sexprinfo export (POLICY: (axioms all) or (axioms NAME ...)).
(: mg:import (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_import (-> Atom Atom Atom Atom))
(= (mg:import $authority $path $policy)
   (function (chain (eval (__cetta_lib_megalodon_import $authority $path $policy)) $result (return $result))))

; Reload a saved library, rechecking everything.
(: mg:load-library (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_load-library (-> Atom Atom Atom Atom))
(= (mg:load-library $authority $path $policy)
   (function (chain (eval (__cetta_lib_megalodon_load-library $authority $path $policy)) $result (return $result))))

; Save the live declarations and theorem evidence (never overwrites).
(: mg:save-library (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_save-library (-> Atom Atom Atom))
(= (mg:save-library $theory $path)
   (function (chain (eval (__cetta_lib_megalodon_save-library $theory $path)) $result (return $result))))

; ── try- forms ──────────────────────────────────────────────────────────
; (mg:try-OP ARGS ..) is (mg:OP ARGS ..), except that a refusal, malformed
; input, exhaustion, resource stop, denial or conflict is the value
; (Error CALL (KIND "reason")) rather than a raised error, so search code
; can branch on it.  Evaluator cancellation still interrupts the call.

(: mg:try-parameter (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-parameter (-> Atom Atom Atom Atom))
(= (mg:try-parameter $authority $name $type)
   (function (chain (eval (__cetta_lib_megalodon_try-parameter $authority $name $type)) $result (return $result))))

(: mg:try-axiom (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-axiom (-> Atom Atom Atom Atom))
(= (mg:try-axiom $authority $name $prop)
   (function (chain (eval (__cetta_lib_megalodon_try-axiom $authority $name $prop)) $result (return $result))))

(: mg:try-define (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-define (-> Atom Atom Atom Atom Atom))
(= (mg:try-define $theory $name $type $body)
   (function (chain (eval (__cetta_lib_megalodon_try-define $theory $name $type $body)) $result (return $result))))

(: mg:try-withdraw (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-withdraw (-> Atom Atom Atom))
(= (mg:try-withdraw $authority $name)
   (function (chain (eval (__cetta_lib_megalodon_try-withdraw $authority $name)) $result (return $result))))

(: mg:try-check (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-check (-> Atom Atom Atom Atom))
(= (mg:try-check $theory $context $proof)
   (function (chain (eval (__cetta_lib_megalodon_try-check $theory $context $proof)) $result (return $result))))

(: mg:try-check-bounded (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-check-bounded (-> Atom Atom Atom Atom Atom))
(= (mg:try-check-bounded $theory $context $proof $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-check-bounded $theory $context $proof $limit)) $result (return $result))))

(: mg:try-prove (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-prove (-> Atom Atom Atom Atom Atom))
(= (mg:try-prove $theory $name $claim $proof)
   (function (chain (eval (__cetta_lib_megalodon_try-prove $theory $name $claim $proof)) $result (return $result))))

(: mg:try-publish (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-publish (-> Atom Atom Atom Atom))
(= (mg:try-publish $theory $theorem $name)
   (function (chain (eval (__cetta_lib_megalodon_try-publish $theory $theorem $name)) $result (return $result))))

(: mg:try-publish-claim (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-publish-claim (-> Atom Atom Atom Atom Atom))
(= (mg:try-publish-claim $theory $theorem $name $claim)
   (function (chain (eval (__cetta_lib_megalodon_try-publish-claim $theory $theorem $name $claim)) $result (return $result))))

(: mg:try-known (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-known (-> Atom Atom Atom))
(= (mg:try-known $theory $name)
   (function (chain (eval (__cetta_lib_megalodon_try-known $theory $name)) $result (return $result))))

(: mg:try-hyp (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-hyp (-> Atom Atom Atom Atom))
(= (mg:try-hyp $theory $context $index)
   (function (chain (eval (__cetta_lib_megalodon_try-hyp $theory $context $index)) $result (return $result))))

(: mg:try-known-in (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-known-in (-> Atom Atom Atom Atom))
(= (mg:try-known-in $theory $context $name)
   (function (chain (eval (__cetta_lib_megalodon_try-known-in $theory $context $name)) $result (return $result))))

(: mg:try-term-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-term-app (-> Atom Atom Atom))
(= (mg:try-term-app $theorem $term)
   (function (chain (eval (__cetta_lib_megalodon_try-term-app $theorem $term)) $result (return $result))))

(: mg:try-proof-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-proof-app (-> Atom Atom Atom))
(= (mg:try-proof-app $implication $antecedent)
   (function (chain (eval (__cetta_lib_megalodon_try-proof-app $implication $antecedent)) $result (return $result))))

(: mg:try-term-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_try-term-lam (-> Atom Atom))
(= (mg:try-term-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_try-term-lam $theorem)) $result (return $result))))

(: mg:try-term-lam-at (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-term-lam-at (-> Atom Atom Atom))
(= (mg:try-term-lam-at $theorem $type)
   (function (chain (eval (__cetta_lib_megalodon_try-term-lam-at $theorem $type)) $result (return $result))))

(: mg:try-proof-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_try-proof-lam (-> Atom Atom))
(= (mg:try-proof-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_try-proof-lam $theorem)) $result (return $result))))

(: mg:try-proof-lam-of (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-proof-lam-of (-> Atom Atom Atom))
(= (mg:try-proof-lam-of $theorem $source)
   (function (chain (eval (__cetta_lib_megalodon_try-proof-lam-of $theorem $source)) $result (return $result))))

(: mg:try-type-app (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-type-app (-> Atom Atom Atom))
(= (mg:try-type-app $theorem $type)
   (function (chain (eval (__cetta_lib_megalodon_try-type-app $theorem $type)) $result (return $result))))

(: mg:try-type-lam (-> %Undefined% Atom))
(: __cetta_lib_megalodon_try-type-lam (-> Atom Atom))
(= (mg:try-type-lam $theorem)
   (function (chain (eval (__cetta_lib_megalodon_try-type-lam $theorem)) $result (return $result))))

(: mg:try-check-evidence (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-check-evidence (-> Atom Atom Atom))
(= (mg:try-check-evidence $theory $evidence)
   (function (chain (eval (__cetta_lib_megalodon_try-check-evidence $theory $evidence)) $result (return $result))))

(: mg:try-normalize (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-normalize (-> Atom Atom Atom))
(= (mg:try-normalize $theory $term)
   (function (chain (eval (__cetta_lib_megalodon_try-normalize $theory $term)) $result (return $result))))

(: mg:try-normalize-bounded (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-normalize-bounded (-> Atom Atom Atom Atom))
(= (mg:try-normalize-bounded $theory $term $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-normalize-bounded $theory $term $limit)) $result (return $result))))

(: mg:try-infer (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-infer (-> Atom Atom Atom Atom))
(= (mg:try-infer $theory $context $term)
   (function (chain (eval (__cetta_lib_megalodon_try-infer $theory $context $term)) $result (return $result))))

(: mg:try-convertible (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-convertible (-> Atom Atom Atom Atom Atom))
(= (mg:try-convertible $theory $context $left $right)
   (function (chain (eval (__cetta_lib_megalodon_try-convertible $theory $context $left $right)) $result (return $result))))

(: mg:try-convertible-bounded (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-convertible-bounded (-> Atom Atom Atom Atom Atom Atom))
(= (mg:try-convertible-bounded $theory $context $left $right $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-convertible-bounded $theory $context $left $right $limit)) $result (return $result))))

(: mg:try-conversion-trace (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-conversion-trace (-> Atom Atom Atom Atom Atom Atom))
(= (mg:try-conversion-trace $theory $compiler $theorem $claim $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-conversion-trace $theory $compiler $theorem $claim $limit))
                    $result (return $result))))

(: mg:try-term-binder (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-term-binder (-> Atom Atom Atom Atom))
(= (mg:try-term-binder $theory $context $type)
   (function (chain (eval (__cetta_lib_megalodon_try-term-binder $theory $context $type)) $result (return $result))))

(: mg:try-proof-binder (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-proof-binder (-> Atom Atom Atom Atom))
(= (mg:try-proof-binder $theory $context $prop)
   (function (chain (eval (__cetta_lib_megalodon_try-proof-binder $theory $context $prop)) $result (return $result))))

(: mg:try-type-binder (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-type-binder (-> Atom Atom Atom))
(= (mg:try-type-binder $theory $context)
   (function (chain (eval (__cetta_lib_megalodon_try-type-binder $theory $context)) $result (return $result))))

(: mg:try-session-begin (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-begin (-> Atom Atom Atom))
(= (mg:try-session-begin $theory $space)
   (function (chain (eval (__cetta_lib_megalodon_try-session-begin $theory $space)) $result (return $result))))

(: mg:try-session-begin-mode (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-begin-mode (-> Atom Atom Atom Atom))
(= (mg:try-session-begin-mode $theory $space $mode)
   (function (chain (eval (__cetta_lib_megalodon_try-session-begin-mode $theory $space $mode)) $result (return $result))))

(: mg:try-session-advance (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-advance (-> Atom Atom Atom Atom Atom Atom))
(= (mg:try-session-advance $session $space $schedule $bound $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-session-advance $session $space $schedule $bound $limit)) $result (return $result))))

(: mg:try-session-resume (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-resume (-> Atom Atom Atom Atom Atom))
(= (mg:try-session-resume $session $space $bound $limit)
   (function (chain (eval (__cetta_lib_megalodon_try-session-resume $session $space $bound $limit)) $result (return $result))))

(: mg:try-session-rebase (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-rebase (-> Atom Atom Atom))
(= (mg:try-session-rebase $session $space)
   (function (chain (eval (__cetta_lib_megalodon_try-session-rebase $session $space)) $result (return $result))))

(: mg:try-session-revalidate (-> %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-revalidate (-> Atom Atom))
(= (mg:try-session-revalidate $session)
   (function (chain (eval (__cetta_lib_megalodon_try-session-revalidate $session)) $result (return $result))))

(: mg:try-session-finish (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-session-finish (-> Atom Atom Atom Atom))
(= (mg:try-session-finish $session $root $claim)
   (function (chain (eval (__cetta_lib_megalodon_try-session-finish $session $root $claim)) $result (return $result))))

(: mg:try-import (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-import (-> Atom Atom Atom Atom))
(= (mg:try-import $authority $path $policy)
   (function (chain (eval (__cetta_lib_megalodon_try-import $authority $path $policy)) $result (return $result))))

(: mg:try-load-library (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_megalodon_try-load-library (-> Atom Atom Atom Atom))
(= (mg:try-load-library $authority $path $policy)
   (function (chain (eval (__cetta_lib_megalodon_try-load-library $authority $path $policy)) $result (return $result))))

; ── ordinary data helpers ─────────────────────────────────────────────────

; The empty context <0, [], []>.
(= (mg:empty-context) (Megalodon.context 0 (types) (hypotheses)))

; The two parts of (Megalodon.theory THEORY AUTHORITY).
(= (mg:use $pair) (let (Megalodon.theory $theory $authority) $pair $theory))
(= (mg:authority $pair) (let (Megalodon.theory $theory $authority) $pair $authority))

; (let $v (mg:new-theory PROFILE) (new-state $v)), for a bind! name that
; holds one theory in every dialect: !(bind! &th (mg:new-theory-state egal))
; and then (get-state &th).
(= (mg:new-theory-state $profile) (let $pair (mg:new-theory $profile) (new-state $pair)))

; The hypotheses of a context, innermost first.
(= (mg:hypotheses (Megalodon.context $depth $types $hypotheses)) (cdr-atom $hypotheses))

; The kernel's name of the declaration with the source name SOURCE (the first
; found); no answer when no declaration has it.  A declaration's data is its
; kind, its name, its type or statement, then its provenance.
(= (mg:named $theory $source)
   (let $found (mg:lookup $theory $source)
     (if (== $found (Megalodon.found)) (empty)
         (let* (($declarations (cdr-atom $found))
                ($first (car-atom $declarations))
                ($fields (cdr-atom $first)))
           (car-atom $fields)))))

; ── tactics ──────────────────────────────────────────────────────────────
; A tactic is data, run by (mg:run TACTIC THEORY CONTEXT GOAL).  Its answer
; is a theorem of CONTEXT |- GOAL up to conversion (a theorem states the
; kernel's proposition, which may be GOAL's normal form); no answer when it
; finds no proof.  Tactics are untrusted search: every theorem comes from a
; checked native rule, a refused rule gives no answer, and nothing else
; becomes a theorem.
;   Tac.assumption            a hypothesis convertible with the goal
;   (Tac.exact THEOREM)       THEOREM, when it states the goal in CONTEXT
;   (Tac.intro TACTIC)        introduce the goal's implication, term or type
;                             binder (unfolding definitions if need be) and
;                             prove the body by TACTIC
;   (Tac.intros TACTIC)       introduce every leading binder, then TACTIC
;   (Tac.apply SOURCE TACTIC) backchain: SOURCE states P1 -> .. -> Pn -> GOAL;
;                             TACTIC proves each Pi
;   (Tac.first TACTIC TACTIC) the first tactic with an answer
;   (Tac.auto DEPTH (lemmas NAME ..))
;                             assumption, introduction and backchaining on
;                             the hypotheses and the named knowns, at most
;                             DEPTH backchaining steps deep
;   (Tac.conv EQ PATH CONVERSION TACTIC), (Tac.rewrite EQ SOURCE PATH TACTIC),
;   (Tac.prove EQ PROVER)     with megalodon_equations imported: convert the
;                             goal's subterm at PATH, or rewrite it by the
;                             equation SOURCE states, and prove the goal that
;                             results by TACTIC; or prove the goal by a prover
; A SOURCE is (From.hyp I), (From.known NAME), (From.theorem THEOREM),
; (From.instance SOURCE (terms M ..)) or (From.type-instance SOURCE (types A ..)).

(= (mg:run $tactic $theory $context $goal)
   (case $tactic
     ((Tac.assumption (mg:assumption $theory $context $goal))
      ((Tac.exact $given) (mg:exact $theory $context $goal $given))
      ((Tac.intro $body-tactic) (mg:intro $theory $context $goal $body-tactic))
      ((Tac.intros $body-tactic) (mg:intros $theory $context $goal $body-tactic))
      ((Tac.apply $source $premise-tactic) (mg:apply $theory $context $goal $source $premise-tactic))
      ((Tac.first $one $two) (mg:first $theory $context $goal $one $two))
      ((Tac.auto $depth $lemmas) (mg:auto $theory $context $goal $depth $lemmas))
      ((Tac.conv $eq $path $conversion $then) (mg:convert $theory $context $goal $eq $path $conversion $then))
      ((Tac.rewrite $eq $source $path $then) (mg:rewrite $theory $context $goal $eq $source $path $then))
      ((Tac.prove $eq $prover) (mg:prove-with $theory $context $goal $eq $prover))
      ($other (Error (mg:run $other) (MegalodonMalformed "unknown tactic"))))))

; The first answer of ONE, else TWO's.
(= (mg:first $theory $context $goal $one $two)
   (let $found (collapse (mg:run $one $theory $context $goal))
     (if (== $found ()) (mg:run $two $theory $context $goal) (car-atom $found))))

; assumption: the innermost hypothesis convertible with GOAL.
(= (mg:assumption $theory $context $goal)
   (mg:assumption-at $theory $context $goal (mg:hypotheses $context) 0))
(= (mg:assumption-at $theory $context $goal $rest $index)
   (if (== $rest ())
       (empty)
       (case (mg:try-convertible $theory $context (car-atom $rest) $goal)
         (((Error $call $why) (empty))
          ($same (if $same
                     (mg:hyp $theory $context $index)
                     (mg:assumption-at $theory $context $goal (cdr-atom $rest) (+ $index 1))))))))

; exact: a theorem already in hand.
(= (mg:exact $theory $context $goal $theorem)
   (if (== (mg:context $theorem) $context)
       (case (mg:try-convertible $theory $context (mg:proposition $theorem) $goal)
         (((Error $call $why) (empty))
          ($same (if $same $theorem (empty)))))
       (empty)))

; intro: one binder of the goal, closed by the matching checked rule.
(= (mg:intro $theory $context $goal $tactic)
   (case $goal
     (((Tm.imp $antecedent $consequent)
       (mg:intro-imp $theory $context $antecedent $consequent $tactic))
      ((Tm.all $type $body) (mg:intro-all $theory $context $type $body $tactic))
      ((Tm.typeAll $body) (mg:intro-type $theory $context $body $tactic))
      ($other (mg:intro-unfolded $theory $context $other $tactic)))))
(= (mg:intro-unfolded $theory $context $goal $tactic)
   (case (mg:try-normalize $theory $goal)
     (((Error $call $why) (empty))
      ($normal (if (== $normal $goal) (empty) (mg:intro $theory $context $normal $tactic))))))
(= (mg:intro-imp $theory $context $antecedent $consequent $tactic)
   (case (mg:try-proof-binder $theory $context $antecedent)
     (((Error $call $why) (empty))
      ($inner (mg:close-imp (mg:run $tactic $theory $inner $consequent) $antecedent)))))
(= (mg:close-imp $theorem $antecedent)
   (case (mg:try-proof-lam-of $theorem $antecedent)
     (((Error $call $why) (empty)) ($closed $closed))))
(= (mg:intro-all $theory $context $type $body $tactic)
   (case (mg:try-term-binder $theory $context $type)
     (((Error $call $why) (empty))
      ($inner (mg:close-all (mg:run $tactic $theory $inner $body) $type)))))
(= (mg:close-all $theorem $type)
   (case (mg:try-term-lam-at $theorem $type)
     (((Error $call $why) (empty)) ($closed $closed))))
(= (mg:intro-type $theory $context $body $tactic)
   (case (mg:try-type-binder $theory $context)
     (((Error $call $why) (empty))
      ($inner (mg:close-type (mg:run $tactic $theory $inner $body))))))
(= (mg:close-type $theorem)
   (case (mg:try-type-lam $theorem)
     (((Error $call $why) (empty)) ($closed $closed))))

; intros: every leading binder.
(= (mg:intros $theory $context $goal $tactic)
   (case $goal
     (((Tm.imp $a $b) (mg:intro $theory $context $goal (Tac.intros $tactic)))
      ((Tm.all $a $b) (mg:intro $theory $context $goal (Tac.intros $tactic)))
      ((Tm.typeAll $b) (mg:intro $theory $context $goal (Tac.intros $tactic)))
      ($other (mg:run $tactic $theory $context $other)))))

; Sources of backchaining.
(= (mg:source $theory $context $source)
   (case $source
     (((From.hyp $index)
       (case (mg:try-hyp $theory $context $index) (((Error $call $why) (empty)) ($h $h))))
      ((From.known $name)
       (case (mg:try-known-in $theory $context $name) (((Error $call $why) (empty)) ($k $k))))
      ((From.theorem $given) $given)
      ((From.instance $inner $terms)
       (mg:instantiate (mg:source $theory $context $inner) (cdr-atom $terms)))
      ((From.type-instance $inner $types)
       (mg:instantiate-types (mg:source $theory $context $inner) (cdr-atom $types)))
      ($other (Error (mg:source $other) (MegalodonMalformed "unknown source"))))))

; THEOREM instantiated at terms M .. (termApp), and at types A .. (typeApp),
; in order.
(= (mg:instantiate $theorem $terms)
   (if (== $terms ())
       $theorem
       (case (mg:try-term-app $theorem (car-atom $terms))
         (((Error $call $why) (empty))
          ($next (mg:instantiate $next (cdr-atom $terms)))))))
(= (mg:instantiate-types $theorem $types)
   (if (== $types ())
       $theorem
       (case (mg:try-type-app $theorem (car-atom $types))
         (((Error $call $why) (empty))
          ($next (mg:instantiate-types $next (cdr-atom $types)))))))

; apply: modus ponens on SOURCE's premises until its conclusion is GOAL.
(= (mg:apply $theory $context $goal $source $tactic)
   (mg:backchain $theory $context $goal (mg:source $theory $context $source) $tactic))
(= (mg:backchain $theory $context $goal $theorem $tactic)
   (let $prop (mg:proposition $theorem)
     (case (mg:try-convertible $theory $context $prop $goal)
       (((Error $call $why) (empty))
        ($same (if $same
                   $theorem
                   (mg:backchain-premise $theory $context $goal $theorem $prop $tactic)))))))
(= (mg:backchain-premise $theory $context $goal $theorem $prop $tactic)
   (case $prop
     (((Tm.imp $premise $rest)
       (case (mg:try-proof-app $theorem (mg:run $tactic $theory $context $premise))
         (((Error $call $why) (empty))
          ($next (mg:backchain $theory $context $goal $next $tactic)))))
      ($other (empty)))))

; auto: a short composite search.
(= (mg:auto $theory $context $goal $depth $lemmas)
   (if (< $depth 1)
       (empty)
       (let $assumed (collapse (mg:assumption $theory $context $goal))
         (if (== $assumed ())
             (let $introduced (collapse (mg:intro $theory $context $goal (Tac.auto $depth $lemmas)))
               (if (== $introduced ())
                   (mg:auto-hyps $theory $context $goal (- $depth 1) $lemmas
                                 (mg:hypotheses $context) 0)
                   (car-atom $introduced)))
             (car-atom $assumed)))))
(= (mg:auto-hyps $theory $context $goal $depth $lemmas $rest $index)
   (if (== $rest ())
       (mg:auto-lemmas $theory $context $goal $depth $lemmas (cdr-atom $lemmas))
       (let $found (collapse (mg:apply $theory $context $goal (From.hyp $index)
                                       (Tac.auto $depth $lemmas)))
         (if (== $found ())
             (mg:auto-hyps $theory $context $goal $depth $lemmas (cdr-atom $rest) (+ $index 1))
             (car-atom $found)))))
(= (mg:auto-lemmas $theory $context $goal $depth $lemmas $rest)
   (if (== $rest ())
       (empty)
       (let $found (collapse (mg:apply $theory $context $goal (From.known (car-atom $rest))
                                       (Tac.auto $depth $lemmas)))
         (if (== $found ())
             (mg:auto-lemmas $theory $context $goal $depth $lemmas (cdr-atom $rest))
             (car-atom $found)))))

; Prove a closed CLAIM by TACTIC and publish it as the known NAME.
(= (mg:prove-by $theory $name $claim $tactic)
   (let $found (collapse (mg:run $tactic $theory (mg:empty-context) $claim))
     (if (== $found ())
         (Error (mg:prove-by $name $claim) (MegalodonUnproved "the tactic found no proof"))
         (mg:publish-claim $theory (car-atom $found) $name $claim))))

; Three Tier-0 views of an existing Megalodon theory and its theorem handles.
(: __cetta_lib_megalodon_tcalc (-> Atom Atom))
(= (mg:tcalc $theory)
   (function (chain (eval (__cetta_lib_megalodon_tcalc $theory)) $result (return $result))))
(: __cetta_lib_megalodon_tcalc-cite (-> Atom Atom Atom))
(= (mg:tcalc-cite $session $theorem)
   (function (chain (eval (__cetta_lib_megalodon_tcalc-cite $session $theorem)) $result (return $result))))
(: __cetta_lib_megalodon_tcalc-theorem (-> Atom Atom))
(= (mg:tcalc-theorem $proof)
   (function (chain (eval (__cetta_lib_megalodon_tcalc-theorem $proof)) $result (return $result))))
