; The transform calculus, tcalc, as a module of MeTTa: (import! &self tcalc).
; tcalc is a moving target, a family of transform steps that differ in a few
; choices; every answer starts with the interpretation it was computed under.
; A program is an expression of its forms as a .tcalc file writes them,
; ((step one) (token 1) (rule a (take (token $x)) (make (got a $x)))),
; or the same forms as text.
; A profile is a string of axis settings, as --profile takes it; "" for none.
; A variable in an atom is an unknown of the state; an unknown in an answer is
; the variable $uN.  A refusal is an Error with the runner's message.
; See docs/tcalc.md, section 9.

; The program of a file, in tcalc's own, f1r3lang or CHR notation (by suffix).
(: tcalc:load (-> %Undefined% Atom))
(: __cetta_lib_tcalc_load (-> Atom Atom))
(= (tcalc:load $path)
   (function (chain (eval (__cetta_lib_tcalc_load $path)) $result (return $result))))

; A run, as cetta --lang tcalc prints it: per interpretation its line, then
; (outcome ATOM ...) per outcome, (ambiguous ...) and (explored ...).
(: tcalc:outcomes (-> Atom %Undefined% Atom))
(: __cetta_lib_tcalc_outcomes (-> Atom Atom Atom))
(= (tcalc:outcomes $program $profile)
   (function (chain (eval (__cetta_lib_tcalc_outcomes $program $profile)) $result (return $result))))

; Compile a regular token expression read by the language-definition
; library, or compare the complete words of two such expressions.
(: tcalc:token-automaton (-> Atom Atom))
(: __cetta_lib_tcalc_token_automaton (-> Atom Atom))
(= (tcalc:token-automaton $pattern)
   (function (chain (eval (__cetta_lib_tcalc_token_automaton $pattern)) $result (return $result))))

(: tcalc:token-inclusion (-> Atom Atom Atom))
(: __cetta_lib_tcalc_token_inclusion (-> Atom Atom Atom))
(= (tcalc:token-inclusion $left $right)
   (function (chain (eval (__cetta_lib_tcalc_token_inclusion $left $right)) $result (return $result))))

; Work available with this profile and no program override.
(: tcalc:profile-budget (-> %Undefined% Number))
(: __cetta_lib_tcalc_profile_budget (-> Atom Atom))
(= (tcalc:profile-budget $profile)
   (function (chain (eval (__cetta_lib_tcalc_profile_budget $profile)) $limit (return $limit))))

; One step from a state, an expression of atoms: per interpretation its line,
; then (successor ATOM ...) per state reached and (stepped ...).
(: tcalc:step (-> Atom %Undefined% Atom Atom))
(: __cetta_lib_tcalc_step (-> Atom Atom Atom Atom))
(= (tcalc:step $program $profile $state)
   (function (chain (eval (__cetta_lib_tcalc_step $program $profile $state)) $result (return $result))))

; In each outcome, the atoms a read of the pattern can select: per
; interpretation its line, then (answers (outcome ATOM ...) ATOM ...).
(: tcalc:query (-> Atom %Undefined% Atom Atom))
(: __cetta_lib_tcalc_query (-> Atom Atom Atom Atom))
(= (tcalc:query $program $profile $pattern)
   (function (chain (eval (__cetta_lib_tcalc_query $program $profile $pattern)) $result (return $result))))

; The permutation that puts canonical terms in carrier order. OPEN counts
; common outer abstractions to open before comparing their bodies.
(: tcalc:collection-order (-> Atom %Undefined% Atom))
(: __cetta_lib_tcalc_collection_order (-> Atom Atom Atom))
(= (tcalc:collection-order $members $open)
   (function (chain (eval (__cetta_lib_tcalc_collection_order $members $open)) $order (return $order))))

; Each typed rule occurrence and its alpha class in the admitted program.
(: tcalc:rule-classes (-> Atom Atom))
(: __cetta_lib_tcalc_rule_classes (-> Atom Atom))
(= (tcalc:rule-classes $program)
   (function (chain (eval (__cetta_lib_tcalc_rule_classes $program)) $classes (return $classes))))

; Evaluate CALL in SPACE through demand-driven tcalc rules guarded by per-head
; version counters, preserving exact MeTTa answer multiplicities and returning
; each answer directly. Undefined heads stay data and definitions outside the
; compiled fragment run on the interpreter.
(: tcalc:space-eval (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_eval (-> Atom Atom Atom))
(= (tcalc:space-eval $space $call)
   (function (chain (eval (__cetta_lib_tcalc_space_eval $space $call)) $result (return $result))))

; Return the compiled tcalc program for a space's definitions rooted at HEAD,
; or (tcalc-not-compiled HEAD REASON) when HEAD is outside the compiled fragment.
(: tcalc:space-program (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_program (-> Atom Atom Atom))
(= (tcalc:space-program $space $head)
   (function (chain (eval (__cetta_lib_tcalc_space_program $space $head)) $result (return $result))))

; Inspect the per-head version-guarded cache for a space and head symbol:
; returns (tcalc-cache-stats (compiles N) (hits M) (deps (h1 h2 ...))).
(: tcalc:space-cache-stats (-> %Undefined% Atom Atom))
(: __cetta_lib_tcalc_space_cache_stats (-> Atom Atom Atom))
(= (tcalc:space-cache-stats $space $head)
   (function (chain (eval (__cetta_lib_tcalc_space_cache_stats $space $head)) $result (return $result))))

; Live guest sessions and the three ways to issue checked operations on their handles.
(: __cetta_lib_tcalc_guest_open (-> Atom Atom))
(= (mg:tcalc)
   (function (chain (eval (__cetta_lib_tcalc_guest_open hotg)) $result (return $result))))
(= (dk:tcalc)
   (function (chain (eval (__cetta_lib_tcalc_guest_open dedukti)) $result (return $result))))
(: __cetta_lib_tcalc_guest_view (-> Atom Atom Atom))
(: tcalc:view (-> %Undefined% %Undefined% Atom))
(= (tcalc:view $origin $style)
   (function (chain (eval (__cetta_lib_tcalc_guest_view $origin $style)) $result (return $result))))
(: __cetta_lib_tcalc_guest_node (-> Atom Atom Atom Atom))
(: tcalc:node (-> %Undefined% Atom Atom Atom))
(= (tcalc:node $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_node $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_infer (-> Atom Atom Atom Atom))
(: tcalc:infer (-> %Undefined% Atom Atom Atom))
(= (tcalc:infer $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_infer $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_declare (-> Atom Atom Atom Atom))
(: tcalc:declare (-> %Undefined% Atom Atom Atom))
(= (tcalc:declare $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_declare $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_inspect (-> Atom Atom Atom Atom))
(: tcalc:inspect (-> %Undefined% Atom Atom Atom))
(= (tcalc:inspect $origin $operation $operands)
   (function (chain (eval (__cetta_lib_tcalc_guest_inspect $origin $operation $operands)) $result (return $result))))
(: __cetta_lib_tcalc_guest_same (-> Atom Atom Atom))
(: tcalc:same (-> %Undefined% %Undefined% Atom))
(= (tcalc:same $a $b)
   (function (chain (eval (__cetta_lib_tcalc_guest_same $a $b)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_set (-> Atom Atom Atom Atom))
(: tcalc:reg-set (-> %Undefined% %Undefined% %Undefined% Atom))
(= (tcalc:reg-set $flat $index $value)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_set $flat $index $value)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_get (-> Atom Atom Atom))
(: tcalc:reg-get (-> %Undefined% %Undefined% Atom))
(= (tcalc:reg-get $flat $index)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_get $flat $index)) $result (return $result))))
(: __cetta_lib_tcalc_guest_reg_infer (-> Atom Atom Atom Atom Atom))
(: tcalc:reg-infer (-> %Undefined% %Undefined% Atom Atom Atom))
(= (tcalc:reg-infer $flat $destination $operation $registers)
   (function (chain (eval (__cetta_lib_tcalc_guest_reg_infer $flat $destination $operation $registers)) $result (return $result))))
(: __cetta_lib_tcalc_guest_begin (-> Atom Atom Atom))
(: tcalc:begin (-> %Undefined% Atom Atom))
(= (tcalc:begin $frames $operation)
   (function (chain (eval (__cetta_lib_tcalc_guest_begin $frames $operation)) $result (return $result))))
(: __cetta_lib_tcalc_guest_cite (-> Atom Atom Atom))
(: tcalc:cite (-> %Undefined% %Undefined% Atom))
(= (tcalc:cite $frames $operand)
   (function (chain (eval (__cetta_lib_tcalc_guest_cite $frames $operand)) $result (return $result))))
(: __cetta_lib_tcalc_guest_return (-> Atom Atom))
(: tcalc:return (-> %Undefined% Atom))
(= (tcalc:return $frames)
   (function (chain (eval (__cetta_lib_tcalc_guest_return $frames)) $result (return $result))))
(: __cetta_lib_tcalc_guest_cancel (-> Atom Atom))
(: tcalc:cancel (-> %Undefined% Atom))
(= (tcalc:cancel $frames)
   (function (chain (eval (__cetta_lib_tcalc_guest_cancel $frames)) $result (return $result))))
