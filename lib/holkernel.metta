; HOL Light kernel. The native engine answers by default. With --check kernel.hol=reference the compiled
; HOLLightKernel.module answers, and with kernel.hol=checked both run. See docs/proof_engines.txt.
; Import with (import! &self holkernel).
; Sessions default to standard axioms; (hol:kernel open) explicitly allows user axioms.
; Checking does not record derivations; (hol:kernel standard record) retains them for export.
; Canonical type/term data is held as written. Use let to supply a prepared value.
; Sessions, terms and theorems are opaque seals; printed names carry no authority.
; See docs/hol_light.txt for the kernel, ownership and observation contracts.

(: hol:kernel (-> Atom))
(= (hol:kernel)
   (function (chain (eval (__cetta_lib_hol_kernel standard)) $result (return $result))))

(: hol:kernel (-> %Undefined% Atom))
(: __cetta_lib_hol_kernel (-> Atom Atom))
(= (hol:kernel $policy)
   (function (chain (eval (__cetta_lib_hol_kernel $policy)) $result (return $result))))

(: hol:kernel (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_kernel (-> Atom Atom Atom))
(= (hol:kernel $policy $mode)
   (function (chain (eval (__cetta_lib_hol_kernel $policy $mode)) $result (return $result))))

(: hol:stats (-> %Undefined% Atom))
(: __cetta_lib_hol_stats (-> Atom Atom))
(= (hol:stats $k)
   (function (chain (eval (__cetta_lib_hol_stats $k)) $result (return $result))))

(: hol:check-dag (-> %Undefined% Atom %Undefined% Atom))
(: __cetta_lib_hol_check-dag (-> Atom Atom Atom Atom))
(= (hol:check-dag $k $rows $root)
   (function (chain (eval (__cetta_lib_hol_check-dag $k $rows $root)) $result (return $result))))

; A checkpoint owns the exact declaration history used by the checker.
(: hol:check-dag-at (-> %Undefined% Atom %Undefined% Atom))
(: __cetta_lib_hol_check-dag-at (-> Atom Atom Atom Atom))
(= (hol:check-dag-at $environment $rows $root)
   (function (chain (eval (__cetta_lib_hol_check-dag-at $environment $rows $root)) $result (return $result))))

(= (hol:admits-at $environment $theorem)
   (function (chain (eval (__cetta_lib_hol_admits-at $environment $theorem)) $result (return $result))))

(: hol:budget (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_budget (-> Atom Atom Atom))
(= (hol:budget $k $budget)
   (function (chain (eval (__cetta_lib_hol_budget $k $budget)) $result (return $result))))

(: hol:replay (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_replay (-> Atom Atom Atom))
(= (hol:replay $k $path)
   (function (chain (eval (__cetta_lib_hol_replay $k $path)) $result (return $result))))

(: hol:replay (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_replay (-> Atom Atom Atom Atom))
(= (hol:replay $k $path $policy)
   (function (chain (eval (__cetta_lib_hol_replay $k $path $policy)) $result (return $result))))

(: hol:theorem (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_theorem (-> Atom Atom Atom))
(= (hol:theorem $k $label)
   (function (chain (eval (__cetta_lib_hol_theorem $k $label)) $result (return $result))))

(: hol:sequent (-> %Undefined% Atom))
(: __cetta_lib_hol_sequent (-> Atom Atom))
(= (hol:sequent $th)
   (function (chain (eval (__cetta_lib_hol_sequent $th)) $result (return $result))))

(: hol:axioms (-> %Undefined% Atom))
(: __cetta_lib_hol_axioms (-> Atom Atom))
(= (hol:axioms $th)
   (function (chain (eval (__cetta_lib_hol_axioms $th)) $result (return $result))))

(: hol:standard (-> %Undefined% Atom))
(: __cetta_lib_hol_standard (-> Atom Atom))
(= (hol:standard $th)
   (function (chain (eval (__cetta_lib_hol_standard $th)) $result (return $result))))

(: hol:text (-> %Undefined% Atom))
(: __cetta_lib_hol_text (-> Atom Atom))
(= (hol:text $th)
   (function (chain (eval (__cetta_lib_hol_text $th)) $result (return $result))))

(: hol:event (-> %Undefined% Atom))
(: __cetta_lib_hol_event (-> Atom Atom))
(= (hol:event $th)
   (function (chain (eval (__cetta_lib_hol_event $th)) $result (return $result))))

(: hol:same-payload (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_same-payload (-> Atom Atom Atom))
(= (hol:same-payload $th1 $th2)
   (function (chain (eval (__cetta_lib_hol_same-payload $th1 $th2)) $result (return $result))))

(: hol:refl (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_refl (-> Atom Atom Atom))
(= (hol:refl $k $tm)
   (function (chain (eval (__cetta_lib_hol_refl $k $tm)) $result (return $result))))

(: hol:trans (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_trans (-> Atom Atom Atom))
(= (hol:trans $th1 $th2)
   (function (chain (eval (__cetta_lib_hol_trans $th1 $th2)) $result (return $result))))

(: hol:mk-comb (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_mk-comb (-> Atom Atom Atom))
(= (hol:mk-comb $th1 $th2)
   (function (chain (eval (__cetta_lib_hol_mk-comb $th1 $th2)) $result (return $result))))

(: hol:abs (-> %Undefined% Atom %Undefined% Atom))
(: __cetta_lib_hol_abs (-> Atom Atom Atom Atom))
(= (hol:abs $k $v $th)
   (function (chain (eval (__cetta_lib_hol_abs $k $v $th)) $result (return $result))))

(: hol:beta (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_beta (-> Atom Atom Atom))
(= (hol:beta $k $tm)
   (function (chain (eval (__cetta_lib_hol_beta $k $tm)) $result (return $result))))

(: hol:assume (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_assume (-> Atom Atom Atom))
(= (hol:assume $k $tm)
   (function (chain (eval (__cetta_lib_hol_assume $k $tm)) $result (return $result))))

(: hol:eq-mp (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_eq-mp (-> Atom Atom Atom))
(= (hol:eq-mp $th1 $th2)
   (function (chain (eval (__cetta_lib_hol_eq-mp $th1 $th2)) $result (return $result))))

(: hol:deduct-antisym (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_deduct-antisym (-> Atom Atom Atom))
(= (hol:deduct-antisym $th1 $th2)
   (function (chain (eval (__cetta_lib_hol_deduct-antisym $th1 $th2)) $result (return $result))))

(: hol:inst (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_inst (-> Atom Atom Atom))
(= (hol:inst $th $pairs)
   (function (chain (eval (__cetta_lib_hol_inst $th $pairs)) $result (return $result))))

(: hol:inst-type (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_inst-type (-> Atom Atom Atom))
(= (hol:inst-type $th $pairs)
   (function (chain (eval (__cetta_lib_hol_inst-type $th $pairs)) $result (return $result))))

(: hol:new-type (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_new-type (-> Atom Atom Atom Atom))
(= (hol:new-type $k $name $arity)
   (function (chain (eval (__cetta_lib_hol_new-type $k $name $arity)) $result (return $result))))

(: hol:new-constant (-> %Undefined% %Undefined% Atom Atom))
(: __cetta_lib_hol_new-constant (-> Atom Atom Atom Atom))
(= (hol:new-constant $k $name $ty)
   (function (chain (eval (__cetta_lib_hol_new-constant $k $name $ty)) $result (return $result))))

(: hol:new-axiom (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_new-axiom (-> Atom Atom Atom))
(= (hol:new-axiom $k $tm)
   (function (chain (eval (__cetta_lib_hol_new-axiom $k $tm)) $result (return $result))))

(: hol:new-definition (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_new-definition (-> Atom Atom Atom))
(= (hol:new-definition $k $eqn)
   (function (chain (eval (__cetta_lib_hol_new-definition $k $eqn)) $result (return $result))))

(: hol:new-type-definition (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_new-type-definition (-> Atom Atom Atom Atom Atom Atom))
(= (hol:new-type-definition $k $tyname $absname $repname $witness)
   (function (chain (eval (__cetta_lib_hol_new-type-definition $k $tyname $absname $repname $witness)) $result (return $result))))

(: hol:policy (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_policy (-> Atom Atom Atom))
(= (hol:policy $k $policy)
   (function (chain (eval (__cetta_lib_hol_policy $k $policy)) $result (return $result))))

(: hol:checkpoint (-> %Undefined% Atom))
(: __cetta_lib_hol_checkpoint (-> Atom Atom))
(= (hol:checkpoint $k)
   (function (chain (eval (__cetta_lib_hol_checkpoint $k)) $result (return $result))))

(: hol:restore (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_restore (-> Atom Atom Atom))
(= (hol:restore $k $env)
   (function (chain (eval (__cetta_lib_hol_restore $k $env)) $result (return $result))))

(: hol:admits (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_admits (-> Atom Atom Atom))
(= (hol:admits $k $th)
   (function (chain (eval (__cetta_lib_hol_admits $k $th)) $result (return $result))))

(: hol:term (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_term (-> Atom Atom Atom))
(= (hol:term $k $tm)
   (function (chain (eval (__cetta_lib_hol_term $k $tm)) $result (return $result))))

(: hol:type (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_type (-> Atom Atom Atom))
(= (hol:type $k $ty)
   (function (chain (eval (__cetta_lib_hol_type $k $ty)) $result (return $result))))

(: hol:term-data (-> %Undefined% Atom))
(: __cetta_lib_hol_term-data (-> Atom Atom))
(= (hol:term-data $tm)
   (function (chain (eval (__cetta_lib_hol_term-data $tm)) $result (return $result))))

(: hol:type-data (-> %Undefined% Atom))
(: __cetta_lib_hol_type-data (-> Atom Atom))
(= (hol:type-data $ty)
   (function (chain (eval (__cetta_lib_hol_type-data $ty)) $result (return $result))))

(: hol:conclusion (-> %Undefined% Atom))
(: __cetta_lib_hol_conclusion (-> Atom Atom))
(= (hol:conclusion $th)
   (function (chain (eval (__cetta_lib_hol_conclusion $th)) $result (return $result))))

(: hol:aconv (-> %Undefined% Atom Atom Atom))
(: __cetta_lib_hol_aconv (-> Atom Atom Atom Atom))
(= (hol:aconv $k $t1 $t2)
   (function (chain (eval (__cetta_lib_hol_aconv $k $t1 $t2)) $result (return $result))))

(: hol:type-of (-> %Undefined% Atom Atom))
(: __cetta_lib_hol_type-of (-> Atom Atom Atom))
(= (hol:type-of $k $tm)
   (function (chain (eval (__cetta_lib_hol_type-of $k $tm)) $result (return $result))))

; Sealed handles into a resident Transform HOL store.

(: hol:tcalc (-> Atom))
(: __cetta_lib_hol_tcalc (-> Atom Atom))
(= (hol:tcalc)
   (function (chain (eval (__cetta_lib_hol_tcalc sealed)) $result (return $result))))

(: hol:view (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_view (-> Atom Atom Atom))
(= (hol:view $origin $presentation)
   (function (chain (eval (__cetta_lib_hol_view $origin $presentation)) $result (return $result))))

(: hol:graph-tyvar (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-tyvar (-> Atom Atom Atom))
(= (hol:graph-tyvar $origin $name)
   (function (chain (eval (__cetta_lib_hol_graph-tyvar $origin $name)) $result (return $result))))

(: hol:graph-type (-> %Undefined% %Undefined% Atom Atom))
(: __cetta_lib_hol_graph-type (-> Atom Atom Atom Atom))
(= (hol:graph-type $origin $name $types)
   (function (chain (eval (__cetta_lib_hol_graph-type $origin $name $types)) $result (return $result))))

(: hol:graph-var (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-var (-> Atom Atom Atom Atom))
(= (hol:graph-var $origin $name $type)
   (function (chain (eval (__cetta_lib_hol_graph-var $origin $name $type)) $result (return $result))))

(: hol:graph-const (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-const (-> Atom Atom Atom Atom))
(= (hol:graph-const $origin $name $type)
   (function (chain (eval (__cetta_lib_hol_graph-const $origin $name $type)) $result (return $result))))

(: hol:graph-eq (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-eq (-> Atom Atom Atom Atom))
(= (hol:graph-eq $origin $left $right)
   (function (chain (eval (__cetta_lib_hol_graph-eq $origin $left $right)) $result (return $result))))

(: hol:graph-app (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-app (-> Atom Atom Atom Atom))
(= (hol:graph-app $origin $function $argument)
   (function (chain (eval (__cetta_lib_hol_graph-app $origin $function $argument)) $result (return $result))))

(: hol:graph-lam (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-lam (-> Atom Atom Atom Atom))
(= (hol:graph-lam $origin $variable $body)
   (function (chain (eval (__cetta_lib_hol_graph-lam $origin $variable $body)) $result (return $result))))

(: hol:infer (-> %Undefined% %Undefined% Atom Atom))
(: __cetta_lib_hol_infer (-> Atom Atom Atom Atom))
(= (hol:infer $view $rule $operands)
   (function (chain (eval (__cetta_lib_hol_infer $view $rule $operands)) $result (return $result))))

(: hol:graph-concl (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-concl (-> Atom Atom))
(= (hol:graph-concl $theorem)
   (function (chain (eval (__cetta_lib_hol_graph-concl $theorem)) $result (return $result))))

(: hol:graph-hyps (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-hyps (-> Atom Atom))
(= (hol:graph-hyps $theorem)
   (function (chain (eval (__cetta_lib_hol_graph-hyps $theorem)) $result (return $result))))
(: hol:support (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-support (-> Atom Atom))
(= (hol:support $theorem)
   (function (chain (eval (__cetta_lib_hol_graph-support $theorem)) $result (return $result))))

(: hol:graph-id (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-id (-> Atom Atom))
(= (hol:graph-id $value)
   (function (chain (eval (__cetta_lib_hol_graph-id $value)) $result (return $result))))

(: hol:graph-same (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-same (-> Atom Atom Atom))
(= (hol:graph-same $left $right)
   (function (chain (eval (__cetta_lib_hol_graph-same $left $right)) $result (return $result))))

(: hol:collect (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-collect (-> Atom Atom))
(= (hol:collect $origin)
   (function (chain (eval (__cetta_lib_hol_graph-collect $origin)) $result (return $result))))

(: hol:graph-stats (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-stats (-> Atom Atom))
(= (hol:graph-stats $origin)
   (function (chain (eval (__cetta_lib_hol_graph-stats $origin)) $result (return $result))))
(: hol:graph-physical-stats (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-physical-stats (-> Atom Atom))
(= (hol:graph-physical-stats $origin)
   (function (chain (eval (__cetta_lib_hol_graph-physical-stats $origin)) $result (return $result))))

(: hol:graph-ports (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-ports (-> Atom Atom))
(= (hol:graph-ports $theorem)
   (function (chain (eval (__cetta_lib_hol_graph-ports $theorem)) $result (return $result))))

(: hol:graph-dest-eq (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-dest-eq (-> Atom Atom))
(= (hol:graph-dest-eq $term)
   (function (chain (eval (__cetta_lib_hol_graph-dest-eq $term)) $result (return $result))))

(: hol:graph-dest-lam (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-dest-lam (-> Atom Atom))
(= (hol:graph-dest-lam $term)
   (function (chain (eval (__cetta_lib_hol_graph-dest-lam $term)) $result (return $result))))

(: hol:graph-dest-app (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-dest-app (-> Atom Atom))
(= (hol:graph-dest-app $term)
   (function (chain (eval (__cetta_lib_hol_graph-dest-app $term)) $result (return $result))))

(: hol:graph-type-of (-> %Undefined% Atom))
(: __cetta_lib_hol_graph-type-of (-> Atom Atom))
(= (hol:graph-type-of $term)
   (function (chain (eval (__cetta_lib_hol_graph-type-of $term)) $result (return $result))))

(: hol:graph-aconv (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-aconv (-> Atom Atom Atom Atom))
(= (hol:graph-aconv $origin $left $right)
   (function (chain (eval (__cetta_lib_hol_graph-aconv $origin $left $right)) $result (return $result))))

(: hol:tcalc (-> %Undefined% Atom))
(= (hol:tcalc $policy)
   (function (chain (eval (__cetta_lib_hol_tcalc $policy)) $result (return $result))))

(: hol:graph-new-type (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-new-type (-> Atom Atom Atom Atom))
(= (hol:graph-new-type $origin $name $arity)
   (function (chain (eval (__cetta_lib_hol_graph-new-type $origin $name $arity)) $result (return $result))))

(: hol:graph-new-const (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-new-const (-> Atom Atom Atom Atom))
(= (hol:graph-new-const $origin $name $type)
   (function (chain (eval (__cetta_lib_hol_graph-new-const $origin $name $type)) $result (return $result))))

(: hol:graph-type-arity (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-type-arity (-> Atom Atom Atom))
(= (hol:graph-type-arity $origin $name)
   (function (chain (eval (__cetta_lib_hol_graph-type-arity $origin $name)) $result (return $result))))

(: hol:graph-const-type (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-const-type (-> Atom Atom Atom))
(= (hol:graph-const-type $origin $name)
   (function (chain (eval (__cetta_lib_hol_graph-const-type $origin $name)) $result (return $result))))

(: hol:graph-define (-> %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-define (-> Atom Atom Atom))
(= (hol:graph-define $origin $equation)
   (function (chain (eval (__cetta_lib_hol_graph-define $origin $equation)) $result (return $result))))

(: hol:graph-axiom (-> %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-axiom (-> Atom Atom Atom Atom))
(= (hol:graph-axiom $origin $name $proposition)
   (function (chain (eval (__cetta_lib_hol_graph-axiom $origin $name $proposition)) $result (return $result))))

(: hol:graph-typedef (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: __cetta_lib_hol_graph-typedef (-> Atom Atom Atom Atom Atom Atom))
(= (hol:graph-typedef $origin $type-name $abs-name $rep-name $witness)
   (function (chain (eval (__cetta_lib_hol_graph-typedef $origin $type-name $abs-name $rep-name $witness)) $result (return $result))))
