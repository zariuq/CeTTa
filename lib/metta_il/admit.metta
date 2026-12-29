; MeTTa-IL (= GSLT-IL) Fail-Closed MAM Regional Admission
; Classifies preserved authored structure into R0..R7 or Refused, enforcing all
; Lean-proved soundness guards (MeTTaILCore.diagnoseMeTTaIL):
;   1. Quotation-vs-Execution Sealing Guard (@ / * never stripped on LHS or in
;      expressions, including let-aliased sealed quotes; unary-only * / mil:drop)
;   2. prune_not_additive Guard (direct AND transitive indirect mil:alt behind
;      mil:call / multi-clause query requires selective_sum certification)
;   3. Negative-Observation Sealing & Stratification Guard (clauses + rewrites +
;      equations, str/sym-normalized rel-matches?, open-world unsealed refusal)
;   4. Cancelling Ring & R5 Proof-DAG Conflict Guard (refuses Z/Int/Signed/Ring
;      with monotone/R2/R5, and idempotent readouts or destructive take inside R5)
;   5. Strict Anti-Prolog Policy & R7 Opt-In Guard (structural safety guards run
;      BEFORE R7 opt-in; R7 is never auto-selected)
;   6. Static Linear Conflict in `all` Guard & Non-Miller HO Pattern Diagnostic

!(import! &self "core.metta")

; =============================================================================
; Guard 1: Quotation-vs-Execution Sealing Analysis (4-Case Control + LHS + Alias)
; =============================================================================

; Atom-typed raw helpers used ONLY by mil:quote-shape so (* $k) never triggers HE arity error
(: mil-admit:raw-is-quote-expr? (-> Atom Bool))
(= (mil-admit:raw-is-quote-expr? $e)
   (if (not (== (get-metatype $e) Expression)) False
       (if (=alpha $e ()) False
           (let ($h $args) (decons-atom $e)
             (if (== (get-metatype $h) Variable) False
                 (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote))
                     (== (size-atom $args) 1)
                     False))))))

(: mil-admit:raw-is-drop-expr? (-> Atom Bool))
(= (mil-admit:raw-is-drop-expr? $e)
   (if (not (== (get-metatype $e) Expression)) False
       (if (=alpha $e ()) False
           (let ($h $args) (decons-atom $e)
             (if (== (get-metatype $h) Variable) False
                 (if (or (mil-core:atom-eq $h *) (mil-core:atom-eq $h mil:drop))
                     (== (size-atom $args) 1)
                     False))))))

(: mil-admit:raw-unary-payload (-> Atom %Undefined%))
(= (mil-admit:raw-unary-payload $e)
   (if (not (== (get-metatype $e) Expression)) $e
       (if (=alpha $e ()) $e
           (let ($_h $args) (decons-atom $e)
             (if (=alpha $args ()) () (car-atom $args))))))

; Strict %Undefined% public helpers (support nested calls like (mil:unary-payload (mil:unary-payload $s4))!)
(: mil:is-quote-expr? (-> %Undefined% Bool))
(= (mil:is-quote-expr? $e) (mil-admit:raw-is-quote-expr? $e))

; Strictly unary (* $p) or (mil:drop $p) — binary multiplication (* 3 4) is PlainValue!
(: mil:is-drop-expr? (-> %Undefined% Bool))
(= (mil:is-drop-expr? $e) (mil-admit:raw-is-drop-expr? $e))

(: mil:unary-payload (-> %Undefined% %Undefined%))
(= (mil:unary-payload $e) (mil-admit:raw-unary-payload $e))

(: mil:quote-shape (-> Atom %Undefined%))
(= (mil:quote-shape $expr)
   (if (== (get-metatype $expr) Variable)
       (MilQuoteShapeV1 PlainValue $expr)
       (if (mil-admit:raw-is-quote-expr? $expr)
           (let $pl (mil-admit:raw-unary-payload $expr)
             (MilQuoteShapeV1 SealedQuote $pl))
           (if (mil-admit:raw-is-drop-expr? $expr)
               (let $inner (mil-admit:raw-unary-payload $expr)
                 (if (if (not (== (get-metatype $inner) Variable)) (mil-admit:raw-is-quote-expr? $inner) False)
                     (let $ipl (mil-admit:raw-unary-payload $inner)
                       (MilQuoteShapeV1 DropOfSealedQuote $ipl))
                     (MilQuoteShapeV1 DropExec $inner)))
               (MilQuoteShapeV1 PlainValue $expr)))))

; Check if a pattern/LHS contains @ or mil:quote (stripping sealed quotation on match!)
(: mil-admit:contains-quote? (-> %Undefined% Bool))
(= (mil-admit:contains-quote? $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) False
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:list-contains-quote? $args)
             (if (mil-core:is-nonempty-expr $h)
                 (if (mil-admit:contains-quote? $h) True (mil-admit:list-contains-quote? $args))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False)
                     True
                     (mil-admit:list-contains-quote? $args)))))))

(: mil-admit:list-contains-quote? (-> %Undefined% Bool))
(= (mil-admit:list-contains-quote? $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-admit:contains-quote? $h) True (mil-admit:list-contains-quote? $t)))))

; Check stage/route rule list for LHS quote stripping (= (@ $x) $x)
(: mil-admit:stage-rules-quote-violation (-> %Undefined% %Undefined%))
(= (mil-admit:stage-rules-quote-violation $rules)
   (if (not (mil-core:is-nonempty-expr $rules)) Ok
       (let ($r $rest) (decons-atom $rules)
         (if (mil-core:has-head $r =)
             (let* (($rargs (mil-core:cdr $r))
                    ($lhs (mil-core:tuple-nth 0 $rargs)))
               (if (mil-admit:contains-quote? $lhs)
                   (Refused (QuotationSealingViolation $r "stage/route rule LHS cannot strip sealed quotation"))
                   (let $rhs-v (mil-admit:quote-violation-in (mil-core:tuple-nth 1 $rargs) ())
                     (if (mil-core:atom-eq $rhs-v Ok) (mil-admit:stage-rules-quote-violation $rest) $rhs-v))))
             (mil-admit:stage-rules-quote-violation $rest)))))

(: mil-admit:unwrap-qvar (-> %Undefined% %Undefined%))
(= (mil-admit:unwrap-qvar $t)
   (if (mil-core:has-head $t mil:var)
       (mil-core:tuple-nth 0 (mil-core:cdr $t))
       $t))

(: mil-admit:qvar-member? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:qvar-member? $t $qvars)
   (if (not (mil-core:is-nonempty-expr $qvars)) False
       (let $u (mil-admit:unwrap-qvar $t)
         (if (mil-core:tuple-member $t $qvars) True (mil-core:tuple-member $u $qvars)))))

(: mil-admit:drop-qvar (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:drop-qvar $v $qvars)
   (if (not (mil-core:is-nonempty-expr $qvars)) ()
       (let* ((($h $t) (decons-atom $qvars))
              ($more (mil-admit:drop-qvar $v $t)))
         (if (or (mil-core:atom-eq $h $v)
                 (mil-core:atom-eq (mil-admit:unwrap-qvar $h) $v))
             $more
             (mil-core:cons $h $more)))))

(: mil-admit:is-quoted-rhs? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:is-quoted-rhs? $rhs $qvars)
   (if (mil-core:is-var? $rhs)
       (mil-core:tuple-member $rhs $qvars)
       (if (mil:is-quote-expr? $rhs)
           True
           (mil-admit:qvar-member? $rhs $qvars))))

(: mil-admit:quote-violation-list (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:quote-violation-list $xs $qvars)
   (if (not (mil-core:is-nonempty-expr $xs)) Ok
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-admit:quote-violation-in $h $qvars)
           (if (mil-core:tag-eq $r Ok) (mil-admit:quote-violation-list $t $qvars) $r)))))

(: mil-admit:quote-violation-in (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:quote-violation-in $expr $qvars)
   (if (not (mil-core:is-nonempty-expr $expr)) Ok
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:quote-violation-list $args $qvars)
             (if (mil-core:is-nonempty-expr $h)
                 (let $r (mil-admit:quote-violation-in $h $qvars)
                   (if (mil-core:tag-eq $r Ok) (mil-admit:quote-violation-list $args $qvars) $r))
                 (if (if (or (mil-core:tag-eq $h @) (mil-core:tag-eq $h mil:quote)) (== (mil-core:size $args) 1) False)
                     ; Strictly sealed: never descend into unary quoted code as executable IR!
                     Ok
                     (if (mil-core:tag-eq $h mil:unsafe-strip-quote)
                         (Refused (QuotationSealingViolation $expr "stripping quotation is forbidden"))
                         (if (mil-core:tag-eq $h mil:rewrite)
                             (let $lhs (mil-core:tuple-nth 3 $args)
                               (if (mil-admit:contains-quote? $lhs)
                                   (Refused (QuotationSealingViolation $expr "rewrite LHS cannot pattern-match or strip sealed quotation"))
                                   (mil-admit:quote-violation-list $args $qvars)))
                             (if (mil-core:tag-eq $h mil:stage)
                                 (mil-admit:stage-rules-quote-violation (mil-core:tuple-nth 1 $args))
                                 (if (mil-core:tag-eq $h mil:route)
                                     (mil-admit:stage-rules-quote-violation (mil-core:tuple-nth 3 $args))
                                     (if (mil-core:tag-eq $h mil:let)
                                         (let* (($mode (mil-core:tuple-nth 0 $args))
                                                ($pat (mil-core:tuple-nth 1 $args))
                                                ($rhs (mil-core:tuple-nth 2 $args))
                                                ($body (mil-core:tuple-nth 3 $args))
                                                ($rv (mil-admit:quote-violation-in $rhs $qvars)))
                                           (if (not (mil-core:tag-eq $rv Ok))
                                               $rv
                                               (let* (($pname (mil-admit:unwrap-qvar $pat))
                                                      ($qvars2 (if (mil-admit:is-quoted-rhs? $rhs $qvars)
                                                                   (mil-core:cons $pname $qvars)
                                                                   (if (mil-core:tag-eq $mode lexical)
                                                                       (mil-admit:drop-qvar $pname $qvars)
                                                                       $qvars))))
                                                 (mil-admit:quote-violation-in $body $qvars2))))
                                         (if (mil-core:tag-eq $h mil:call)
                                             (let $target (mil-core:tuple-nth 0 $args)
                                               (if (if (not (mil-core:is-var? $target))
                                                       (if (mil:is-quote-expr? $target)
                                                           True
                                                           (mil-admit:qvar-member? $target $qvars))
                                                       (mil-core:tuple-member $target $qvars))
                                                   (Refused (QuotationSealingViolation $expr "cannot execute sealed quote without explicit drop"))
                                                   (mil-admit:quote-violation-list $args $qvars)))
                                             (mil-admit:quote-violation-list $args $qvars)))))))))))))

(: mil-admit:quote-violation (-> %Undefined% %Undefined%))
(= (mil-admit:quote-violation $expr) (mil-admit:quote-violation-in $expr ()))

; =============================================================================
; Guard 2: prune_not_additive (Direct + Transitive Indirect mil:alt Behind Calls)
; =============================================================================

(: mil-admit:is-nonadditive-selector? (-> %Undefined% Bool))
(= (mil-admit:is-nonadditive-selector? $op)
   (if (mil-core:is-var? $op) False
       (mil-core:tuple-member $op (threshold argmax argmin sample topk normalize born))))

(: mil-admit:is-selective-semiring? (-> %Undefined% Bool))
(= (mil-admit:is-selective-semiring? $sr)
   (if (mil-core:is-var? $sr) False
       (if (mil-core:tuple-member $sr (Bool Crisp TropicalMax TropicalMin SelectiveMax SelectiveMin))
           True
           (if (mil-core:has-head $sr certified)
               (let ($_h $args) (decons-atom $sr)
                 (if (mil-core:is-nonempty-expr $args)
                     (mil-core:atom-eq (mil-core:car $args) selective_sum)
                     False))
               False))))

(: mil-admit:contains-alt-in? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:contains-alt-in? $expr $alt-fns)
   (if (not (mil-core:is-nonempty-expr $expr)) False
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:list-contains-alt-in? $args $alt-fns)
             (if (mil-core:is-nonempty-expr $h)
                 (if (mil-admit:contains-alt-in? $h $alt-fns) True (mil-admit:list-contains-alt-in? $args $alt-fns))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) False
                     (if (or (mil-core:atom-eq $h mil:alt) (mil-core:atom-eq $h |)) True
                         (if (mil-core:atom-eq $h mil:call)
                             (if (mil-core:tuple-member (mil-core:tuple-nth 0 $args) $alt-fns)
                                 True
                                 (mil-admit:list-contains-alt-in? $args $alt-fns))
                             (if (mil-core:atom-eq $h mil:query)
                                 (if (mil-admit:rel-member? (mil-core:tuple-nth 0 $args) $alt-fns)
                                     True
                                     (mil-admit:list-contains-alt-in? $args $alt-fns))
                                 (mil-admit:list-contains-alt-in? $args $alt-fns))))))))))

(: mil-admit:list-contains-alt-in? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:list-contains-alt-in? $xs $alt-fns)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-admit:contains-alt-in? $h $alt-fns) True (mil-admit:list-contains-alt-in? $t $alt-fns)))))

(: mil-admit:contains-alt? (-> %Undefined% Bool))
(= (mil-admit:contains-alt? $expr) (mil-admit:contains-alt-in? $expr ()))

; Compute transitive closure of mil:fn names whose bodies reach mil:alt / |
(: mil-admit:grow-alt-fns-step (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:grow-alt-fns-step $ir $known)
   (if (not (mil-core:is-nonempty-expr $ir)) ()
       (let ($it $rest) (decons-atom $ir)
         (let $more (mil-admit:grow-alt-fns-step $rest $known)
           (if (mil-core:has-head $it mil:fn)
               (let* (($fargs (mil-core:cdr $it))
                      ($fn-name (mil-core:tuple-nth 0 $fargs))
                      ($fn-body (mil-core:tuple-nth 2 $fargs)))
                 (if (mil-core:tuple-member $fn-name $known)
                     $more
                     (if (mil-admit:contains-alt-in? $fn-body $known)
                         (mil-core:cons $fn-name $more)
                         $more)))
               $more)))))

(: mil-admit:compute-alt-fns (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:compute-alt-fns $ir $known)
   (let $added (mil-admit:grow-alt-fns-step $ir $known)
     (if (not (mil-core:is-nonempty-expr $added))
         $known
         (mil-admit:compute-alt-fns $ir (mil-core:tuple-append $known $added)))))

(: mil-admit:prune-check-list (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:prune-check-list $sr $xs $alt-fns)
   (if (not (mil-core:is-nonempty-expr $xs)) Ok
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-admit:prune-check-in $sr $h $alt-fns)
           (if (mil-core:atom-eq $r Ok) (mil-admit:prune-check-list $sr $t $alt-fns) $r)))))

(: mil-admit:prune-check-in (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:prune-check-in $sr $expr $alt-fns)
   (if (not (mil-core:is-nonempty-expr $expr)) Ok
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:prune-check-list $sr $args $alt-fns)
             (if (mil-core:is-nonempty-expr $h)
                 (let $r (mil-admit:prune-check-in $sr $h $alt-fns)
                   (if (mil-core:atom-eq $r Ok) (mil-admit:prune-check-list $sr $args $alt-fns) $r))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) Ok
                     (if (mil-core:atom-eq $h mil:grade)
                         (let* (($new-sr (mil-core:tuple-nth 0 $args))
                                ($body (mil-core:tuple-nth 1 $args)))
                           (mil-admit:prune-check-in $new-sr $body $alt-fns))
                         (if (mil-core:atom-eq $h mil:select)
                             (let* (($op (mil-core:tuple-nth 0 $args))
                                    ($body (mil-core:tuple-nth 2 $args)))
                               (if (mil-admit:is-nonadditive-selector? $op)
                                   (if (mil-admit:contains-alt-in? $body $alt-fns)
                                       (if (mil-admit:is-selective-semiring? $sr)
                                           (mil-admit:prune-check-in $sr $body $alt-fns)
                                           (Refused (PruneNotAdditive $op $sr "non-additive selection cannot cross bag union without selective_sum certification")))
                                       (mil-admit:prune-check-in $sr $body $alt-fns))
                                   (mil-admit:prune-check-in $sr $body $alt-fns)))
                             (mil-admit:prune-check-list $sr $args $alt-fns)))))))))

(: mil-admit:prune-check (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:prune-check $sr $expr) (mil-admit:prune-check-in $sr $expr ()))

; =============================================================================
; Guard 3: Cancelling Rings & R5 Proof-DAG Conflict Guards
; =============================================================================

(: mil-admit:is-cancelling-ring? (-> %Undefined% Bool))
(= (mil-admit:is-cancelling-ring? $sr)
   (if (mil-core:is-var? $sr) False
       (mil-core:tuple-member $sr (Z Int Signed Ring SignedInt))))

(: mil-admit:is-idempotent-readout? (-> %Undefined% Bool))
(= (mil-admit:is-idempotent-readout? $sr)
   (if (mil-core:is-var? $sr) False
       (mil-core:tuple-member $sr (Bool Crisp MaxNat TropicalMax TropicalMin MinNat SelectiveMax SelectiveMin))))

(: mil-admit:find-cancelling-ring-list (-> %Undefined% %Undefined%))
(= (mil-admit:find-cancelling-ring-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) None
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-admit:find-cancelling-ring $h)
           (if (mil-core:atom-eq $r None) (mil-admit:find-cancelling-ring-list $t) $r)))))

(: mil-admit:find-cancelling-ring (-> %Undefined% %Undefined%))
(= (mil-admit:find-cancelling-ring $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) None
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:find-cancelling-ring-list $args)
             (if (mil-core:is-nonempty-expr $h)
                 (let $r (mil-admit:find-cancelling-ring $h)
                   (if (mil-core:atom-eq $r None) (mil-admit:find-cancelling-ring-list $args) $r))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) None
                     (if (mil-core:atom-eq $h mil:grade)
                         (let $sr (mil-core:tuple-nth 0 $args)
                           (if (mil-admit:is-cancelling-ring? $sr)
                               (Some $sr)
                               (mil-admit:find-cancelling-ring (mil-core:tuple-nth 1 $args))))
                         (mil-admit:find-cancelling-ring-list $args))))))))

(: mil-admit:find-idempotent-readout-list (-> %Undefined% %Undefined%))
(= (mil-admit:find-idempotent-readout-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) None
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-admit:find-idempotent-readout $h)
           (if (mil-core:atom-eq $r None) (mil-admit:find-idempotent-readout-list $t) $r)))))

(: mil-admit:find-idempotent-readout (-> %Undefined% %Undefined%))
(= (mil-admit:find-idempotent-readout $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) None
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:find-idempotent-readout-list $args)
             (if (mil-core:is-nonempty-expr $h)
                 (let $r (mil-admit:find-idempotent-readout $h)
                   (if (mil-core:atom-eq $r None) (mil-admit:find-idempotent-readout-list $args) $r))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) None
                     (if (mil-core:atom-eq $h mil:grade)
                         (let $sr (mil-core:tuple-nth 0 $args)
                           (if (mil-admit:is-idempotent-readout? $sr)
                               (Some $sr)
                               (mil-admit:find-idempotent-readout (mil-core:tuple-nth 1 $args))))
                         (mil-admit:find-idempotent-readout-list $args))))))))

(: mil-admit:has-monotone-space? (-> %Undefined% Bool))
(= (mil-admit:has-monotone-space? $items)
   (if (not (mil-core:is-nonempty-expr $items)) False
       (let ($h $t) (decons-atom $items)
         (if (mil-core:has-head $h mil:space)
             (if (mil-core:atom-eq (mil-core:tuple-nth 1 (mil-core:cdr $h)) monotone)
                 True
                 (mil-admit:has-monotone-space? $t))
             (mil-admit:has-monotone-space? $t)))))

(: mil-admit:r5-conflict (-> %Undefined% %Undefined%))
(= (mil-admit:r5-conflict $body)
   (case (mil-admit:find-cancelling-ring $body)
     (((Some $sr)
       (Refused (ProofDAGConflict CancellingRing $sr "cancelling ring breaks R5 proof-DAG soundness")))
      ($none
       (case (mil-admit:find-idempotent-readout $body)
         (((Some $isr)
           (Refused (ProofDAGConflict IdempotentReadout $isr "idempotent readout cannot preserve R5 proof-DAG multiplicity")))
          ($none2
           (if (mil-admit:contains-any-head? (take remove-one remove-all) $body)
               (Refused (ProofDAGConflict DestructiveTake "destructive linear take conflicts with R5 proof-DAG"))
               Ok))))))))

; =============================================================================
; Guard 4: Negative-Observation Sealing & Stratification (Clauses + Rewrites + Eq)
; =============================================================================

(: mil-admit:rel-matches? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:rel-matches? $a $b)
   (if (mil-core:tag-eq $a $b) True
       (let* (($sa (if (mil-core:tag-eq (get-type $a) String) $a (repr $a)))
              ($sb (if (mil-core:tag-eq (get-type $b) String) $b (repr $b))))
         (mil-core:tag-eq $sa $sb))))

(: mil-admit:rel-member? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:rel-member? $r $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-admit:rel-matches? $r $h) True (mil-admit:rel-member? $r $t)))))

(: mil-admit:neg-targets-in (-> %Undefined% %Undefined%))
(= (mil-admit:neg-targets-in $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) ()
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:neg-targets-list $args)
             (if (mil-core:is-nonempty-expr $h)
                 (mil-core:tuple-append (mil-admit:neg-targets-in $h) (mil-admit:neg-targets-list $args))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) ()
                     (if (mil-core:atom-eq $h mil:not-query)
                         (let $r (mil-core:tuple-nth 0 $args) ($r))
                         (if (mil-core:atom-eq $h absent)
                             (let $pat (mil-core:tuple-nth 0 $args)
                               (let $rel (if (mil-core:is-nonempty-expr $pat) (mil-core:car $pat) $pat)
                                 ($rel)))
                             (mil-admit:neg-targets-list $args)))))))))

(: mil-admit:neg-targets-list (-> %Undefined% %Undefined%))
(= (mil-admit:neg-targets-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-append (mil-admit:neg-targets-in $h) (mil-admit:neg-targets-list $t)))))

(: mil-admit:pos-targets-in (-> %Undefined% %Undefined%))
(= (mil-admit:pos-targets-in $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) ()
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:pos-targets-list $args)
             (if (mil-core:is-nonempty-expr $h)
                 (mil-core:tuple-append (mil-admit:pos-targets-in $h) (mil-admit:pos-targets-list $args))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) ()
                     (if (mil-core:atom-eq $h mil:not-query) ()
                         (if (mil-core:atom-eq $h mil:query)
                             (let $r (mil-core:tuple-nth 0 $args) ($r))
                             (if (mil-core:atom-eq $h mil:check)
                                 (let $inner (mil-core:tuple-nth 0 $args)
                                   (if (mil-core:has-head $inner step)
                                       ("__step__")
                                       (if (mil-core:has-head $inner prove)
                                           (let $op (mil-core:tuple-nth 0 (mil-core:cdr $inner))
                                             (if (or (mil-core:atom-eq $op "~>") (mil-core:atom-eq $op "~>*" ))
                                                 ("__step__")
                                                 (if (mil-core:atom-eq $op "=") ("__eq__") ())))
                                           ())))
                                 (mil-admit:pos-targets-list $args))))))))))

(: mil-admit:pos-targets-list (-> %Undefined% %Undefined%))
(= (mil-admit:pos-targets-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-append (mil-admit:pos-targets-in $h) (mil-admit:pos-targets-list $t)))))

(: mil-admit:make-edges (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:make-edges $from $sign $tos $acc)
   (if (not (mil-core:is-nonempty-expr $tos)) $acc
       (let ($h $t) (decons-atom $tos)
         (let $acc1 (mil-core:cons (edge $from $h $sign) $acc)
           (mil-admit:make-edges $from $sign $t $acc1)))))

(: mil-admit:clause-head-rel (-> %Undefined% %Undefined%))
(= (mil-admit:clause-head-rel $clause)
   (if (mil-core:has-head $clause mil:clause)
       (let $conc (mil-core:tuple-nth 3 (mil-core:cdr $clause))
         (if (mil-core:is-nonempty-expr $conc)
             (if (mil-core:has-head $conc mil:query)
                 (mil-core:tuple-nth 0 (mil-core:cdr $conc))
                 (mil-core:car $conc))
             $conc))
       MilNoRel))

; Collect dependency edges from clauses, rewrites ("__step__"), AND equations ("__eq__")!
; Fast single-pass premise scanner for plain positive FO clauses eliminates double AST traversal.
(: mil-admit:fast-prems-pos-edges (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:fast-prems-pos-edges $head $ps $seen $acc)
   (if (not (mil-core:is-nonempty-expr $ps)) (Some $acc)
       (let ($p $rest) (decons-atom $ps)
         (if (not (mil-core:is-nonempty-expr $p)) None
             (let ($ph $pargs) (decons-atom $p)
               (if (mil-core:tag-eq $ph mil:query)
                   (if (mil-core:is-nonempty-expr $pargs)
                       (let ($rel $rrest) (decons-atom $pargs)
                         (if (if (mil-admit:is-plain-sym-safe? $rel)
                                 (if (mil-core:is-nonempty-expr $rrest)
                                     (mil-admit:is-plain-fo-list? (mil-core:car $rrest))
                                     False)
                                 False)
                             (if (mil-core:tuple-member $rel $seen)
                                 (mil-admit:fast-prems-pos-edges $head $rest $seen $acc)
                                 (mil-admit:fast-prems-pos-edges $head $rest (mil-core:cons $rel $seen)
                                   (mil-core:cons (edge $head $rel pos) $acc)))
                             None))
                       None)
                   (if (mil-core:tag-eq $ph mil:check)
                       (if (mil-core:is-nonempty-expr $pargs)
                           (let $inner (mil-core:car $pargs)
                             (case $inner
                               (((compare $op $s $eargs)
                                 (if (if (mil-admit:is-plain-sym-safe? $s) (mil-admit:is-plain-fo-list? $eargs) False)
                                     (mil-admit:fast-prems-pos-edges $head $rest $seen $acc)
                                     None))
                                ((prove $op $s1 $s2 $e1 $e2)
                                 (if (if (mil-admit:is-plain-sym-safe? $s1)
                                         (if (mil-admit:is-plain-sym-safe? $s2)
                                             (if (mil-admit:is-plain-fo-term? $e1) (mil-admit:is-plain-fo-term? $e2) False)
                                             False)
                                         False)
                                     (let $acc2 (if (or (mil-core:tag-eq $op "~>") (mil-core:tag-eq $op "~>*"))
                                                    (mil-core:cons (edge $head "__step__" pos) $acc)
                                                    (if (mil-core:tag-eq $op "=")
                                                        (mil-core:cons (edge $head "__eq__" pos) $acc)
                                                        $acc))
                                       (mil-admit:fast-prems-pos-edges $head $rest $seen $acc2))
                                     None))
                                ($_other None))))
                           None)
                       None)))))))

(: mil-admit:dep-edges-acc (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:dep-edges-acc $items $acc)
   (if (not (mil-core:is-nonempty-expr $items)) $acc
       (let ($it $rest) (decons-atom $items)
         (if (mil-core:has-head $it mil:clause)
             (let* (($rel (mil-admit:clause-head-rel $it))
                    ($prems (mil-core:tuple-nth 2 (mil-core:cdr $it))))
               (case (mil-admit:fast-prems-pos-edges $rel $prems () $acc)
                 (((Some $acc-fast) (mil-admit:dep-edges-acc $rest $acc-fast))
                  ($none
                   (let* (($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                          ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                          ($acc1 (mil-admit:make-edges $rel neg $negs $acc))
                          ($acc2 (mil-admit:make-edges $rel pos $poss $acc1)))
                     (mil-admit:dep-edges-acc $rest $acc2))))))
             (if (mil-core:has-head $it mil:rewrite)
                 (let* (($prems (mil-core:tuple-nth 2 (mil-core:cdr $it)))
                        ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                        ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                        ($acc1 (mil-admit:make-edges "__step__" neg $negs $acc))
                        ($acc2 (mil-admit:make-edges "__step__" pos $poss $acc1)))
                   (mil-admit:dep-edges-acc $rest $acc2))
                 (if (mil-core:has-head $it mil:equation)
                     (let* (($prems (mil-core:tuple-nth 2 (mil-core:cdr $it)))
                            ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                            ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                            ($acc1 (mil-admit:make-edges "__eq__" neg $negs $acc))
                            ($acc2 (mil-admit:make-edges "__eq__" pos $poss $acc1)))
                       (mil-admit:dep-edges-acc $rest $acc2))
                     (mil-admit:dep-edges-acc $rest $acc)))))))

(: mil-admit:dep-edges (-> %Undefined% %Undefined%))
(= (mil-admit:dep-edges $items) (mil-admit:dep-edges-acc $items ()))

; Reachability using rel-matches? / rel-member? so string "truth" and symbol truth match!
(: mil-admit:reachable? (-> %Undefined% %Undefined% %Undefined% %Undefined% Bool))
(= (mil-admit:reachable? $curr $target $edges $visited)
   (if (mil-admit:rel-matches? $curr $target) True
       (if (mil-admit:rel-member? $curr $visited) False
           (let $vis2 (mil-core:cons $curr $visited)
             (mil-admit:reachable-scan $curr $target $edges $edges $vis2)))))

(: mil-admit:reachable-scan (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Bool))
(= (mil-admit:reachable-scan $curr $target $scan $all $visited)
   (if (not (mil-core:is-nonempty-expr $scan)) False
       (let ($e $rest) (decons-atom $scan)
         (let (edge $u $v $sign) $e
           (if (mil-admit:rel-matches? $u $curr)
               (if (mil-admit:reachable? $v $target $all $visited)
                   True
                   (mil-admit:reachable-scan $curr $target $rest $all $visited))
               (mil-admit:reachable-scan $curr $target $rest $all $visited))))))

(: mil-admit:find-neg-cycle (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:find-neg-cycle $scan $all)
   (if (not (mil-core:is-nonempty-expr $scan)) None
       (let ($e $rest) (decons-atom $scan)
         (let (edge $u $v $sign) $e
           (if (mil-core:atom-eq $sign neg)
               (if (mil-admit:reachable? $v $u $all ())
                   (Some ($u $v))
                   (mil-admit:find-neg-cycle $rest $all))
               (mil-admit:find-neg-cycle $rest $all))))))

; =============================================================================
; Per-Reachable-Subgraph Dependency Analysis
; =============================================================================

(: mil-admit:outgoing-rels (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:outgoing-rels $rel $edges $seen)
   (if (not (mil-core:is-nonempty-expr $edges)) ()
       (let ($e $rest) (decons-atom $edges)
         (let (edge $u $v $sign) $e
           (if (mil-admit:rel-matches? $u $rel)
               (if (mil-admit:rel-member? $v $seen)
                   (mil-admit:outgoing-rels $rel $rest $seen)
                   (let* (($seen2 (mil-core:cons $v $seen))
                          ($more (mil-admit:outgoing-rels $rel $rest $seen2)))
                     (mil-core:cons $v $more)))
               (mil-admit:outgoing-rels $rel $rest $seen))))))

(: mil-admit:reach-bfs (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-admit:reach-bfs $queue $edges $visited)
   (if (not (mil-core:is-nonempty-expr $queue)) $visited
       (let ($cur $rest) (decons-atom $queue)
         (let* (($nexts (mil-admit:outgoing-rels $cur $edges $visited))
                ($vis2 (mil-core:tuple-append $visited $nexts))
                ($q2 (mil-core:tuple-append $rest $nexts)))
           (mil-admit:reach-bfs $q2 $edges $vis2)))))

(: mil-admit:reachable-rels (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:reachable-rels $ir $root-rel)
   (let* (($edges (mil-admit:dep-edges $ir))
          ($root (mil-admit:canonical-rel $ir $root-rel)))
     (mil-admit:reach-bfs ($root) $edges ($root))))

(: mil-admit:canonical-rel (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:canonical-rel $ir $rel)
   (if (not (mil-core:is-nonempty-expr $ir)) $rel
       (let ($it $rest) (decons-atom $ir)
         (if (mil-core:has-head $it mil:judgment)
             (let $jn (mil-core:tuple-nth 0 (mil-core:cdr $it))
               (if (mil-admit:rel-matches? $jn $rel) $jn (mil-admit:canonical-rel $rest $rel)))
             (mil-admit:canonical-rel $rest $rel)))))

(: mil-admit:subgraph-items (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:subgraph-items $ir $rels)
   (if (not (mil-core:is-nonempty-expr $ir)) ()
       (let ($it $rest) (decons-atom $ir)
         (let $more (mil-admit:subgraph-items $rest $rels)
           (if (mil-core:has-head $it mil:judgment)
               (if (mil-admit:rel-member? (mil-core:tuple-nth 0 (mil-core:cdr $it)) $rels)
                   (mil-core:cons $it $more) $more)
               (if (mil-core:has-head $it mil:clause)
                   (if (mil-admit:rel-member? (mil-admit:clause-head-rel $it) $rels)
                       (mil-core:cons $it $more) $more)
                   $more))))))

(: mil-admit:subgraph-edges (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:subgraph-edges $edges $rels)
   (if (not (mil-core:is-nonempty-expr $edges)) ()
       (let ($e $rest) (decons-atom $edges)
         (let (edge $u $v $sign) $e
           (if (mil-admit:rel-member? $u $rels)
               (let $more (mil-admit:subgraph-edges $rest $rels)
                 (mil-core:cons $e $more))
               (mil-admit:subgraph-edges $rest $rels))))))

(: mil-admit:subgraph-has-cycle? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:subgraph-has-cycle? $scan $all)
   (if (not (mil-core:is-nonempty-expr $scan)) False
       (let ($e $rest) (decons-atom $scan)
         (let (edge $u $v $sign) $e
           (if (mil-admit:reachable? $v $u $all ())
               True
               (mil-admit:subgraph-has-cycle? $rest $all))))))

; =============================================================================
; Guard 6b: Non-Miller Higher-Order Pattern Diagnostic (?M[Const] on LHS)
; =============================================================================

(: mil-admit:all-distinct-bvars? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:all-distinct-bvars? $args $seen)
   (if (not (mil-core:is-nonempty-expr $args)) True
       (let ($a $rest) (decons-atom $args)
         (if (mil-core:has-head $a mil:bvar)
             (if (mil-core:tuple-member $a $seen)
                 False
                 (let $seen2 (mil-core:cons $a $seen)
                   (mil-admit:all-distinct-bvars? $rest $seen2)))
             False))))

(: mil-admit:has-non-miller-pat-list? (-> %Undefined% Bool))
(= (mil-admit:has-non-miller-pat-list? $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-admit:has-non-miller-pat? $h) True (mil-admit:has-non-miller-pat-list? $t)))))

(: mil-admit:has-non-miller-pat? (-> %Undefined% Bool))
(= (mil-admit:has-non-miller-pat? $pat)
   (if (not (mil-core:is-nonempty-expr $pat)) False
       (if (mil-core:has-head $pat mil:app)
           (let* (($pargs (mil-core:cdr $pat))
                  ($lbl (mil-core:tuple-nth 0 $pargs))
                  ($aargs (mil-core:tuple-nth 1 $pargs)))
             (if (mil-core:atom-eq $lbl invoke)
                 (if (mil-core:is-nonempty-expr $aargs)
                     (let ($head $inv-args) (decons-atom $aargs)
                       (if (not (mil-admit:all-distinct-bvars? $inv-args ()))
                           True
                           (mil-admit:has-non-miller-pat-list? $aargs)))
                     False)
                 (mil-admit:has-non-miller-pat-list? $aargs)))
           (let ($h $t) (decons-atom $pat)
             (if (if (not (mil-core:is-var? $h))
                     (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $t) 1) False)
                     False)
                 False
                 (if (mil-admit:has-non-miller-pat? $h) True (mil-admit:has-non-miller-pat-list? $t)))))))

(: mil-admit:item-non-miller? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:item-non-miller? $kind $item)
   (if (mil-core:atom-eq $kind mil:rewrite)
       (mil-admit:has-non-miller-pat? (mil-core:tuple-nth 3 (mil-core:cdr $item)))
       (if (mil-core:atom-eq $kind mil:clause)
           (let $conc (mil-core:tuple-nth 3 (mil-core:cdr $item))
             (if (mil-core:has-head $conc mil:query)
                 (let $qargs (mil-core:tuple-nth 1 (mil-core:cdr $conc))
                   (if (mil-core:is-nonempty-expr $qargs)
                       (mil-admit:has-non-miller-pat? (mil-core:car $qargs))
                       False))
                 False))
           False)))

; =============================================================================
; Structural Feature Detectors & Open-World Sealing Extraction
; =============================================================================

(: mil-admit:contains-any-head? (-> Atom %Undefined% Bool))
(= (mil-admit:contains-any-head? $heads $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) False
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:list-contains-any-head? $heads $args)
             (if (mil-core:is-nonempty-expr $h)
                 (if (mil-admit:contains-any-head? $heads $h) True
                     (mil-admit:list-contains-any-head? $heads $args))
                 (if (mil-core:head-in-atom-list? $h $heads) True
                     (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) False
                         (mil-admit:list-contains-any-head? $heads $args))))))))

(: mil-admit:list-contains-any-head? (-> Atom %Undefined% Bool))
(= (mil-admit:list-contains-any-head? $heads $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-admit:contains-any-head? $heads $h) True
             (mil-admit:list-contains-any-head? $heads $t)))))

(: mil-admit:has-ho-or-quote? (-> %Undefined% Bool))
(= (mil-admit:has-ho-or-quote? $expr)
   (mil-admit:contains-any-head? (mil:bind mil:subst mil:fresh mil:quote mil:drop mil:alpha-eq mil:with-evidence @ * pabs pmulti) $expr))

(: mil-admit:has-space-reaction? (-> %Undefined% Bool))
(= (mil-admit:has-space-reaction? $expr)
   (mil-admit:contains-any-head? (mil:transform mil:await mil:whenever take remove-all remove-one) $expr))

(: mil-admit:has-negation? (-> %Undefined% Bool))
(= (mil-admit:has-negation? $expr)
   (mil-admit:contains-any-head? (mil:not-query absent) $expr))

(: mil-admit:has-foreign-unopt? (-> %Undefined% Bool))
(= (mil-admit:has-foreign-unopt? $expr)
   (mil-admit:contains-any-head? (foreign py-call callPredicate mil:foreign) $expr))

(: mil-admit:has-par? (-> %Undefined% Bool))
(= (mil-admit:has-par? $expr)
   (mil-admit:contains-any-head? (mil:par) $expr))

(: mil-admit:has-choice-or-rel? (-> %Undefined% Bool))
(= (mil-admit:has-choice-or-rel? $expr)
   (mil-admit:contains-any-head? (mil:alt mil:query mil:tell mil:check mil:grade mil:select mil:demand) $expr))

(: mil-admit:has-mutation? (-> %Undefined% Bool))
(= (mil-admit:has-mutation? $expr)
   (mil-admit:contains-any-head? (mil:transform mil:revise take add-atom remove-atom change-state!) $expr))

(: mil-admit:is-open-world? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:is-open-world? $meta $ir)
   (let $flags (mil:meta-flags $meta)
     (if (mil-core:tuple-member open-world $flags) True
         (if (mil-core:tuple-member extensible $flags) True
             (mil-admit:contains-any-head? (mil:revise) $ir)))))

; Extract explicit sealing from meta flags: sealed-negation (all) or (sealed ($r1 ...))
(: mil-admit:sealed-spec (-> %Undefined% %Undefined%))
(= (mil-admit:sealed-spec $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) (SealedList ())
       (let ($h $t) (decons-atom $flags)
         (if (mil-core:atom-eq $h sealed-negation)
             SealedAll
             (if (mil-core:has-head $h sealed)
                 (let $rs (mil-core:tuple-nth 0 (mil-core:cdr $h))
                   (case (mil-admit:sealed-spec $t)
                     ((SealedAll SealedAll)
                      ((SealedList $more) (let $all (mil-core:tuple-append $rs $more) (SealedList $all))))))
                 (mil-admit:sealed-spec $t))))))

(: mil-admit:all-negs-sealed? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:all-negs-sealed? $negs $spec)
   (case $spec
     ((SealedAll True)
      ((SealedList $srels) (mil-admit:all-rels-in? $negs $srels)))))

(: mil-admit:all-rels-in? (-> %Undefined% %Undefined% Bool))
(= (mil-admit:all-rels-in? $rs $allowed)
   (if (not (mil-core:is-nonempty-expr $rs)) True
       (let ($h $t) (decons-atom $rs)
         (if (mil-admit:rel-member? $h $allowed)
             (mil-admit:all-rels-in? $t $allowed)
             False))))

; =============================================================================
; Region Ordering & Per-Item Classification (Fast-Pathed for mil:sort/ctor!)
; =============================================================================

(: mil-admit:region-rank (-> %Undefined% Number))
(= (mil-admit:region-rank R0) 0)
(= (mil-admit:region-rank R1) 1)
(= (mil-admit:region-rank R2) 2)
(= (mil-admit:region-rank R3) 3)
(= (mil-admit:region-rank R4) 4)
(= (mil-admit:region-rank R5) 5)
(= (mil-admit:region-rank R6) 6)
(= (mil-admit:region-rank R7) 7)
(= (mil-admit:region-rank Refused) 99)

(: mil-admit:max-region (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:max-region $a $b)
   (if (>= (mil-admit:region-rank $a) (mil-admit:region-rank $b)) $a $b))

(: mil-admit:validate-let-modes (-> %Undefined% %Undefined%))
(= (mil-admit:validate-let-modes $expr)
   (if (not (mil-core:is-nonempty-expr $expr)) Ok
       (let ($h $args) (decons-atom $expr)
         (if (mil-core:is-var? $h)
             (mil-admit:validate-let-modes-list $args)
             (if (mil-core:is-nonempty-expr $h)
                 (let $r (mil-admit:validate-let-modes $h)
                   (if (mil-core:atom-eq $r Ok) (mil-admit:validate-let-modes-list $args) $r))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) Ok
                     (if (mil-core:atom-eq $h mil:let)
                         (let $m (mil-core:tuple-nth 0 $args)
                           (if (mil:valid-let-mode? $m)
                               (mil-admit:validate-let-modes-list (mil-core:cdr $args))
                               (Refused (InvalidLetMode $m "mil:let requires explicit mode: unify or lexical"))))
                         (mil-admit:validate-let-modes-list $args))))))))

(: mil-admit:validate-let-modes-list (-> %Undefined% %Undefined%))
(= (mil-admit:validate-let-modes-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) Ok
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-admit:validate-let-modes $h)
           (if (mil-core:atom-eq $r Ok) (mil-admit:validate-let-modes-list $t) $r)))))

(: mil-admit:in-neg-cycle? (-> %Undefined% %Undefined% %Undefined% Bool))
(= (mil-admit:in-neg-cycle? $kind $item $neg-cycle)
   (if (not (mil-core:has-head $neg-cycle Some))
       False
       (let $cyc (mil:unary-payload $neg-cycle)
         (if (mil-core:atom-eq $kind mil:clause)
             (mil-admit:rel-member? (mil-admit:clause-head-rel $item) $cyc)
             (if (mil-core:atom-eq $kind mil:rewrite)
                 (mil-admit:rel-member? "__step__" $cyc)
                 (if (mil-core:atom-eq $kind mil:equation)
                     (mil-admit:rel-member? "__eq__" $cyc)
                     False))))))

; Single-pass pure verifier for plain positive FO Horn clauses!
; Returns True ONLY when the clause is guaranteed to pass all 12 admission guards.
(= (mil-admit:is-plain-sym-safe? $a)
   (if (mil-core:is-expr? $a)
       False
       (case $a
         ((Z False) (Int False) (Signed False) (Ring False)
          (foreign False) (callPredicate False) (py-call False) (py-atom False)
          (@ False) (mil:quote False) (mil:unsafe-strip-quote False)
          (mil:bind False) (mil:subst False) (mil:fresh False) (mil:mvar False)
          (mil:let False) (mil:par False) (mil:select False) (mil:grade False)
          (mil:revise False) (all False) (take False)
          ($_ok True)))))

(= (mil-admit:is-plain-fo-term? $t)
   (if (mil-core:is-expr? $t)
       (if (mil-core:tag-eq $t ()) True
           (let ($h $args) (decons-atom $t)
             (if (mil-core:tag-eq $h mil:var)
                 (if (mil-core:tag-eq $args ()) False
                     (mil-admit:is-plain-sym-safe? (mil-core:car $args)))
                 (if (mil-core:tag-eq $h mil:app)
                     (if (mil-core:tag-eq $args ()) False
                         (let ($lbl $rest) (decons-atom $args)
                           (if (mil-admit:is-plain-sym-safe? $lbl)
                               (if (mil-core:tag-eq $rest ()) True
                                   (mil-admit:is-plain-fo-list? (mil-core:car $rest)))
                               False)))
                     False))))
       (mil-admit:is-plain-sym-safe? $t)))

(= (mil-admit:is-plain-fo-list? $xs)
   (if (mil-core:tag-eq $xs ()) True
       (if (mil-core:is-expr? $xs)
           (let ($h $t) (decons-atom $xs)
             (if (mil-admit:is-plain-fo-term? $h)
                 (mil-admit:is-plain-fo-list? $t)
                 False))
           False)))

(= (mil-admit:is-plain-prem? $p)
   (if (mil-core:is-nonempty-expr $p)
       (let ($h $args) (decons-atom $p)
         (if (mil-core:tag-eq $h mil:query)
             (if (mil-core:is-nonempty-expr $args)
                 (let ($rel $rest) (decons-atom $args)
                   (if (mil-admit:is-plain-sym-safe? $rel)
                       (if (mil-core:is-nonempty-expr $rest)
                           (mil-admit:is-plain-fo-list? (mil-core:car $rest))
                           False)
                       False))
                 False)
             (if (mil-core:tag-eq $h mil:check)
                 (if (mil-core:is-nonempty-expr $args)
                     (let $inner (mil-core:car $args)
                       (case $inner
                         (((compare $op $s $eargs)
                           (if (mil-admit:is-plain-sym-safe? $s)
                               (mil-admit:is-plain-fo-list? $eargs)
                               False))
                          ((prove $op $s1 $s2 $e1 $e2)
                           (if (if (mil-admit:is-plain-sym-safe? $s1) (mil-admit:is-plain-sym-safe? $s2) False)
                               (if (mil-admit:is-plain-fo-term? $e1) (mil-admit:is-plain-fo-term? $e2) False)
                               False))
                          ($_other False))))
                     False)
                 False)))
       False))

(= (mil-admit:is-plain-prems? $ps)
   (if (mil-core:tag-eq $ps ()) True
       (if (mil-core:is-expr? $ps)
           (let ($h $t) (decons-atom $ps)
             (if (mil-admit:is-plain-prem? $h)
                 (mil-admit:is-plain-prems? $t)
                 False))
           False)))

(= (mil-admit:is-plain-pos-clause? $item)
   (case $item
     (((mil:clause $name $params $prems $conc)
       (if (mil-core:has-head $conc mil:query)
           (let* (($ca (mil-core:cdr $conc))
                  ($rel (mil-core:tuple-nth 0 $ca))
                  ($cargs (mil-core:tuple-nth 1 $ca)))
             (if (mil-admit:is-plain-sym-safe? $rel)
                 (if (mil-admit:is-plain-prems? $prems)
                     (mil-admit:is-plain-fo-list? $cargs)
                     False)
                 False))
           False))
      ($_other False))))

(= (mil-admit:edges-have-neg? $edges)
   (if (mil-core:tag-eq $edges ()) False
       (let ($e $rest) (decons-atom $edges)
         (case $e (((edge $_a $_b neg) True) ($_o (mil-admit:edges-have-neg? $rest)))))))

(= (mil-admit:ir-has-fn? $ir)
   (if (mil-core:tag-eq $ir ()) False
       (let ($it $rest) (decons-atom $ir)
         (if (mil-core:has-head $it mil:fn)
             True
             (mil-admit:ir-has-fn? $rest)))))

; Per-program admission graph cache so native_exec reuses dep-edges & open-world in O(1)!
!(bind! &mil-admit-cache (new-space))

(: mil-admit:get-cached-graph (-> %Undefined% %Undefined%))
(= (mil-admit:get-cached-graph $pid)
   (let $hits (collapse (match &mil-admit-cache (admit-graph $pid $edges $ow) (Pair $edges $ow)))
     (if (> (mil-core:size $hits) 0) (let $h0 (mil-core:car $hits) (Some $h0)) None)))

; Single-pass IR prescan: simultaneously collects dep-edges, has-neg, has-fn, has-revise,
; has-monotone-space, AND tags pre-verified plain positive FO clauses so Pass 2 avoids
; re-walking every plain clause AST!
(: mil-admit:prescan-ir (-> %Undefined% %Undefined% Bool Bool Bool Bool %Undefined% %Undefined%))
(= (mil-admit:prescan-ir $items $edges $has-neg $has-fn $has-rev $has-mono $tagged-acc)
   (if (not (mil-core:is-nonempty-expr $items))
       (let $rev-tagged (mil-core:tuple-reverse $tagged-acc)
         (PreScan $edges $has-neg $has-fn $has-rev $has-mono $rev-tagged))
       (let ($it $rest) (decons-atom $items)
         (let $k (mil:item-kind $it)
           (if (or (mil-core:tag-eq $k mil:sort)
                   (or (mil-core:tag-eq $k mil:ctor) (mil-core:tag-eq $k mil:judgment)))
               (mil-admit:prescan-ir $rest $edges $has-neg $has-fn $has-rev $has-mono
                 (mil-core:cons (RawItem $it) $tagged-acc))
               (if (mil-core:tag-eq $k mil:clause)
                   (case $it
                     (((mil:clause $cname $params $prems $conc)
                       (if (mil-core:has-head $conc mil:query)
                           (let* (($ca (mil-core:cdr $conc))
                                  ($rel (mil-core:tuple-nth 0 $ca))
                                  ($cargs (mil-core:tuple-nth 1 $ca)))
                             (if (if (mil-admit:is-plain-sym-safe? $rel) (mil-admit:is-plain-fo-list? $cargs) False)
                                 (case (mil-admit:fast-prems-pos-edges $rel $prems () $edges)
                                   (((Some $edges2)
                                     (mil-admit:prescan-ir $rest $edges2 $has-neg $has-fn $has-rev $has-mono
                                       (mil-core:cons (PlainPosClause $cname $rel $it) $tagged-acc)))
                                    ($none
                                     (let* (($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                                            ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                                            ($edges1 (mil-admit:make-edges $rel neg $negs $edges))
                                            ($edges2 (mil-admit:make-edges $rel pos $poss $edges1))
                                            ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                                            ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                                       (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                                         (mil-core:cons (RawItem $it) $tagged-acc))))))
                                 (let* (($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                                        ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                                        ($edges1 (mil-admit:make-edges $rel neg $negs $edges))
                                        ($edges2 (mil-admit:make-edges $rel pos $poss $edges1))
                                        ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                                        ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                                   (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                                     (mil-core:cons (RawItem $it) $tagged-acc)))))
                           (let* (($rel (mil-admit:clause-head-rel $it))
                                  ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                                  ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                                  ($edges1 (mil-admit:make-edges $rel neg $negs $edges))
                                  ($edges2 (mil-admit:make-edges $rel pos $poss $edges1))
                                  ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                                  ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                             (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                               (mil-core:cons (RawItem $it) $tagged-acc)))))
                      ($_other
                       (let* (($rel (mil-admit:clause-head-rel $it))
                              ($prems (mil-core:tuple-nth 2 (mil-core:cdr $it)))
                              ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                              ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                              ($edges1 (mil-admit:make-edges $rel neg $negs $edges))
                              ($edges2 (mil-admit:make-edges $rel pos $poss $edges1))
                              ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                              ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                         (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                           (mil-core:cons (RawItem $it) $tagged-acc))))))
                   (if (mil-core:tag-eq $k mil:space)
                       (let $hm2 (if $has-mono True (mil-core:tag-eq (mil-core:tuple-nth 1 (mil-core:cdr $it)) monotone))
                         (mil-admit:prescan-ir $rest $edges $has-neg $has-fn $has-rev $hm2
                           (mil-core:cons (RawItem $it) $tagged-acc)))
                       (if (mil-core:tag-eq $k mil:rewrite)
                           (let* (($prems (mil-core:tuple-nth 2 (mil-core:cdr $it)))
                                  ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                                  ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                                  ($edges1 (mil-admit:make-edges "__step__" neg $negs $edges))
                                  ($edges2 (mil-admit:make-edges "__step__" pos $poss $edges1))
                                  ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                                  ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                             (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                               (mil-core:cons (RawItem $it) $tagged-acc)))
                           (if (mil-core:tag-eq $k mil:equation)
                               (let* (($prems (mil-core:tuple-nth 2 (mil-core:cdr $it)))
                                      ($negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $prems)))
                                      ($poss (mil-core:tuple-dedup (mil-admit:pos-targets-in $prems)))
                                      ($edges1 (mil-admit:make-edges "__eq__" neg $negs $edges))
                                      ($edges2 (mil-admit:make-edges "__eq__" pos $poss $edges1))
                                      ($hn2 (if $has-neg True (mil-core:is-nonempty-expr $negs)))
                                      ($hr2 (if $has-rev True (mil-admit:contains-any-head? (mil:revise) $it))))
                                 (mil-admit:prescan-ir $rest $edges2 $hn2 $has-fn $hr2 $has-mono
                                   (mil-core:cons (RawItem $it) $tagged-acc)))
                               (let* (($hf2 (if $has-fn True (mil-core:tag-eq $k mil:fn)))
                                      ($hr2 (if $has-rev True (if (mil-core:tag-eq $k mil:revise) True (mil-admit:contains-any-head? (mil:revise) $it)))))
                                 (mil-admit:prescan-ir $rest $edges $has-neg $hf2 $hr2 $has-mono
                                   (mil-core:cons (RawItem $it) $tagged-acc))))))))))))

; Classify pre-tagged items directly: PlainPosClause hits O(1) without re-walking AST!
(: mil-admit:classify-tagged-ctx (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:classify-tagged-ctx $tagged $ctx)
   (if (not (mil-core:is-nonempty-expr $tagged)) ()
       (let* ((($ti $rest) (decons-atom $tagged))
              ($eh (case $ti
                     (((PlainPosClause $cname $rel $it)
                       (let (AdmitCtx $_ow $_ss $neg-cycle $_af $_hm) $ctx
                         (if (if (mil-core:has-head $neg-cycle Some)
                                 (mil-admit:rel-member? $rel (mil:unary-payload $neg-cycle))
                                 False)
                             (let* (($cyc (mil:unary-payload $neg-cycle))
                                    ($why (Refused (UnstratifiedNegation $cyc))))
                               (MilAdmitEntryV1 $cname mil:clause Refused (StratifiedNegation) $why))
                             (MilAdmitEntryV1 $cname mil:clause R2
                               (MonotonePositiveFixpoint AntiPrologPositiveClause)
                               "positive monotone Horn clause"))))
                      ((RawItem $it)
                       (mil-admit:classify-item-ctx $it $ctx)))))
              ($et (mil-admit:classify-tagged-ctx $rest $ctx)))
         (mil-core:cons $eh $et))))

; Single-pass summary over all admission entries (replaces 12 separate passes!)
(: mil-admit:summarize-entries (-> %Undefined% %Undefined% Number Number Number Number Number Number Number Number Number Bool Bool %Undefined%))
(= (mil-admit:summarize-entries $entries $ov $c0 $c1 $c2 $c3 $c4 $c5 $c6 $c7 $cr $reval $has-nm)
   (if (not (mil-core:is-nonempty-expr $entries))
       (let* (($status (if (mil-core:tag-eq $ov Refused) Refused Admitted))
              ($counts ((R0 $c0) (R1 $c1) (R2 $c2) (R3 $c3) (R4 $c4) (R5 $c5) (R6 $c6) (R7 $c7) (Refused $cr)))
              ($sealed-ok (not $reval))
              ($base-guards ((quotation-sealing checked)
                             (prune-not-additive checked)
                             (anti-prolog enforced)
                             (open-world-negation-sealed $sealed-ok)))
              ($guards (if $has-nm
                           (mil-core:tuple-snoc $base-guards (non-miller-patterns-detected True))
                           $base-guards)))
         (MilAdmitSummaryV1 $status $ov $counts $guards))
       (let ($h $t) (decons-atom $entries)
         (let (MilAdmitEntryV1 $_n $_k $r $invs $_why) $h
           (let $ov2 (mil-admit:max-region $ov $r)
             (case $r
               ((R0 (mil-admit:summarize-entries $t $ov2 (+ $c0 1) $c1 $c2 $c3 $c4 $c5 $c6 $c7 $cr $reval $has-nm))
                (R1 (mil-admit:summarize-entries $t $ov2 $c0 (+ $c1 1) $c2 $c3 $c4 $c5 $c6 $c7 $cr $reval $has-nm))
                (R2 (mil-admit:summarize-entries $t $ov2 $c0 $c1 (+ $c2 1) $c3 $c4 $c5 $c6 $c7 $cr $reval $has-nm))
                (R3 (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 (+ $c3 1) $c4 $c5 $c6 $c7 $cr $reval $has-nm))
                (R4 (let $nm2 (if $has-nm True (mil-admit:contains-any-head? (NonMillerPatternNoMGU) $invs))
                      (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 (+ $c4 1) $c5 $c6 $c7 $cr $reval $nm2)))
                (R5 (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 $c4 (+ $c5 1) $c6 $c7 $cr $reval $has-nm))
                (R6 (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 $c4 $c5 (+ $c6 1) $c7 $cr $reval $has-nm))
                (R7 (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 $c4 $c5 $c6 (+ $c7 1) $cr $reval $has-nm))
                (Refused (let $reval2 (if $reval True (mil-admit:contains-any-head? (NegativeObservationRequiresRevalidation) $invs))
                           (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 $c4 $c5 $c6 $c7 (+ $cr 1) $reval2 $has-nm)))
                ($_other (mil-admit:summarize-entries $t $ov2 $c0 $c1 $c2 $c3 $c4 $c5 $c6 $c7 $cr $reval $has-nm)))))))))

; Context bundle: (AdmitCtx $open-world $sealed-spec $neg-cycle $alt-fns $has-mono)
(: mil-admit:classify-item-ctx (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:classify-item-ctx $item (AdmitCtx $open-world $sealed-spec $neg-cycle $alt-fns $has-mono))
   (let* (($name (mil:item-name $item))
          ($kind (mil:item-kind $item)))
     ; Fast O(1) path for pure algebraic declarations (sort, ctor, judgment)
     (if (mil-core:tag-eq $kind mil:sort)
         (MilAdmitEntryV1 $name mil:sort R0 (PureDeterministic) "pure deterministic definition")
         (if (mil-core:tag-eq $kind mil:ctor)
             (if (mil-admit:has-ho-or-quote? (mil-core:tuple-nth 2 (mil-core:cdr $item)))
                 (MilAdmitEntryV1 $name mil:ctor R4 (NativeHOBinders SealedQuotation) "native higher-order binders or sealed quotation")
                 (MilAdmitEntryV1 $name mil:ctor R0 (PureDeterministic) "pure deterministic definition"))
             (if (mil-core:tag-eq $kind mil:judgment)
                 (if (mil-admit:has-ho-or-quote? $item)
                     (MilAdmitEntryV1 $name mil:judgment R4 (NativeHOBinders SealedQuotation) "native higher-order binders or sealed quotation")
                     (MilAdmitEntryV1 $name mil:judgment R1 (ModedPorts) "moded judgment or certified graded selection"))
                 ; Fast single-pass path for plain positive FO Horn clauses
                 (if (if (mil-core:atom-eq $kind mil:clause)
                         (if (mil-admit:is-plain-pos-clause? $item)
                             (not (mil-admit:in-neg-cycle? mil:clause $item $neg-cycle))
                             False)
                         False)
                     (MilAdmitEntryV1 $name mil:clause R2
                       (MonotonePositiveFixpoint AntiPrologPositiveClause)
                       "positive monotone Horn clause")
                 ; All operational/effectful items pass ALL structural safety guards FIRST (even R7 opt-in!)
                 ; 1. Unannotated foreign -> Refused
                 (if (if (not (mil-core:atom-eq $kind mil:foreign-opt-in)) (mil-admit:has-foreign-unopt? $item) False)
                     (let $why (Refused (ForeignRequiresOptIn $name "R7 is never auto-selected; wrap with mil:foreign-opt-in"))
                       (MilAdmitEntryV1 $name $kind Refused (NoAutoR7) $why))
                     ; 2. Let-mode check
                     (let $lm (mil-admit:validate-let-modes $item)
                       (if (not (mil-core:atom-eq $lm Ok))
                           (MilAdmitEntryV1 $name $kind Refused (ExplicitLetMode) $lm)
                           ; 3. Quotation-vs-execution sealing guard (incl. LHS & let-aliased quotes!)
                           (let $qv (mil-admit:quote-violation $item)
                             (if (not (mil-core:atom-eq $qv Ok))
                                 (MilAdmitEntryV1 $name $kind Refused (QuotationSealing) $qv)
                                 ; 4. prune_not_additive guard (direct + indirect transitive mil:alt!)
                                 (let $pv (mil-admit:prune-check-in Unannotated $item $alt-fns)
                                   (if (not (mil-core:atom-eq $pv Ok))
                                       (MilAdmitEntryV1 $name $kind Refused (PruneNotAdditiveGuard) $pv)
                                       ; 5. Explicit R7 opt-in foreign (ONLY after structural safety guards passed!)
                                       (if (mil-core:atom-eq $kind mil:foreign-opt-in)
                                           (MilAdmitEntryV1 $name $kind R7 (ExplicitForeignOptIn) "explicit R7 foreign opt-in")
                                           ; 6. Space kind validation
                                           (if (mil-core:atom-eq $kind mil:space)
                                               (let $sk (mil-core:tuple-nth 1 (mil-core:cdr $item))
                                                 (if (mil:valid-space-kind? $sk)
                                                     (if (mil-core:atom-eq $sk monotone)
                                                         (MilAdmitEntryV1 $name $kind R2 (MonotoneSpace) "monotone positive fixpoint space")
                                                         (let $invs (AtomicSpace $sk)
                                                           (MilAdmitEntryV1 $name $kind R3 $invs "atomic multi-space carrier")))
                                                     (let $why (Refused (InvalidSpaceKind $sk))
                                                       (MilAdmitEntryV1 $name $kind Refused (ValidSpaceKind) $why))))
                                               ; 7. R5 proof-carrying conflict check
                                               (if (if (mil-core:atom-eq $kind mil:observe)
                                                       (mil-core:atom-eq (mil-core:tuple-nth 0 (mil-core:cdr $item)) proof)
                                                       False)
                                                   (let $r5c (mil-admit:r5-conflict (mil-core:tuple-nth 1 (mil-core:cdr $item)))
                                                     (if (not (mil-core:atom-eq $r5c Ok))
                                                         (MilAdmitEntryV1 $name $kind Refused (ProofDAGConflictGuard) $r5c)
                                                         (MilAdmitEntryV1 $name $kind R5 (ProofCarryingDAG) "proof-carrying observation")))
                                                   ; 8. Cancelling ring breaks monotonicity
                                                   (let $cr (mil-admit:find-cancelling-ring $item)
                                                     (if (if (mil-core:has-head $cr Some)
                                                             (if $has-mono True (mil-admit:contains-any-head? (mil:clause) $item))
                                                             False)
                                                         (let* (($cr-sr (mil:unary-payload $cr))
                                                                ($why (Refused (CancellingRingBreaksMonotonicity $cr-sr "cancelling ring breaks monotonicity"))))
                                                           (MilAdmitEntryV1 $name $kind Refused (CancellingRingGuard) $why))
                                                         ; 9. Static linear conflict in (all ...) + (take ...)
                                                         (if (if (mil-admit:contains-any-head? (all) $item)
                                                                 (mil-admit:contains-any-head? (take) $item)
                                                                 False)
                                                             (let $why (Refused (LinearConflictInAllGroup $name "combining (all ...) with linear (take ...) on shared resources is refused"))
                                                               (MilAdmitEntryV1 $name $kind Refused (LinearConflictInAllGuard) $why))
                                                             ; 10. Deterministic parallel fork (R6)
                                                             (if (mil-admit:has-par? $item)
                                                                 (if (mil-admit:has-mutation? $item)
                                                                     (let $why (Refused (NonCommutingPar $name "mil:par requires pure or disjoint read-only branches"))
                                                                       (MilAdmitEntryV1 $name $kind Refused (DeterministicParGuard) $why))
                                                                     (MilAdmitEntryV1 $name $kind R6 (DeterministicParallelFork) "deterministic parallel fork"))
                                                                 ; 11. Cyclic negation refusal
                                                                 (if (mil-admit:in-neg-cycle? $kind $item $neg-cycle)
                                                                     (let* (($cyc (mil:unary-payload $neg-cycle))
                                                                            ($why (Refused (UnstratifiedNegation $cyc))))
                                                                       (MilAdmitEntryV1 $name $kind Refused (StratifiedNegation) $why))
                                                                     ; 12. Open-world unsealed negation refusal
                                                                     (let $negs (mil-core:tuple-dedup (mil-admit:neg-targets-in $item))
                                                                       (if (if $open-world
                                                                               (if (mil-core:is-nonempty-expr $negs)
                                                                                   (not (mil-admit:all-negs-sealed? $negs $sealed-spec))
                                                                                   False)
                                                                               False)
                                                                           (let* (($invs ((NegativeObservationRequiresRevalidation $negs)))
                                                                                  ($why (Refused (UnsealedNegationRequiresSealing $negs "open-world negation requires explicit sealing"))))
                                                                             (MilAdmitEntryV1 $name $kind Refused $invs $why))
                                                                           ; 13. Classify cleanly into R0..R4
                                                                           (mil-admit:classify-admitted $name $kind $item $open-world $negs))))))))))))))))))))))))

(: mil-admit:neg-invariants-from (-> %Undefined% Bool %Undefined%))
(= (mil-admit:neg-invariants-from $negs $open-world)
   (if (not (mil-core:is-nonempty-expr $negs)) ()
       (if $open-world
           ((SealedOpenWorldNegation $negs))
           ((ClosedWorldStratifiedNegation $negs)))))

; Consistent Miller `invoke` arity check per metavariable inside a rewrite:
; refuses rules where the same metavariable (e.g. (mil:var "k")) is invoked
; with conflicting arities on LHS vs RHS (e.g. k[1,0] vs k[A]) so ill-formed
; applications fail closed at admission before ever becoming data!
(: mil-admit:arity-ok? (-> %Undefined% Number %Undefined% Bool))
(= (mil-admit:arity-ok? $key $n $table)
   (if (not (mil-core:is-nonempty-expr $table)) True
       (let ($entry $rest) (decons-atom $table)
         (let (ArityRec $k $m) $entry
           (if (mil-core:atom-eq $key $k) (== $m $n) (mil-admit:arity-ok? $key $n $rest))))))

(: mil-admit:invoke-arity-list (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:invoke-arity-list $xs $table)
   (if (or (mil-core:atom-eq $table BadArity) (not (mil-core:is-nonempty-expr $xs))) $table
       (let ($h $t) (decons-atom $xs)
         (mil-admit:invoke-arity-list $t (mil-admit:invoke-arities $h $table)))))

(: mil-admit:invoke-arities (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:invoke-arities $term $table)
   (if (or (mil-core:atom-eq $table BadArity) (not (mil-core:is-nonempty-expr $term))) $table
       (let ($h $args) (decons-atom $term)
         (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
             (mil-admit:invoke-arity-list $args (mil-admit:invoke-arities $h $table))
             (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False)
                 $table
                 (if (mil-core:atom-eq $h mil:app)
                     (let* (($lbl (mil-core:tuple-nth 0 $args))
                            ($aargs (mil-core:tuple-nth 1 $args)))
                       (if (mil-core:atom-eq $lbl invoke)
                           (if (not (mil-core:is-nonempty-expr $aargs))
                               BadArity
                               (let* ((($k $xs) (decons-atom $aargs))
                                      ($n (mil-core:size $xs)))
                                 (if (mil-admit:arity-ok? $k $n $table)
                                     (mil-admit:invoke-arity-list $xs (mil-core:cons (ArityRec $k $n) $table))
                                     BadArity)))
                           (mil-admit:invoke-arity-list $aargs $table)))
                     (mil-admit:invoke-arity-list $args $table)))))))

(: mil-admit:classify-admitted (-> %Undefined% %Undefined% %Undefined% Bool %Undefined% %Undefined%))
(= (mil-admit:classify-admitted $name $kind $item $open-world $negs)
   (let* (($neg-invs (mil-admit:neg-invariants-from $negs $open-world))
          ($nm-invs (if (mil-admit:item-non-miller? $kind $item)
                        ((NonMillerPatternNoMGU $name))
                        ())))
     ; Consistent Miller invoke arity guard for rewrites (fail closed on mismatch!)
     (if (if (mil-core:atom-eq $kind mil:rewrite)
             (mil-core:atom-eq (mil-admit:invoke-arities $item ()) BadArity)
             False)
         (let $why (Refused (InconsistentInvokeArity $name "metavariable invoked with inconsistent arity in rewrite"))
           (MilAdmitEntryV1 $name $kind Refused (ConsistentInvokeArity) $why))
     ; R4: Native HO binders / sealed quotation / local hypotheses / non-Miller HO pattern
     (if (if (mil-core:is-nonempty-expr $nm-invs) True (mil-admit:has-ho-or-quote? $item))
         (let* (($i1 (mil-core:tuple-append $nm-invs $neg-invs))
                ($invs (mil-core:tuple-append (NativeHOBinders SealedQuotation) $i1)))
           (MilAdmitEntryV1 $name $kind R4 $invs "native higher-order binders or sealed quotation"))
         ; R3: Atomic multi-space reactions (NEVER subordinated to Prolog!)
         (if (if (mil-core:atom-eq $kind mil:transform) True
                 (if (mil-core:atom-eq $kind mil:await) True
                     (if (mil-core:atom-eq $kind mil:whenever) True
                         (mil-admit:has-space-reaction? $item))))
             (let $r3-invs (mil-core:tuple-append (AtomicMultiSpace LinearMultisetReaction) $neg-invs)
               (if (mil-core:atom-eq $kind mil:transform)
                   (if (not (mil-admit:contains-any-head? (take absent) $item))
                       (if (mil-admit:contains-any-head? (monotone) $item)
                           (MilAdmitEntryV1 $name $kind R2 (MonotonePositiveFixpoint) "monotone positive transform")
                           (MilAdmitEntryV1 $name $kind R3 $r3-invs "atomic multi-space reaction"))
                       (MilAdmitEntryV1 $name $kind R3 $r3-invs "atomic multi-space reaction"))
                   (MilAdmitEntryV1 $name $kind R3 $r3-invs "atomic multi-space reaction")))
             ; Plane 6 Ind(GSLT) stage / route / revise
             (if (or (mil-core:atom-eq $kind mil:stage)
                     (or (mil-core:atom-eq $kind mil:route) (mil-core:atom-eq $kind mil:revise)))
                 (let $invs (mil-core:tuple-append (IndGsltTwoAxis MultiplicityPreserved) $neg-invs)
                   (MilAdmitEntryV1 $name $kind R3 $invs "Ind(GSLT) stage or route structure"))
                 ; Plane 4 Clauses: positive Horn -> R2; stratified negation -> R1
                 (if (mil-core:atom-eq $kind mil:clause)
                     (if (mil-core:is-nonempty-expr $negs)
                         (let $invs (mil-core:tuple-append (ModedStratifiedRelational) $neg-invs)
                           (MilAdmitEntryV1 $name $kind R1 $invs "stratified relational clause with negative premise"))
                         (MilAdmitEntryV1 $name $kind R2
                           (MonotonePositiveFixpoint AntiPrologPositiveClause)
                           "positive monotone Horn clause"))
                     ; Plane 4 graded selection
                     (if (or (mil-core:atom-eq $kind mil:grade) (mil-core:atom-eq $kind mil:select))
                         (let* (($sr-invs (if (mil-admit:contains-any-head? (mil:select) $item)
                                              (SelectiveSumChecked ModedRelational)
                                              (ModedPorts)))
                                ($invs (mil-core:tuple-append $sr-invs $neg-invs)))
                           (MilAdmitEntryV1 $name $kind R1 $invs "moded judgment or certified graded selection"))
                         ; Rewrites / equations
                         (if (or (mil-core:atom-eq $kind mil:rewrite) (mil-core:atom-eq $kind mil:equation))
                             (if (if (mil-core:is-nonempty-expr $negs) True (mil-admit:has-choice-or-rel? $item))
                                 (let $invs (mil-core:tuple-append (ConditionalRewriteOrEquation) $neg-invs)
                                   (MilAdmitEntryV1 $name $kind R1 $invs "conditional relational rewrite or equation"))
                                 (MilAdmitEntryV1 $name $kind R0
                                   (PureDeterministicRewrite)
                                   "unconditional deterministic rewrite or equation"))
                             ; Pure functions -> R0 (unless relational choice inside)
                             (if (if (mil-core:is-nonempty-expr $negs) True (mil-admit:has-choice-or-rel? $item))
                                 (let $invs (mil-core:tuple-append (RelationalChoice) $neg-invs)
                                   (MilAdmitEntryV1 $name $kind R1 $invs "relational or choice expression"))
                                 (MilAdmitEntryV1 $name $kind R0
                                   (PureDeterministic)
                                   "pure deterministic definition")))))))))))

(: mil-admit:classify-all-ctx (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:classify-all-ctx $items $ctx)
   (if (not (mil-core:is-nonempty-expr $items)) ()
       (let ($h $t) (decons-atom $items)
         (let* (($eh (mil-admit:classify-item-ctx $h $ctx))
                ($et (mil-admit:classify-all-ctx $t $ctx)))
           (mil-core:cons $eh $et)))))

(: mil-admit:count-region (-> %Undefined% %Undefined% Number))
(= (mil-admit:count-region $reg $entries)
   (if (not (mil-core:is-nonempty-expr $entries)) 0
       (let ($h $t) (decons-atom $entries)
         (let (MilAdmitEntryV1 $n $k $r $invs $why) $h
           (+ (if (mil-core:atom-eq $r $reg) 1 0) (mil-admit:count-region $reg $t))))))

(: mil-admit:overall-region (-> %Undefined% %Undefined% %Undefined%))
(= (mil-admit:overall-region $entries $acc)
   (if (not (mil-core:is-nonempty-expr $entries)) $acc
       (let ($h $t) (decons-atom $entries)
         (let (MilAdmitEntryV1 $n $k $r $invs $why) $h
           (mil-admit:overall-region $t (mil-admit:max-region $acc $r))))))

(: mil-admit:first-refusal (-> %Undefined% %Undefined%))
(= (mil-admit:first-refusal $entries)
   (if (not (mil-core:is-nonempty-expr $entries)) None
       (let ($h $t) (decons-atom $entries)
         (let (MilAdmitEntryV1 $n $k $r $invs $why) $h
           (if (mil-core:atom-eq $r Refused) (Some ($n $why)) (mil-admit:first-refusal $t))))))

(: mil-admit:any-inv-tag? (-> Atom %Undefined% Bool))
(= (mil-admit:any-inv-tag? $tag $entries)
   (if (not (mil-core:is-nonempty-expr $entries)) False
       (let ($h $t) (decons-atom $entries)
         (let (MilAdmitEntryV1 $n $k $r $invs $why) $h
           (if (mil-admit:contains-any-head? ($tag) $invs)
               True
               (mil-admit:any-inv-tag? $tag $t))))))

; =============================================================================
; Public Admission Entry Points
; =============================================================================

(: mil:classify-item (-> Atom %Undefined%))
(= (mil:classify-item $item)
   (mil-admit:classify-item-ctx $item (AdmitCtx False (SealedList ()) None () False)))

(: mil:admit-report (-> %Undefined% %Undefined%))
(= (mil:admit-report $prog)
   (if (not (mil-core:has-head $prog MilProgramV1))
       (let* (($err (InvalidProgramEnvelope $prog))
              ($why (Refused $err))
              ($sum (MilAdmitSummaryV1 Refused Refused () ($err)))
              ($ent (MilAdmitEntryV1 program envelope Refused () $why)))
         (MilAdmitReportV1 $sum ($ent)))
       (let* (($meta (mil:program-meta $prog))
              ($spaces (mil:program-spaces $prog))
              ($ir (mil:program-ir $prog))
              ($all-items (mil-core:tuple-append $spaces $ir))
              ($flags (mil:meta-flags $meta))
              ($flag-ow (if (mil-core:tuple-member open-world $flags) True
                            (mil-core:tuple-member extensible $flags)))
              ((PreScan $edges $has-neg $has-fn $has-rev $has-mono $tagged)
               (mil-admit:prescan-ir $all-items () False False $flag-ow False ()))
              ($open-world (if $flag-ow True $has-rev))
              ($_cache (case (mil:meta-prog-id $meta)
                         (((Some $pid) (add-atom &mil-admit-cache (admit-graph $pid $edges $open-world)))
                          ($none ok))))
              ($sealed-spec (mil-admit:sealed-spec $flags))
              ($neg-cycle (if $has-neg (mil-admit:find-neg-cycle $edges $edges) None))
              ($alt-fns (if $has-fn (mil-admit:compute-alt-fns $ir ()) ()))
              ($ctx (AdmitCtx $open-world $sealed-spec $neg-cycle $alt-fns $has-mono))
              ($entries (mil-admit:classify-tagged-ctx $tagged $ctx))
              ($summary (mil-admit:summarize-entries $entries R0 0 0 0 0 0 0 0 0 0 False False)))
         (MilAdmitReportV1 $summary $entries))))

(: mil:subgraph-region (-> %Undefined% Atom %Undefined%))
(= (mil:subgraph-region $prog $root-rel)
   (if (not (mil:admitted? $prog))
       Refused
       (let* (($ir (mil:program-ir $prog))
              ($meta (mil:program-meta $prog))
              ($open-world (mil-admit:is-open-world? $meta $ir))
              ($sealed-spec (mil-admit:sealed-spec (mil:meta-flags $meta)))
              ($rels (mil-admit:reachable-rels $ir $root-rel))
              ($sub-items (mil-admit:subgraph-items $ir $rels))
              ($sub-edges (mil-admit:subgraph-edges (mil-admit:dep-edges $ir) $rels))
              ($neg-cyc (mil-admit:find-neg-cycle $sub-edges $sub-edges))
              ($ctx (AdmitCtx $open-world $sealed-spec $neg-cyc () False))
              ($entries (mil-admit:classify-all-ctx $sub-items $ctx)))
         (mil-admit:overall-region $entries R0))))

(: mil:admit (-> %Undefined% %Undefined%))
(= (mil:admit $prog)
   (if (not (mil-core:has-head $prog MilProgramV1))
       (let $err (InvalidProgramEnvelope $prog)
         (MilUnadmittedV1 $err))
       (let $report (mil:admit-report $prog)
         (mil:program-with-admission $prog $report))))

(: mil:admitted? (-> %Undefined% Bool))
(= (mil:admitted? $prog)
   (if (not (mil-core:has-head $prog MilProgramV1)) False
       (let $adm (mil:program-admission $prog)
         (if (mil-core:has-head $adm MilAdmitReportV1)
             (let (MilAdmitReportV1 (MilAdmitSummaryV1 $status $overall $counts $guards) $entries) $adm
               (mil-core:atom-eq $status Admitted))
             False))))

(: mil:refusal-reason (-> %Undefined% %Undefined%))
(= (mil:refusal-reason $prog)
   (if (not (mil-core:has-head $prog MilProgramV1))
       (InvalidProgramEnvelope $prog)
       (let $adm (mil:program-admission $prog)
         (if (mil-core:has-head $adm MilAdmitReportV1)
             (let (MilAdmitReportV1 $summary $entries) $adm
               (case (mil-admit:first-refusal $entries)
                 (((Some $why) $why)
                  ($other UnadmittedProgram))))
             ProgramNotAdmitted))))
