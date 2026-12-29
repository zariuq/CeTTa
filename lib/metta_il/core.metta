; MeTTa-IL (= GSLT-IL) Core: 6-Plane Higher-Order Intermediate Representation
; Dual-dialect core (standard --lang petta, --lang petta --profile extended,
; and --lang he --profile extended).

!(import! &self (library str))

; =============================================================================
; Program and Result Envelopes (Atom carrier types prevent HE re-evaluation)
; =============================================================================
(: MilProgramV1 (-> Atom Atom Atom Atom %Undefined%))
(: MilMetaV1 (-> Atom Atom Atom Atom Atom %Undefined%))
(: MilErrorV1 (-> Atom %Undefined%))
(: MilCompleteV1 (-> Atom Atom %Undefined%))
(: MilPendingV1 (-> Atom Atom Atom %Undefined%))
(: MilUnadmittedV1 (-> Atom %Undefined%))
(: MilStepV1 (-> Atom Atom %Undefined%))
(: MilProofV1 (-> Atom Atom %Undefined%))
(: MilAdmitReportV1 (-> Atom Atom %Undefined%))
(: MilAdmitSummaryV1 (-> Atom Atom Atom Atom %Undefined%))
(: MilAdmitEntryV1 (-> Atom Atom Atom Atom Atom %Undefined%))
(: MilValV1 (-> Atom %Undefined%))
(: MilErrV1 (-> Atom Atom %Undefined%))
(: MilQuoteShapeV1 (-> Atom Atom %Undefined%))
(: MilStoreV1 (-> Atom Atom Atom Atom Atom %Undefined%))
(: MilCursorV1 (-> Atom Atom %Undefined%))
(: PatRes (-> Atom Atom Atom Atom %Undefined%))
(: EncRes (-> Atom Atom Atom %Undefined%))
(: R3PatRes (-> Atom Atom Atom Atom Atom %Undefined%))
(: MilAst (-> Atom %Undefined%))

; =============================================================================
; Plane 1..6 IR Constructors (Pure algebraic data constructors; only sealed
; quotation heads and multi-arity IR/runner overloads carry arrow types so HE
; never rejects symbol lists like (mil:bvar) or (mil:bind ...) on arity!)
; =============================================================================
; Plane 1: mil:sort, mil:ctor, mil:app, mil:var, mil:bvar, mil:lit, mil:coll,
;          mil:bind, mil:subst, mil:fresh, mil:quote, @, mil:drop, mil:alpha-eq
; Plane 2: mil:fn, mil:let (unify|lexical), mil:if, mil:case, mil:call, mil:arith
; Plane 3: mil:space (bag|hash|set|map|monotone|channel|stack|queue|priority),
;          mil:transform, mil:await, mil:whenever, mil:rewrite, mil:equation
; Plane 4: mil:judgment, mil:clause, mil:query, mil:not-query, mil:tell,
;          mil:check, mil:grade, mil:select
; Plane 5: mil:alt, mil:demand, mil:once, mil:atomic, mil:budget, mil:resume, mil:par
; Plane 6: mil:observe, mil:with-evidence, mil:stage, mil:in, mil:route, mil:revise
; R7:      mil:foreign-opt-in
; Note: @ and mil:quote stay untyped so both unary sealed quotes (@ x) and
; multi-arg non-quote applications (@ x y) work identically in PeTTa and HE!

; =============================================================================
; Dual-Dialect Prelude (Works Identically in PeTTa Standard, Extended, and HE)
; =============================================================================

(: mil-core:is-var? (-> %Undefined% Bool))
(= (mil-core:is-var? $x)
   (let $mt (get-metatype $x) (== $mt Variable)))

(: mil-core:is-expr? (-> %Undefined% Bool))
(= (mil-core:is-expr? $x)
   (let $mt (get-metatype $x) (== $mt Expression)))

(: mil-core:is-symbol? (-> %Undefined% Bool))
(= (mil-core:is-symbol? $x)
   (let $mt (get-metatype $x) (== $mt Symbol)))

; Type-safe structural equality across differently-typed atoms (never throws HE BadArgType!)
(: mil-core:atom-eq (-> %Undefined% %Undefined% Bool))
(= (mil-core:atom-eq $a $b)
   (if (=alpha $a $b) (== $a $b) False))

(: mil-core:is-true? (-> %Undefined% Bool))
(= (mil-core:is-true? $v)
   (case $v ((True True) (true True) ($o False))))

(: mil-core:is-false? (-> %Undefined% Bool))
(= (mil-core:is-false? $v)
   (case $v ((False True) (false True) ($o False))))

; Capability-probed tag/symbol/string equality: uses fast direct C == in PeTTa
; (std & extended) where mixed symbol/string/atom == never throws BadArgType, and
; falls back to mil-core:atom-eq in HE. Use ONLY when at least one side is a known
; tag/symbol/string/rigid-spine (never arbitrary float-vs-int value equality!).
(: mil-core:tag-eq (-> %Undefined% %Undefined% Bool))
!(if (mil-core:is-true? (is-ground 1))
     (add-atom &self (= (mil-core:tag-eq $a $b) (== $a $b)))
     (add-atom &self (= (mil-core:tag-eq $a $b) (if (=alpha $a $b) (== $a $b) False))))

; Safe membership check in a list of head symbols (even arrow-typed ones like @, mil:quote, mil:revise!)
(: mil-core:head-in-atom-list? (-> %Undefined% Atom Bool))
(= (mil-core:head-in-atom-list? $x $xs)
   (if (=alpha $xs ()) False
       (let ($h $t) (decons-atom $xs)
         (if (mil-core:tag-eq $x $h) True (mil-core:head-in-atom-list? $x $t)))))

; Strict %Undefined% list operations (evaluate args cleanly in HE!)
(: mil-core:cons (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:cons $h $t) (cons-atom $h $t))

(: mil-core:size (-> %Undefined% Number))
(= (mil-core:size $xs) (size-atom $xs))

(: mil-core:car (-> %Undefined% %Undefined%))
(= (mil-core:car $xs) (car-atom $xs))

(: mil-core:cdr (-> %Undefined% %Undefined%))
(= (mil-core:cdr $xs) (cdr-atom $xs))

(: mil-core:is-nonempty-expr (-> %Undefined% Bool))
(= (mil-core:is-nonempty-expr $x)
   (case (get-metatype $x)
     ((Expression (not (=alpha $x ())))
      ($_ False))))

(: mil-core:is-ground-list? (-> %Undefined% Bool))
(= (mil-core:is-ground-list? $xs)
   (if (=alpha $xs ()) True
       (let ($h $t) (decons-atom $xs)
         (if (mil-core:is-ground-slow? $h) (mil-core:is-ground-list? $t) False))))

(: mil-core:is-ground-slow? (-> %Undefined% Bool))
(= (mil-core:is-ground-slow? $x)
   (case (get-metatype $x)
     ((Variable False)
      (Expression (mil-core:is-ground-list? $x))
      ($_ True))))

; Capability-probed groundness check: uses native C is-ground when the host dialect
; provides it (PeTTa std & extended) and falls back cleanly to mil-core:is-ground-slow? (HE).
(: mil-core:is-ground? (-> %Undefined% Bool))
!(if (mil-core:is-true? (is-ground 1))
     (add-atom &self (= (mil-core:is-ground? $ig_x) (is-ground $ig_x)))
     (add-atom &self (= (mil-core:is-ground? $ig_x) (mil-core:is-ground-slow? $ig_x))))

; Exact removal of a collected list of atoms from a Space (works identically in PeTTa and HE!)
(: mil-core:remove-exact-list! (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:remove-exact-list! $sp $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ok
       (let ($h $t) (decons-atom $xs)
         (let $_r (if (mil-core:is-var? $h)
                      (collapse (once (transform $sp (take $v) ok)))
                      (remove-atom $sp $h))
           (mil-core:remove-exact-list! $sp $t)))))

; =============================================================================
; Safe Tuple / Structural Utilities (Variable-Safe & Dual-Dialect)
; =============================================================================

(: mil-core:head (-> %Undefined% %Undefined%))
(= (mil-core:head $x)
   (if (mil-core:is-nonempty-expr $x) (mil-core:car $x) MilNotAnExpr))

(: mil-core:has-head (-> %Undefined% %Undefined% Bool))
(= (mil-core:has-head $x $tag)
   (if (mil-core:is-nonempty-expr $x)
       (let $h (mil-core:car $x)
         (if (mil-core:is-var? $h) False (mil-core:tag-eq $h $tag)))
       False))

(: mil-core:tuple-len (-> %Undefined% Number))
(= (mil-core:tuple-len $xs)
   (if (mil-core:is-var? $xs) 0
       (if (mil-core:is-expr? $xs) (mil-core:size $xs) 0)))

(: mil-core:tuple-append (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:tuple-append $a $b)
   (if (not (mil-core:is-nonempty-expr $a)) $b
       (let ($h $t) (decons-atom $a)
         (let $r (mil-core:tuple-append $t $b)
           (mil-core:cons $h $r)))))

(: mil-core:tuple-snoc (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:tuple-snoc $xs $x)
   (mil-core:tuple-append $xs ($x)))

(: mil-core:tuple-reverse-acc (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:tuple-reverse-acc $xs $acc)
   (if (not (mil-core:is-nonempty-expr $xs)) $acc
       (let ($h $t) (decons-atom $xs)
         (let $a2 (mil-core:cons $h $acc)
           (mil-core:tuple-reverse-acc $t $a2)))))

(: mil-core:tuple-reverse (-> %Undefined% %Undefined%))
(= (mil-core:tuple-reverse $xs) (mil-core:tuple-reverse-acc $xs ()))

(: mil-core:tuple-member (-> %Undefined% %Undefined% Bool))
(= (mil-core:tuple-member $x $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) False
       (let ($h $t) (decons-atom $xs)
         (if (and (== (mil-core:is-var? $x) (mil-core:is-var? $h))
                  (mil-core:atom-eq $x $h))
             True
             (mil-core:tuple-member $x $t)))))

(: mil-core:tuple-dedup-acc (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:tuple-dedup-acc $xs $seen)
   (if (not (mil-core:is-nonempty-expr $xs)) (mil-core:tuple-reverse $seen)
       (let ($h $t) (decons-atom $xs)
         (if (mil-core:tuple-member $h $seen)
             (mil-core:tuple-dedup-acc $t $seen)
             (let $s2 (mil-core:cons $h $seen)
               (mil-core:tuple-dedup-acc $t $s2))))))

(: mil-core:tuple-dedup (-> %Undefined% %Undefined%))
(= (mil-core:tuple-dedup $xs) (mil-core:tuple-dedup-acc $xs ()))

(: mil-core:tuple-take (-> Number %Undefined% %Undefined%))
(= (mil-core:tuple-take $n $xs)
   (if (or (<= $n 0) (not (mil-core:is-nonempty-expr $xs))) ()
       (let ($h $t) (decons-atom $xs)
         (let $r (mil-core:tuple-take (- $n 1) $t)
           (mil-core:cons $h $r)))))

(: mil-core:tuple-drop (-> Number %Undefined% %Undefined%))
(= (mil-core:tuple-drop $n $xs)
   (if (or (<= $n 0) (not (mil-core:is-nonempty-expr $xs))) $xs
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-drop (- $n 1) $t))))

(: mil-core:tuple-nth-raw (-> Number Atom %Undefined%))
(= (mil-core:tuple-nth-raw $i $xs)
   (if (not (== (get-metatype $xs) Expression)) MilNone
       (if (=alpha $xs ()) MilNone
           (let ($h $t) (decons-atom $xs)
             (if (== $i 0) $h (mil-core:tuple-nth-raw (- $i 1) $t))))))

(: mil-core:tuple-nth (-> Number %Undefined% %Undefined%))
(= (mil-core:tuple-nth $i $xs)
   (mil-core:tuple-nth-raw $i $xs))

(: mil-core:lcons-to-tuple (-> %Undefined% %Undefined%))
(= (mil-core:lcons-to-tuple $xs)
   (if (mil-core:is-var? $xs) ()
       (if (mil-core:tag-eq $xs LNil) ()
           (if (mil-core:has-head $xs LCons)
               (let ($_1 $rest) (decons-atom $xs)
                 (let ($h $t-pair) (decons-atom $rest)
                   (let ($t $_2) (decons-atom $t-pair)
                     (let $tail (mil-core:lcons-to-tuple $t)
                       (mil-core:cons $h $tail)))))
               ()))))

(: mil-core:tuple-to-lcons (-> %Undefined% %Undefined%))
(= (mil-core:tuple-to-lcons $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) LNil
       (let* ((($h $t) (decons-atom $xs))
              ($lt (mil-core:tuple-to-lcons $t)))
         (LCons $h $lt))))

(: mil-core:lcons-snoc (-> %Undefined% %Undefined% %Undefined%))
(= (mil-core:lcons-snoc $xs $x)
   (if (mil-core:tag-eq $xs LNil) (LCons $x LNil)
       (if (mil-core:has-head $xs LCons)
           (let* (($rest (mil-core:cdr $xs))
                  ($h (mil-core:tuple-nth 0 $rest))
                  ($t (mil-core:tuple-nth 1 $rest))
                  ($t2 (mil-core:lcons-snoc $t $x)))
             (LCons $h $t2))
           (LCons $x LNil))))

; =============================================================================
; Domain Validators
; =============================================================================

(: mil:valid-space-kind? (-> %Undefined% Bool))
(= (mil:valid-space-kind? $k)
   (if (mil-core:is-var? $k) False
       (mil-core:tuple-member $k (bag hash set map monotone channel stack queue priority))))

(: mil:valid-let-mode? (-> %Undefined% Bool))
(= (mil:valid-let-mode? $m)
   (if (mil-core:is-var? $m) False
       (or (mil-core:atom-eq $m unify) (mil-core:atom-eq $m lexical))))

; =============================================================================
; Program Envelope Accessors & Updaters
; =============================================================================

(: mil:program-meta (-> %Undefined% %Undefined%))
(= (mil:program-meta (MilProgramV1 $meta $spaces $ir $admission)) $meta)

(: mil:program-spaces (-> %Undefined% %Undefined%))
(= (mil:program-spaces (MilProgramV1 $meta $spaces $ir $admission)) $spaces)

(: mil:program-ir (-> %Undefined% %Undefined%))
(= (mil:program-ir (MilProgramV1 $meta $spaces $ir $admission)) $ir)

(: mil:program-admission (-> %Undefined% %Undefined%))
(= (mil:program-admission (MilProgramV1 $meta $spaces $ir $admission)) $admission)

(: mil:program-with-meta (-> %Undefined% %Undefined% %Undefined%))
(= (mil:program-with-meta (MilProgramV1 $meta $spaces $ir $admission) $new-meta)
   (MilProgramV1 $new-meta $spaces $ir $admission))

(: mil:program-with-spaces (-> %Undefined% %Undefined% %Undefined%))
(= (mil:program-with-spaces (MilProgramV1 $meta $spaces $ir $admission) $new-spaces)
   (MilProgramV1 $meta $new-spaces $ir $admission))

(: mil:program-with-ir (-> %Undefined% %Undefined% %Undefined%))
(= (mil:program-with-ir (MilProgramV1 $meta $spaces $ir $admission) $new-ir)
   (MilProgramV1 $meta $spaces $new-ir $admission))

(: mil:program-with-admission (-> %Undefined% %Undefined% %Undefined%))
(= (mil:program-with-admission (MilProgramV1 $meta $spaces $ir $admission) $new-adm)
   (MilProgramV1 $meta $spaces $ir $new-adm))

(: mil:meta-name (-> %Undefined% %Undefined%))
(= (mil:meta-name (MilMetaV1 $name $source $theory $epoch $flags)) $name)

(: mil:meta-source (-> %Undefined% %Undefined%))
(= (mil:meta-source (MilMetaV1 $name $source $theory $epoch $flags)) $source)

(: mil:meta-theory (-> %Undefined% %Undefined%))
(= (mil:meta-theory (MilMetaV1 $name $source $theory $epoch $flags)) $theory)

(: mil:meta-epoch (-> %Undefined% Number))
(= (mil:meta-epoch (MilMetaV1 $name $source $theory $epoch $flags)) $epoch)

(: mil:meta-flags (-> %Undefined% %Undefined%))
(= (mil:meta-flags (MilMetaV1 $name $source $theory $epoch $flags)) $flags)

; =============================================================================
; Unique Monotonic Program IDs (Prevents Inline / Revised Cache Collisions)
; =============================================================================

!(bind! &mil-prog-id-space (new-space))
!(add-atom &mil-prog-id-space (prog-seq 0))

(: mil-core:next-prog-id (-> Number))
(= (mil-core:next-prog-id)
   (let* (($vals (collapse (match &mil-prog-id-space (prog-seq $n) $n)))
          ($cur (mil-core:car $vals))
          ($next (+ $cur 1))
          ($_1 (remove-atom &mil-prog-id-space (prog-seq $cur)))
          ($_2 (add-atom &mil-prog-id-space (prog-seq $next))))
     $next))

(: mil:flags-find-prog-id (-> %Undefined% %Undefined%))
(= (mil:flags-find-prog-id $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) None
       (let ($h $t) (decons-atom $flags)
         (if (mil-core:has-head $h prog-id)
             (let $v (mil-core:car (mil-core:cdr $h)) (Some $v))
             (mil:flags-find-prog-id $t)))))

(: mil:flags-drop-prog-id (-> %Undefined% %Undefined%))
(= (mil:flags-drop-prog-id $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) ()
       (let ($h $t) (decons-atom $flags)
         (if (mil-core:has-head $h prog-id)
             (mil:flags-drop-prog-id $t)
             (let $r (mil:flags-drop-prog-id $t) (mil-core:cons $h $r))))))

(: mil:flags-with-prog-id (-> %Undefined% Number %Undefined%))
(= (mil:flags-with-prog-id $flags $pid)
   (let* (($tag (mil-core:cons prog-id ($pid)))
          ($rest (mil:flags-drop-prog-id $flags)))
     (mil-core:cons $tag $rest)))

(: mil:meta-prog-id (-> %Undefined% %Undefined%))
(= (mil:meta-prog-id (MilMetaV1 $name $source $theory $epoch $flags))
   (mil:flags-find-prog-id $flags))

; Pinned module document snapshots (preserved across mil:revise so cold tcalc
; compilation never drifts if the .module file on disk is later modified!).
!(bind! &mil-doc-snapshots (new-space))

(: mil-core:save-doc-snapshot! (-> Number %Undefined% %Undefined%))
(= (mil-core:save-doc-snapshot! $did $doc)
   (let $rec (doc-snap $did $doc)
     (add-atom &mil-doc-snapshots $rec)))

(: mil-core:get-doc-snapshot (-> Number %Undefined%))
(= (mil-core:get-doc-snapshot $did)
   (let $hits (collapse (match &mil-doc-snapshots (doc-snap $did $doc) $doc))
     (if (> (mil-core:size $hits) 0)
         (let $d0 (mil-core:car $hits) (Some $d0))
         None)))

(: mil:flags-find-doc-id (-> %Undefined% %Undefined%))
(= (mil:flags-find-doc-id $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) None
       (let ($h $t) (decons-atom $flags)
         (if (mil-core:has-head $h doc-id)
             (let $v (mil-core:car (mil-core:cdr $h)) (Some $v))
             (mil:flags-find-doc-id $t)))))

(: mil:flags-drop-doc-id (-> %Undefined% %Undefined%))
(= (mil:flags-drop-doc-id $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) ()
       (let ($h $t) (decons-atom $flags)
         (if (or (mil-core:has-head $h doc-id) (mil-core:has-head $h doc-err))
             (mil:flags-drop-doc-id $t)
             (let $r (mil:flags-drop-doc-id $t) (mil-core:cons $h $r))))))

(: mil:flags-with-doc-id (-> %Undefined% Number %Undefined%))
(= (mil:flags-with-doc-id $flags $did)
   (let* (($tag (mil-core:cons doc-id ($did)))
          ($rest (mil:flags-drop-doc-id $flags)))
     (mil-core:cons $tag $rest)))

(: mil:flags-with-doc-err (-> %Undefined% %Undefined% %Undefined%))
(= (mil:flags-with-doc-err $flags $why)
   (let* (($tag (mil-core:cons doc-err ($why)))
          ($rest (mil:flags-drop-doc-id $flags)))
     (mil-core:cons $tag $rest)))

(: mil:flags-find-doc-err (-> %Undefined% %Undefined%))
(= (mil:flags-find-doc-err $flags)
   (if (not (mil-core:is-nonempty-expr $flags)) None
       (let ($h $t) (decons-atom $flags)
         (if (mil-core:has-head $h doc-err)
             (let $v (mil-core:car (mil-core:cdr $h)) (Some $v))
             (mil:flags-find-doc-err $t)))))

(: mil:meta-doc-id (-> %Undefined% %Undefined%))
(= (mil:meta-doc-id (MilMetaV1 $name $source $theory $epoch $flags))
   (mil:flags-find-doc-id $flags))

(: mil:meta-doc-err (-> %Undefined% %Undefined%))
(= (mil:meta-doc-err (MilMetaV1 $name $source $theory $epoch $flags))
   (mil:flags-find-doc-err $flags))

(: mil:meta-bump-epoch (-> %Undefined% %Undefined%))
(= (mil:meta-bump-epoch (MilMetaV1 $name $source $theory $epoch $flags))
   (let* (($pid (mil-core:next-prog-id))
          ($flags2 (mil:flags-with-prog-id $flags $pid))
          ($ep2 (+ $epoch 1)))
     (MilMetaV1 $name $source $theory $ep2 $flags2)))

; =============================================================================
; IR Item Introspection
; =============================================================================

(: mil:item-kind (-> %Undefined% %Undefined%))
(= (mil:item-kind $item)
   (if (mil-core:is-nonempty-expr $item) (mil-core:car $item) atom))

(: mil:item-name (-> %Undefined% %Undefined%))
(= (mil:item-name $item)
   (if (not (mil-core:is-nonempty-expr $item)) anonymous
       (let ($h $args) (decons-atom $item)
         (if (mil-core:tuple-member $h
               (mil:sort mil:ctor mil:fn mil:space mil:transform mil:whenever
                mil:rewrite mil:equation mil:judgment mil:clause mil:stage
                mil:route mil:foreign-opt-in))
             (if (mil-core:is-nonempty-expr $args) (mil-core:car $args) anonymous)
             $h))))

(: mil:item-plane (-> %Undefined% %Undefined%))
(= (mil:item-plane $item)
   (let $k (mil:item-kind $item)
     (if (mil-core:tuple-member $k (mil:sort mil:ctor mil:app mil:var mil:bvar mil:lit mil:coll mil:bind mil:subst mil:fresh mil:quote mil:drop mil:alpha-eq @ *))
         Plane1
         (if (mil-core:tuple-member $k (mil:fn mil:let mil:if mil:case mil:call mil:arith))
             Plane2
             (if (mil-core:tuple-member $k (mil:space mil:transform mil:await mil:whenever mil:rewrite mil:equation))
                 Plane3
                 (if (mil-core:tuple-member $k (mil:judgment mil:clause mil:query mil:not-query mil:tell mil:check mil:grade mil:select))
                     Plane4
                     (if (mil-core:tuple-member $k (mil:alt mil:demand mil:once mil:atomic mil:budget mil:resume mil:par))
                         Plane5
                         (if (mil-core:tuple-member $k (mil:observe mil:with-evidence mil:stage mil:in mil:route mil:revise))
                             Plane6
                             PlaneUnknown))))))))

(: mil:is-operational-rule? (-> %Undefined% Bool))
(= (mil:is-operational-rule? $item)
   (let $k (mil:item-kind $item)
     (mil-core:tuple-member $k
       (mil:fn mil:transform mil:await mil:whenever mil:rewrite mil:equation mil:clause mil:stage mil:route))))

(: mil:is-operational-item? (-> %Undefined% Bool))
(= (mil:is-operational-item? $item)
   (let $k (mil:item-kind $item)
     (or (mil:is-operational-rule? $item)
         (mil-core:tuple-member $k (mil:judgment mil:space mil:grade mil:select mil:par mil:observe mil:revise)))))

(: mil:count-operational-rules-in (-> %Undefined% Number))
(= (mil:count-operational-rules-in $items)
   (if (not (mil-core:is-nonempty-expr $items)) 0
       (let ($h $t) (decons-atom $items)
         (+ (if (mil:is-operational-rule? $h) 1 0)
            (mil:count-operational-rules-in $t)))))

(: mil:count-operational-items-in (-> %Undefined% Number))
(= (mil:count-operational-items-in $items)
   (if (not (mil-core:is-nonempty-expr $items)) 0
       (let ($h $t) (decons-atom $items)
         (+ (if (mil:is-operational-item? $h) 1 0)
            (mil:count-operational-items-in $t)))))

(: mil:count-kind-in (-> %Undefined% %Undefined% Number))
(= (mil:count-kind-in $kind $items)
   (if (not (mil-core:is-nonempty-expr $items)) 0
       (let ($h $t) (decons-atom $items)
         (+ (if (mil-core:atom-eq (mil:item-kind $h) $kind) 1 0)
            (mil:count-kind-in $kind $t)))))

(: mil:count-operational-rules (-> %Undefined% Number))
(= (mil:count-operational-rules $prog)
   (mil:count-operational-rules-in (mil:program-ir $prog)))

(: mil:count-operational-items (-> %Undefined% Number))
(= (mil:count-operational-items $prog)
   (mil:count-operational-items-in (mil:program-ir $prog)))

(: mil:count-ir-items (-> %Undefined% Number))
(= (mil:count-ir-items $prog)
   (mil-core:tuple-len (mil:program-ir $prog)))
