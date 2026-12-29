; Infer input positions from dependencies between the written ports.
; A formal needed by a premise must have come from an earlier return
; or from one of the enclosing rule's inputs. A missing input becomes
; an output. The finite set of possible inputs shrinks to a fixed point.
; The resulting projection only directs search. Every proof is replayed.

(= (gslt:input-ports $name $n)
   (gslt:ports-of $name (gslt:range-from 0 $n)))
(= (gslt:ports-of $name LNil) LNil)
(= (gslt:ports-of $name (LCons $i $rest))
   (LCons (port $name $i) (gslt:ports-of $name $rest)))

(= (gslt:available-inputs LNil) LNil)
(= (gslt:available-inputs (LCons (djudgment $j $types $arity $obs) $rest))
   (gslt:append (gslt:input-ports $j $arity) (gslt:available-inputs $rest)))

; A constraint for each free formal. Bound names are already represented
; by their occurrences in the enclosing scope.
(= (gslt:input-sources $x $j $i LNil) LNil)
(= (gslt:input-sources $x $j $i (LCons $arg $rest))
   (let $tail (gslt:input-sources $x $j (+ $i 1) $rest)
     (if (gslt:member $x (gslt:names $arg)) (LCons (port $j $i) $tail) $tail)))

(= (gslt:needs-of $head $args $port LNil) LNil)
(= (gslt:needs-of $head $args $port (LCons $x $xs))
   (LCons (needs $port (gslt:input-sources $x $head 0 $args))
          (gslt:needs-of $head $args $port $xs)))

(= (gslt:argument-needs $conclusion $bound $name $index LNil) LNil)
(= (gslt:argument-needs ($head $args) $bound $name $index (LCons $x $xs))
   (let $missing (gslt:filter-out (ast:dedup-fast (gslt:names $x)) $bound)
     (gslt:append (gslt:needs-of $head $args (port $name $index) $missing)
       (gslt:argument-needs ($head $args) $bound $name (+ $index 1) $xs))))

; Visit slots in order. A block binds a fresh name or assumes a fact,
; neither of which assigns a formal of the enclosing inference, and that
; a judgment has no answer assigns none either.
(= (gslt:slot-needs $terms $ctx $conclusion $bound LNil) LNil)
(= (gslt:slot-needs $terms $ctx $conclusion $bound (LCons $slot $rest))
   (case $slot
     (((judgment $name $fields)
       (let $args (gslt:inference-patterns $terms $ctx $fields)
         (gslt:append (gslt:argument-needs $conclusion $bound $name 0 $args)
            (gslt:slot-needs $terms $ctx $conclusion (gslt:append (gslt:names-list $args) $bound) $rest))))
      ((absent (judgment $name2 $inputs))
       (gslt:append (gslt:argument-needs $conclusion $bound $name2 0 (gslt:inference-patterns $terms $ctx $inputs))
          (gslt:slot-needs $terms $ctx $conclusion $bound $rest)))
      ((opening $hint $type $body)
       (gslt:slot-needs $terms $ctx $conclusion $bound (gslt:append $body $rest)))
      ((assuming $fact $body)
       (gslt:slot-needs $terms $ctx $conclusion $bound (gslt:append $body $rest)))
      ((proving $op $a $b $lhs $rhs)
       (gslt:slot-needs $terms $ctx $conclusion $bound $rest)))))

(= (gslt:rule-needs $terms LNil) LNil)
(= (gslt:rule-needs $terms (LCons (dinference $label $ctx $slots (judgment $head $args)) $rest))
   (let $conclusion ($head (gslt:inference-patterns $terms $ctx $args))
     (gslt:append (gslt:slot-needs $terms $ctx $conclusion LNil $slots)
        (gslt:rule-needs $terms $rest))))

(= (gslt:unsupported $inputs LNil) LNil)
(= (gslt:unsupported $inputs (LCons (needs $port $sources) $rest))
   (let $tail (gslt:unsupported $inputs $rest)
     (if (gslt:same (gslt:filter-out $sources $inputs) $sources) (LCons $port $tail) $tail)))

(= (gslt:stable-inputs $needs $inputs)
   (let $next (gslt:filter-out $inputs (gslt:unsupported $inputs $needs))
     (if (gslt:same $next $inputs) $inputs (gslt:stable-inputs $needs $next))))

(= (gslt:kept-inputs $inputs $j LNil) LNil)
(= (gslt:kept-inputs $inputs $j (LCons $i $rest))
   (let $tail (gslt:kept-inputs $inputs $j $rest)
     (if (gslt:member (port $j $i) $inputs) (LCons $i $tail) $tail)))
(= (gslt:changed-inputs $inputs LNil) LNil)
(= (gslt:changed-inputs $inputs (LCons (djudgment $j $types $arity $obs) $rest))
   (let* (($tail (gslt:changed-inputs $inputs $rest))
          ($declared (gslt:range-from 0 $arity))
          ($selected (gslt:kept-inputs $inputs $j $declared)))
     (if (or (gslt:same $selected $declared) (not (== $obs ordinary))) $tail
         (LCons ($j (gslt:list-to-tuple $selected)) $tail))))

(= (gslt:flow-choices $lang (gvalue $items $exports $origins $collections $bare))
   (let* (((JudgmentPresentation $modes $rules $families) (gslt:judgment-presentation $items))
          ($declarations (gslt:declaration-bodies $modes))
          ($ports (gslt:read-judgment-ports LNil $declarations))
          ((JudgmentClauses $reading $formations $ordinary $laws) (gslt:judgment-clauses $lang $ports $items $rules))
          ($needs (gslt:rule-needs (gslt:language-terms $lang)
                     (gslt:declaration-bodies (gslt:append $ordinary $laws))))
          ($inputs (gslt:stable-inputs $needs (gslt:available-inputs $declarations))))
     (gslt:list-to-tuple (gslt:changed-inputs $inputs $declarations))))
