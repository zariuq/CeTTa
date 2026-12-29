; A path query supplies concrete operands. A binder is an operand as a
; whole. Pulling a proper subterm out of its body could change its scope.
; Each shortcut is checked by the signature's ordinary formation rules.
; Keep the grammar alternatives too, for terms absent from both endpoints.

(= (stage:parts $value)
   (if (and (== (get-metatype $value) Expression) (not (== $value ())))
       (case (gslt:binder-form $value)
         (((some $_) (LCons $value LNil))
          (none
           (case $value
             ((((Free $sort) $name) (LCons $value LNil))
              ($ordinary (let ($head $xs) (decons-atom $value)
                 (gslt:append (gslt:collect-fields stage:parts (gslt:tuple-list $xs))
                              (if (== (get-type $head) String) (LCons $value LNil) LNil)))))))))
       LNil))
(= (stage:seeds $query)
   (case $query
     (((check-proof $claim) (stage:seeds $claim))
      ((read-proof $claim) (stage:seeds $claim))
      ((compatible $claim) (stage:seeds $claim))
      ((prove $s $x $op $y $witness) (stage:seeds (prove $s $x $op $y)))
      ((prove $s $x $op $y)
       (gslt:dedup-append (stage:parts $x) (stage:parts $y)))
      ((reachable $_ $x) (stage:parts $x))
      ((outgoing $_ $x) (stage:parts $x))
      ($other LNil))))

; The free names of this problem are valid at their supplied sorts in
; every subproblem, including below a binder. Do not invent a name as a
; witness to an otherwise uninhabited sort.
(= (stage:offers $n LNil) LNil)
(= (stage:offers $n (LCons $v $rest))
   (let $tail (stage:offers (+ $n 1) $rest)
     (if (and (gslt:closed-data $v) (== (gslt:free-index-depth $v 0) 0))
         (let* (($text (repr $v))
                ($line (case $v
                  ((((Free $sort) $name)
                    (inhabitant:ambient (repr $sort) $text))
                   ($ordinary
                    (gslt:format "(take (inhabitant $s $k)) (make (well (e. empty) $s (e. {}) (@ (* (@apply $k (e. {}))))))" $text $text))))))
           (LCons ((gslt:format "offer.{}" $n) $line) $tail))
         $tail)))

; Give finite suggestions a turn before an unbounded grammar branch.
; The request still has all its original producers. Keeping every
; declaration in front preserves the reader's lexical environment.
(= (stage:priority $text $rows)
   (case (str:find $text "\n(transform ")
     (((TextNotFound $_) (gslt:format "{}\n{}" $text $rows))
      ($i (gslt:format "{}\n{}{}" (str:char-slice $text 0 $i) $rows
             (str:char-slice $text $i (str:char-length $text)))))))
(= (stage:with-operands $text $lang (gvalue $items $_ $_1 $_2 $_3) $query)
   (if (price:has $text "(take (inhabitant ")
       (let* (($samples (stage:offers 0 (stage:seeds $query)))
              ($prefix (image:unused $text "input."))
              ($forms (if (or (== $samples LNil) (price:has $text "(take (well ")) LNil
                        (formation:for $lang $items (formation:carriers $lang ""))))
              ($lines (gslt:step-lines $prefix (gslt:append $samples $forms) LNil)))
         (stage:priority $text (gslt:inference-text $lines)))
       $text))
