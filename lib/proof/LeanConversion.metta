;; Stage LeanConversion's alternatives into the proof service's operation
;; vocabulary. This pass runs on the resolved GSLT, before Transform
;; compilation. Changing the schedule is independent of authorizing a case.
;; Under a lambda the bound argument must be used at the indicated port.
(= (lc:call $op $left $right) (apply $op (LCons $left (LCons $right LNil))))
(= (lc:step $side $head $arg $body)
   (lc:call $side (apply $head (LCons $arg LNil)) (lambda none $body)))
(= (lc:leaf $x $y $node)
   (case $node
     (((apply $op (LCons $a (LCons (lambda $hint $body) LNil)))
        (let* (($abstraction (lc:call $op $a (lambda none $body)))
               ($on-left (lc:call "compare" (bvar 0) $y))
               ($on-right (lc:call "compare" $x (bvar 0)))
               ($cast (lc:call "Change" (lc:call "compare" $y $y) (bvar 0)))
               ($proof (lc:call "Proposition" (lc:call "compare" $x $x) (lambda none $cast))))
          (case $abstraction
            (($proof Proofs)
             ($_other
              (let* (($l (lc:step "Left" "Compute" $x $on-left))
                     ($r (lc:step "Right" "Compute" $y $on-right))
                     ($u (lc:step "Left" "Expose" $x $on-left))
                     ($v (lc:step "Right" "Expose" $y $on-right)))
                (case $abstraction
                  (($l ComputeLeft) ($r ComputeRight) ($u ExposeLeft) ($v ExposeRight)
                   ($unknown Unknown)))))))))
      ($other
       (let* (($parts (lc:call "Congruence" $x $y))
              ($fn (lc:call "FunctionEta" $x $y))
              ($record (lc:call "StructureEta" $x $y)))
         (case $other (($parts Parts) ($fn Functions) ($record Records) ($unknown Unknown))))))))

(= (lc:alternatives $x $y $body $tail)
   (case $body
      (((apply "Either" (LCons $l (LCons $r LNil)))
        (lc:alternatives $x $y $l (lc:alternatives $x $y $r $tail)))
       ($leaf (cons-atom (lc:leaf $x $y $leaf) $tail)))))

; Both questions range over independent inputs. A repeated parameter
; would restrict the question, e.g. to the diagonal alone.
(= (lc:methods $language)
   (case $language
     (((language $name $sorts $terms LNil
        (LCons (rewrite $label (LCons ($x (tbase "Expr")) (LCons ($y (tbase "Expr")) LNil))
                 LNil $pair $body none)
          (LCons (rewrite $other
                   (LCons ($s (tbase "Expr")) (LCons ($t (tbase "Expr")) (LCons ($a (tbase "Expr")) LNil)))
                   LNil $triple $change none)
            LNil)))
       (let* (($lhs (lc:call "compare" (fvar $x) (fvar $y)))
              ($at (apply "atType" (LCons (fvar $s) (LCons (fvar $t) (LCons (fvar $a) LNil)))))
              ($rhs (lc:call "Change" (lc:call "compare" (fvar $s) (fvar $t)) (fvar $a)))
              ($alias (or (== $x $y) (or (== $s $t) (or (== $s $a) (== $t $a))))))
         (if (and (not $alias) (and (== $lhs $pair) (and (== $triple $at) (== $rhs $change))))
             (lc:alternatives (fvar $x) (fvar $y) $body ()) (Unknown))))
      ($bad (Unknown)))))

(= (lc:has $cases $k) (foldl-atom $cases False $hit $c (or $hit (== $c $k))))
(= (lc:pair $cases $left $right)
   (and (lc:has $cases $left) (lc:has $cases $right)))

; A disabled alternative passes its continuation unchanged. This host
; advances the two head searches together, so enabling just one side
; does not enable its partner.
(= (lc:before $name $enabled)
   (definition $name ("branch" "rest") (if $enabled "\"Earlier\"(branch,rest)" "rest")))
(= (lc:method $name $enabled $body)
   (definition $name ("s" "t" "rest") (if $enabled $body "rest")))
(= (lc:notation $cases)
   (let* (($compute (lc:pair $cases ComputeLeft ComputeRight))
          ($expose (lc:pair $cases ExposeLeft ExposeRight))
          ($proof (lc:has $cases Proofs))
          ($eta (lc:pair $cases Functions Records)))
     (if (or (lc:has $cases Unknown) (not (and $expose (lc:has $cases Parts))))
       (gslt:refused "expected known comparisons with structural and unfolding alternatives" $cases)
       (Notation
          ((definition "CheckAt" ("p" "a")
             "\"ChooseType\"(\"SameExpr\"(\"TypeOf\"(p),a),p,\"Convert\"(p,\"Compare\"(\"TypeOf\"(p),a)))")
           (definition "ByParts" ("s" "t") "\"Congruent\"(s,t)")
           (lc:before "ByProof" $proof)
           (lc:before "ByCompute" $compute)
           (lc:method "ComputeHeads" $compute
             "\"Earlier\"(\"Advance\"(\"Principal\"(s),\"Principal\"(t)),rest)")
           (lc:method "ExposeHeads" $expose
             "\"Earlier\"(\"Advance\"(\"Preferred\"(s,t),\"Preferred\"(t,s)),rest)")
           (lc:method "ByEta" $eta
             "\"First\"(\"First\"(\"ExpandEta\"(s,t),\"Reverse\"(\"ExpandEta\"(t,s))),rest)")
           (lc:method "ByUnique" (and $eta $proof)
             "\"First\"(\"UnitEquality\"(s,t),rest)"))))))

(= (lc:compile $program $page $library)
   (case (gslt:read-theory-in $page "" $library)
      (((gslt:theory-document $n $v $blocks)
        (case (gslt:transform-presentation $n $v ())
          (((Presentation $language $named)
            ; Formation must be checked before we discard the sorts
            ; and specialize the operations of the comparison strategy.
            (case (gslt:transform-theory $language $named)
              (((Compiled $_rules $_frames $_text)
                (case (lc:notation (lc:methods $language))
                  (((Notation $defs) (gslt:compile-transform-using-notation $program "" $library $defs))
                   ($bad $bad))))
               ($refusal $refusal))))
           ($error $error))))
       ($failure $failure))))

