; A premise with positive evidence receives a proof argument. A
; negative test asks whether the original relation has *any* answer.
; Its input positions cannot acquire a proof argument. The same issue
; arises for a side condition of an equation or a rewrite.
;
; Take the dependency closure of just these tests and project those
; ordinary modes into a private family. Both families compile together.
; At replay the tests run again on the checked operands in their actual
; lexical context. A suspended test supplies no evidence of absence.

; Formed equations can keep a checked row request deep inside a
; scoped fold. Such a request uses the predicate without proof ports.
(= (proof:guard-roots LNil $more) $more)
(= (proof:guard-roots (LCons $p $ps) $more)
   (let $tail (proof:guard-roots $ps $more)
     (case $p
       (((RuleTest $form) (obligation:asked $form $tail))
        ((opening $_ $_1 $body) (proof:guard-roots $body $tail))
        ((assuming $_2 $body) (proof:guard-roots $body $tail))
        ($other $tail)))))
(= (proof:tests (dinference $_ $_1 $ps $_2))
   (proof:guard-roots $ps (gslt:asked-by (condition:absences $ps))))
(= (proof:tests (equation $_ $_1 $ps $_2 $_3 $_4)) (gslt:asked-by $ps))
(= (proof:tests (rewrite $_ $_1 $ps $_2 $_3 $_4)) (gslt:asked-by $ps))

; User judgment names have no colon. The generated predicates for
; comparisons and negative rewrite guards are already ordinary tests.
(= (proof:private $name) (str:concat "guard:" $name))
(= (proof:test-name $name)
   (if (str:starts-with $name "guard:") True (condition:is-test $name)))
(= (proof:roots LNil $reached) LNil)
(= (proof:roots (LCons $name $more) $reached)
   (let $tail (proof:roots $more $reached)
     (if (and (gslt:member $name $reached) (not (condition:is-test $name))) (LCons $name $tail) $tail)))

(= (proof:route $live $head)
   (if (gslt:member $head $live) (proof:private $head) $head))
(= (proof:local $live True $head $args $inside)
   (assuming (judgment (proof:route $live $head) $args) $inside))
(= (proof:local $live False $head (LCons $proof $args) $inside)
   (let $scope (if (gslt:member $head $live)
                   (LCons (assuming (judgment (proof:private $head) $args) $inside) LNil)
                   $inside)
     (assuming (judgment $head (LCons $proof $args)) $scope)))

; Preserve the scope and the typed fields of a request. Descend only
; into premise positions, so no guest argument can become a command.
(= (proof:rows $live LNil) LNil)
(= (proof:rows $live (LCons $p $rest))
   (LCons (proof:row $live $p) (proof:rows $live $rest)))
(= (proof:row $live (form (LCons (token $head) $args)))
   (let $same (form (LCons (token $head) $args))
     (case ($head $args)
       ((("relation" (LCons (token $j) $terms))
         (form (LCons (token $head) (LCons (token (gslt:written (proof:route $live (parse $j)))) $terms))))
        (("each" (LCons $s (LCons $v (LCons $body LNil))))
         (gslt:ternary-form $head $s $v (proof:row $live $body)))
        (("scope" (LCons $sorts (LCons $body LNil)))
         (gslt:binary-form $head $sorts (proof:row $live $body)))
        (("when" $_) (form (LCons (token $head) (proof:rows $live $args))))
        (($_ (LCons $inside LNil))
         (if (str:ends-with $head ".") (gslt:unary-form $head (proof:row $live $inside)) $same))
        ($_ $same)))))

(= (proof:test $live $private $premise)
   (case $premise
     (((judgment $head $args) (if $private (judgment (proof:route $live $head) $args) $premise))
      ((query $head $args) (query (proof:route $live $head) $args))
      ((RuleTest $form) (RuleTest (proof:row $live $form)))
      ((absent $call) (absent (proof:test $live True $call)))
      ((opening $hint $type $ps) (opening $hint $type (proof:conditions $live $private $ps)))
      ((assuming (judgment $j $fields) $body)
       (proof:local $live $private $j $fields (proof:conditions $live $private $body)))
      ((allof $c $x $part) (allof $c $x (proof:test $live $private $part)))
      ($other $other))))
(= (proof:conditions $live $private LNil) LNil)
(= (proof:conditions $live $private (LCons $p $ps))
   (LCons (proof:test $live $private $p) (proof:conditions $live $private $ps)))

(= (proof:decisions $live LNil) LNil)
(= (proof:decisions $live (LCons (item $origin $label $body) $more))
   (let $tail (proof:decisions $live $more)
     (case $body
       (((djudgment $head $types $n $op)
         (if (gslt:member $head $live)
             (let $j (proof:private $head)
               (LCons (gslt:new-item decisions judgment $j (djudgment $j $types $n $op)) $tail))
             $tail))
        ((dinference $name $ctx $ps (judgment $head $args))
         (if (gslt:member $head $live)
             (let* (($id (proof:private $name))
                    ($rule (dinference $id $ctx (proof:conditions $live True $ps)
                                        (judgment (proof:private $head) $args))))
               (LCons (gslt:new-item decisions inference $id $rule) $tail))
             $tail))
        ($other $tail)))))

(= (proof:wire $live LNil) LNil)
(= (proof:wire $live (LCons (item $origin $label $body) $more))
   (let $decl (case $body
           (((drewrite (rewrite $id $ctx $ps $l $r $spec))
             (drewrite (rewrite $id $ctx (proof:conditions $live True $ps) $l $r $spec)))
            ((dequation (equation $id $ctx $ps $l $r $spec))
             (dequation (equation $id $ctx (proof:conditions $live True $ps) $l $r $spec)))
            ((dinference $id $ctx $ps $goal)
             (dinference $id $ctx (proof:conditions $live False $ps) $goal))
            ($other $body)))
     (LCons (item $origin $label $decl) (proof:wire $live $more))))

(= (proof:include-tests $items $proved)
   (let* (($source (gslt:declared-in $items))
          ($roots (gslt:dedup (gslt:collect-fields proof:tests $source))))
     (if (== $roots LNil) $proved
         (let* (($edges (gslt:str-map-build (gslt:asked-edges $source LNil)))
                ($reached (gslt:leads-to $edges $roots LNil))
                ($names (gslt:judgment-names (gslt:items-of-kind judgment $items)))
                ($live (proof:roots $names $reached)))
           (if (== $live LNil) $proved
               (gslt:append (proof:wire $live $proved) (proof:decisions $live $items)))))))
