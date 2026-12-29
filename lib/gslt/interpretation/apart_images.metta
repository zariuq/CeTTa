; A schematic derivation may use a structural inequality only when every
; admitted instance keeps it. Read the actual target rule positions and
; local assignments returned by replay. A different proof of the same
; conclusion can require different inequalities. That a judgment has no
; answer at the formals of an inference says nothing of its other instances.

(= (apart:sites $language $ports $i LNil) LNil)
(= (apart:sites $language $ports $i (LCons (item $_ $_2 (dinference $_3 $ctx $ps $_4)) $rest))
   (let* (($guards (gslt:image-apartness $ps))
          ($tail (apart:sites $language $ports (+ $i 1) $rest)))
     (if (== (condition:absences $ps) LNil)
         (if (== $guards LNil) $tail
             (LCons ($i (gslt:read-judgment-premises unique $language $ports $ctx LNil $guards)) $tail))
         (LCons ($i absence) $tail))))
(= (apart:rests-on-absence (Obligations $table $_ $_2 $_3) $instances)
   (apart:some-absence $table (gslt:receipt-fields instances $instances)))
(= (apart:some-absence $table LNil) False)
(= (apart:some-absence $table (LCons (instance $pos $site $bindings) $rest))
   (if (== (gslt:lookup-type $table $site) (some absence)) True (apart:some-absence $table $rest)))

; Work with the compiler's rendered checks so that actual constructor
; choices, argument order and local scopes agree with the replayed row.
; Only a quoted label is read as a constructor. Other syntax stays data.
(= (apart:operand $env (token $word))
   (if (str:starts-with $word "$")
       (let $name (str:byte-slice $word 1 (str:byte-length $word))
         (gslt:get-or (gslt:lookup-type $env $name) (gslt:bad "unresolved guard operand" $name)))
       (if (or (str:starts-with $word "\"") (== $word "@apply")) (parse $word) (LiteralToken $word))))
(= (apart:operand $env (form $nodes)) (gslt:list-to-tuple (apart:operands $env $nodes)))
(= (apart:operands $env LNil) LNil)
(= (apart:operands $env (LCons $node $more))
   (LCons (apart:operand $env $node) (apart:operands $env $more)))

(= (apart:pairs $env $depth LNil) LNil)
(= (apart:pairs $env $depth (LCons $check $rest))
   (let $tail (apart:pairs $env $depth $rest)
     (case $check
       (((form (LCons (token "check") (LCons
            (form (LCons (token "apart") (LCons $a (LCons $b LNil)))) LNil)))
         (LCons (Guard (apart:operand $env $a) (apart:operand $env $b)) $tail))
        ((form (LCons (token "fresh") (LCons (form (LCons (token $slot) $_)) $body)))
         (let* (($name (str:byte-slice $slot 1 (str:byte-length $slot)))
                ($inner (LCons ($name (LocalOpening $depth)) $env)))
           (gslt:append (apart:pairs $inner (+ $depth 1) $body) $tail)))
        ($other (LCons (gslt:bad "unread structural check" $other) $tail))))))

; The free-constructor fragment admits ordinary structural unification.
; Each observer formal is one unknown. Local eigenvariables are fresh
; for those unknowns. Give every unsupported subterm its own unrestricted
; variable: it can coincide with any value, even a local eigenvariable.
(= (apart:rigid $terms $head $args)
   (if (== (get-type $head) String)
       (case (gslt:rule-of $head $terms)
         (((some (grule $f $sort $params none $repr))
           (and (== (gslt:length $params) (gslt:length $args))
                (gslt:is-none (gslt:bare-carrier (grule $f $sort $params none $repr)))))
          ($other False)))
       False))
(= (apart:term (World $terms $names $local) $path $v)
   (case $v
     (((LocalOpening $slot) (Eigen (opening $slot) 1))
      ($other
       (if (gslt:member $v $names) (LVar (formal $v) 0)
         (if (gslt:member $v $local) (Eigen (binding $v) 1)
           (if (and (== (get-metatype $v) Expression) (not (== $v ())))
               (let* ((($f $tuple) (decons-atom $v)) ($args (gslt:tuple-list $tuple)))
                 (if (apart:rigid $terms $f $args)
                     (apply $f (apart:args (World $terms $names $local) $path 0 $args))
                     (LVar (unknown $path) 1)))
               (LVar (unknown $path) 1))))))))
(= (apart:args $world $path $index LNil) LNil)
(= (apart:args $world $path $index (LCons $arg $rest))
   (LCons (apart:term $world (child $path $index) $arg)
          (apart:args $world $path (+ $index 1) $rest)))

; If the target sides could coincide, their assignment would factor
; through this unifier. It cannot then identify a required source pair.
; A direct use (or reversal) of the very same check also suffices.
(= (apart:excluded $world $subst $x $y LNil) False)
(= (apart:excluded $world $subst $x $y (LCons (Guard $a $b) $rest))
   (if (or (gslt:same ($x $y) ($a $b)) (gslt:same ($x $y) ($b $a))) True
       (if (== (logic:walk-deep $subst (apart:term $world required-left $a))
               (logic:walk-deep $subst (apart:term $world required-right $b))) True
           (apart:excluded $world $subst $x $y $rest))))
(= (apart:entailed $world $given (Guard $a $b))
   (case (logic:unify (apart:term $world tested-left $a) (apart:term $world tested-right $b) LNil 0)
     ((Fail True)
      ((OkS $subst $_) (apart:excluded $world $subst $a $b $given)))))
(= (apart:all $world $given LNil) True)
(= (apart:all $world $given (LCons $claim $rest))
   (if (apart:entailed $world $given $claim) (apart:all $world $given $rest) False))

; A recovered argument can be a lambda whose application reopens the
; caller's value. Use the same native binder operation as proof replay.
(= (apart:normalize $pairs $profile)
   (if (gslt:is-none (gslt:bad-in $pairs))
       (if (== $pairs LNil) (Ok LNil) (gslt:normalize-equation-term $pairs 0 $profile))
       none))

(= (apart:visits $table $terms $names $given $nodes $profile LNil) True)
(= (apart:visits $table $terms $names $given $nodes $profile (LCons (instance $pos $site $bindings) $rest))
   (let $ok (case (gslt:lookup-type $table $site)
         ((none True)
          ((some $guards)
           (let* (((some $node) (gslt:nth $nodes (- $pos 1)))
                  ($context (gslt:proof-context (gslt:proof-sequent $node)))
                  ($local (gslt:proof-bound-names (gslt:receipt-fields context $context)))
                  ($needed (apart:pairs (gslt:tuple-list $bindings) 0 $guards)))
             (case (apart:normalize $needed $profile)
               (((Ok $pairs) (apart:all (World $terms $names $local) $given $pairs))
                ($unsupported False)))))))
     (if $ok (apart:visits $table $terms $names $given $nodes $profile $rest) False)))

(= (apart:stable (Obligations LNil $_ $_2 $_3) $proof $instances $profile) True)
(= (apart:stable (Obligations (LCons $first $tail) $terms $context $checks) $proof $instances $profile)
   (let* (($nodes (gslt:receipt-fields derivation $proof))
          ((LCons (inference $_ $_2 (fresh $start $count) $_3 $_4 $_5) $_6) (gslt:reverse $nodes))
          ($names (gslt:scope-name-list $start $count))
          ($variables (gslt:inference-names $context)))
     (if (== (gslt:length $variables) $count)
         (let $given (apart:pairs (gslt:scope-zip $variables $names) 0 $checks)
           (case (apart:normalize $given $profile)
             (((Ok $pairs) (apart:visits (LCons $first $tail) $terms $names $pairs $nodes $profile
                             (gslt:receipt-fields instances $instances)))
              ($unsupported False))))
         False)))
