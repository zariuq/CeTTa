; Optional measurement of deterministic formation before the ordinary
; higher-order compiler. A successful shortcut returns the complete
; annotation list at its original paths. An undecided site goes through
; the shared choice relation, including all ambiguity and error checks.

(= (gslt:edit-annotation $edit $type)
   (case ($edit $type)
     ((((SortScope $_) (tbase $name))
       (if (== (compiler:type $name) String) $type (fast:ordinary-edit $edit $type)))
      ($other (fast:ordinary-edit $edit $type)))))

(= (fast:fields $lang $context $bound $path $i $types $args)
   (case ($types $args)
     (((LNil LNil) (some LNil))
      (((LCons $type $ts) (LCons $arg $rest))
       (let $slot (gslt:append $path (LCons $i LNil))
         (case (fast:field $lang $context $bound $slot $type $arg)
           (((some $here)
             (case (fast:fields $lang $context $bound $path (+ $i 1) $ts $rest)
               (((some $tail) (some (gslt:append $here $tail))) (none none))))
            (none none)))))
      ($other none))))

(= (fast:constructor $lang $context $bound $path $type $name $args)
   (case (gslt:rules-at-rank (gslt:language-term-index $lang) $name $args)
     (((LCons $only LNil)
       (let (grule $label $result $params $law $_) $only
         (case $law
           (((indexed $_1 $_2 $_3) none)
            ($plain
             (if (not (== $type (tbase $result))) none
               (case (fast:fields $lang $context $bound $path 0 (gslt:argument-types $params) $args)
                 (((some $fields) (some (gslt:constructor-view $only $path $fields)))
                  (none none)))))))))
      ($multiple none))))

(= (fast:body $lang $context $bound $path $type $mode $value)
   (case (gslt:open-abstraction-sort $bound $mode $type)
     (((Opened $local $result)
       (fast:field $lang $context $local (gslt:append $path (LCons 0 LNil)) $result $value))
      (none none))))

(= (fast:field $lang $context $bound $path $type $value)
   (case $value
     (((fvar $name)
       (case (gslt:lookup-type $context $name)
         (((some $actual)
           (if (gslt:same-type $actual $type)
               (some (LCons ($path (FreeSort $type $bound)) LNil)) none))
          (none none))))
      ((bvar $n) (if (gslt:bound-has-type $bound $n $type) (some LNil) none))
      ((lambda $_ $body) (fast:body $lang $context $bound $path $type single $body))
      ((mlambda $arity $_1 $body)
       (fast:body $lang $context $bound $path $type (multi $arity) $body))
      ((apply $name $args)
       (if (== (compiler:type $name) String)
           (fast:constructor $lang $context $bound $path $type $name $args) none))
      ($other none))))

(= (gslt:read-inference-value $mode $lang $context $scope $type $value)
   (case (fast:field $lang $context (gslt:opening-sorts $scope) LNil $type $value)
     (((some $view)
       (if (== $mode source)
           (gslt:explicit-rule-pattern inference $view right (gslt:length $scope) LNil $value)
           (gslt:transform-pattern (formed inference $view) right (gslt:opening-tokens $scope) LNil $value)))
      (none (fast:ordinary-reading $mode $lang $context $scope $type $value)))))
