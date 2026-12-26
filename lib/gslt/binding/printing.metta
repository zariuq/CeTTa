; ---- a term in the notation of the pattern language, binders by name ----
; The text reads back as the same term. Only binders can have another name,
; and a function that is no variable gets its arguments one after the other.
; A term without such a text is refused with its first part that has none.
(= (gslt:spelled $template $fields)
   (case (gslt:first-refused (gslt:tuple-list $fields))
     (((some $refused) $refused) (none (format-args $template $fields)))))
(= (gslt:first-refused LNil) none)
(= (gslt:first-refused (LCons $field $fields))
   (case $field (((gslt:refused $why $what) (some $field)) ($_ (gslt:first-refused $fields)))))

(= (gslt:fvars LNil) LNil)
(= (gslt:fvars (LCons $n $ns)) (LCons (fvar $n) (gslt:fvars $ns)))
; Whether the notation reads this text as a name. A Transform variable can
; also have the characters ! and ?.
(= (gslt:identifier $name)
   (if (== $name "") False
       (let $points (gslt:tuple-list (str:codepoint-values $name))
         (if (or (gslt:member 33 $points) (gslt:member 63 $points)) False (gslt:display-name $name)))))

; The name of a variable, if the notation reads it as this variable. A
; binder can be hidden by a nearer one with its name.
(= (gslt:variable-name $scope $variable)
   (case $variable
     (((bvar $i)
       (case (gslt:nth $scope $i)
         (((some $x) (if (and (not (== $x "")) (== (gslt:name-at $scope $x) $variable)) (some $x) none))
          (none none))))
      ((fvar $x) (if (gslt:member $x $scope) none (if (gslt:identifier $x) (some $x) none)))
      ($_ none))))
; Names for binders that no free variable of the body has. A binder without
; a name keeps none if it can.
(= (gslt:binder-names LNil $taken) LNil)
(= (gslt:binder-names (LCons $x $xs) $taken)
   (let $name (gslt:unused-binder-name (if (gslt:identifier $x) $x "x") $taken)
     (LCons $name (gslt:binder-names $xs (LCons $name $taken)))))
(= (gslt:binder-names-of $size $hints $taken)
   (if (and (== $hints LNil) (not (gslt:member "" $taken))) LNil
       (gslt:binder-names (if (== $hints LNil) (gslt:replicate $size "" LNil) $hints) $taken)))

(= (gslt:show $p) (gslt:show-at LNil $p))
(= (gslt:show-at $scope $p)
   (case $p
     (((bvar $i) (gslt:get-or (gslt:variable-name $scope $p) (format-args "#{}" ($i))))
      ((fvar $x)
       (if (gslt:member $x $scope) (gslt:refused "a binder has the name of a free variable" $x)
           (gslt:get-or (gslt:variable-name $scope $p) (gslt:formatted "?{}" ((repr $x))))))
      ((apply invoke (LCons $f $args))
       (case (gslt:variable-name $scope $f)
         (((some $name) (gslt:spelled "?{}[{}]" ($name (gslt:show-list $scope $args))))
          (none (gslt:show-applied $scope (gslt:show-at $scope $f) $args)))))
      ((apply open-body (LCons $f $args)) (gslt:show-applied $scope (gslt:show-at $scope $f) $args))
      ((apply (instantiated $l $types) $args)
       (gslt:spelled "{}[{}]({})" ((repr $l) (gslt:show-types $types) (gslt:show-list $scope $args))))
      ((apply $l LNil) (repr $l))
      ((apply $l $args) (gslt:spelled "{}({})" ((repr $l) (gslt:show-list $scope $args))))
      ((lambda $hint $b)
       (case (gslt:binder-names-of 1 (case $hint (((some $x) (LCons $x LNil)) (none LNil))) (gslt:names $b))
         ((LNil (gslt:spelled "^.{}" ((gslt:show-at (LCons "" $scope) $b))))
          ((LCons $name $_) (gslt:spelled "^{}.{}" ($name (gslt:show-at (LCons $name $scope) $b)))))))
      ((mlambda $k $hints $b)
       (case (gslt:binder-names-of $k $hints (gslt:names $b))
         ((LNil (gslt:spelled "^[{}].{}" ($k (gslt:show-at (gslt:replicate $k "" $scope) $b))))
          ($names (gslt:spelled "^[{}].{}" ((gslt:show-list LNil (gslt:fvars $names))
                                            (gslt:show-at (gslt:append (gslt:reverse $names) $scope) $b)))))))
      ((subst $b $v) (gslt:spelled "[{}/#0]{}" ((gslt:show-at $scope $v) (gslt:show-at (LCons "" $scope) $b))))
      ((coll $k $l $rest)
       (let* (((Brackets $open $close) (case $k ((bag (Brackets "{" "}")) (set (Brackets "#{" "}")) (vec (Brackets "[" "]")))))
              ($items (gslt:show-list $scope $l)))
         (case $rest
           ((none (gslt:spelled "{}{}{}" ($open $items $close)))
            ((some $r)
             (if (gslt:identifier $r)
                 (if (== $l LNil) (gslt:spelled "{}...{}{}" ($open $r $close))
                     (gslt:spelled "{}{}, ...{}{}" ($open $items $r $close)))
                 (gslt:refused "the notation has no text for this name of a rest" $r)))))))
      ($other (gslt:refused "the notation of terms has no text for this" $other)))))
(= (gslt:show-applied $scope $function LNil) $function)
(= (gslt:show-applied $scope $function (LCons $p $ps))
   (gslt:show-applied $scope (gslt:spelled "(subst {} {})" ($function (gslt:show-at $scope $p))) $ps))
(= (gslt:show-list $scope LNil) "")
(= (gslt:show-list $scope (LCons $p LNil)) (gslt:show-at $scope $p))
(= (gslt:show-list $scope (LCons $p (LCons $q $qs)))
   (gslt:spelled "{}, {}" ((gslt:show-at $scope $p) (gslt:show-list $scope (LCons $q $qs)))))

(= (gslt:show-type $type)
   (case $type
     (((tbase $name) $name)
      ((tcoll $kind $element) (gslt:spelled "{}({})" ((gslt:collection-type-name $kind) (gslt:show-type $element))))
      ((tfamily $name $arguments) (gslt:spelled "{}({})" ($name (gslt:show-types $arguments))))
      ((tarrow (tmulti (tbase $name)) $result) (gslt:spelled "{}* -> {}" ($name (gslt:show-type $result))))
      ((tarrow (tarrow $_ $_2) $_3) (gslt:refused "the notation has no text for a function of functions" $type))
      ((tarrow $domain $result) (gslt:spelled "{} -> {}" ((gslt:show-type $domain) (gslt:show-type $result))))
      ($other (gslt:refused "the notation of sorts has no text for this" $other)))))
(= (gslt:show-types LNil) "")
(= (gslt:show-types (LCons $type LNil)) (gslt:show-type $type))
(= (gslt:show-types (LCons $type (LCons $next $types)))
   (gslt:spelled "{}, {}" ((gslt:show-type $type) (gslt:show-types (LCons $next $types)))))
