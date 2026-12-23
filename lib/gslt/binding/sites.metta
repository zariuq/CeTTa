; Name resolution and capture inference use the same positions. A named
; site keeps the telescope. A spine needs only its depth.
(= (gslt:sites $side $names $path $p)
   (scope:locate (ByName $side $names) $path $p))
(= (gslt:spine-occurrences $side $path $depth $p)
   (scope:locate (ByDepth $side $depth) $path $p))
(= (scope:locate $view $path $p)
   (ast:fold-addressed scope:located scope:under scope:field scope:opaque (At $view $path ordinary) $p))

(= (scope:bind (ByDepth $side $d) $kind $hint)
   (ByDepth $side (ast:depth-push $d $kind $hint)))
(= (scope:bind (ByName $side $ns) single $hint) (ByName $side (LCons $hint $ns)))
(= (scope:bind (ByName $side $ns) subst none) (ByName $side (LCons none $ns)))
(= (scope:bind (ByName $side $ns) (multi $k) $hints)
   (let $slots (if (== (gslt:length $hints) $k) (gslt:reverse (gslt:somes $hints))
                  (gslt:replicate $k none LNil))
     (ByName $side (gslt:append $slots $ns))))
(= (scope:under (At $view $path $_role) $kind $hint)
   (At (scope:bind $view $kind $hint) (gslt:append $path (LCons 0 LNil)) ordinary))
(= (scope:field (At $view $path $_role) $parent $i)
   (At $view (gslt:append $path (LCons $i LNil))
       (if (and (== $parent (operator invoke)) (== $i 0)) explicit ordinary)))

; An explicitly applied head already supplies its argument spine.
(= (scope:use (At (ByName $side $names) $path $role) $x)
   (if (and (== $role explicit) (== $side support))
       (LCons (site $x explicit $path LNil) LNil)
       (if (and (not (== $role remainder)) (gslt:member (some $x) $names)) LNil
           (LCons (site $x $side $path $names) LNil))))
(= (scope:use (At (ByDepth $side $depth) $path $role) $x)
   (let $used (if (and (== $role explicit) (== $side implicit)) 0 $depth)
     (LCons (spine $x $side $path $used) LNil)))

(= (scope:opaque $_scope $_value) LNil)
(= (scope:located (At $view $path $role) $node)
   (case $node
     (((fvar $x) (scope:use (At $view $path $role) $x))
      ((apply $_op $xss) (ast:list-concat-onto $xss LNil))
      ((lambda $_hint $xs) $xs)
      ((mlambda $_k $_hints $xs) $xs)
      ((subst $body $value) (gslt:append $body $value))
      ((coll $_kind $xss none) (ast:list-concat-onto $xss LNil))
      ((coll $_kind $xss (some $name))
       (let $end (gslt:append $path (LCons (gslt:length $xss) LNil))
         (ast:list-concat-onto $xss (scope:use (At $view $end remainder) $name))))
      ($other LNil))))

(= (gslt:somes LNil) LNil)
(= (gslt:somes (LCons $n $ns)) (LCons (some $n) (gslt:somes $ns)))
(= (gslt:site-name (site $n $side $path $names)) $n)
(= (gslt:first-site $name LNil) none)
(= (gslt:first-site $name (LCons (site $n $side $path $names) $rest))
   (if (== $n $name) (some (site $n $side $path $names)) (gslt:first-site $name $rest)))
(= (gslt:site-names LNil) LNil)
(= (gslt:site-names (LCons $s $ss)) (LCons (gslt:site-name $s) (gslt:site-names $ss)))

; A freshness test has one name. A rule parameter remains free.
; Otherwise it can name a slot at which a variable of the subject
; was supplied. Siblings and results do not introduce that variable.
; Equations allow a capture from either side.
(= (gslt:reply-sites LNil) LNil)
(= (gslt:reply-sites (LCons $p $ps))
   (let $sites (case $p
          (((query $r $args) (gslt:sites support LNil LNil (apply $r $args)))
           ((step $s $t) (gslt:sites support LNil LNil $t))
           ((path $s $t) (gslt:sites support LNil LNil $t))
           ((scoped $b $k $s $t) (gslt:sites support LNil LNil $t))
           ((scoped-path $b $i $o $s $t) (gslt:sites support LNil LNil $t))
           ($other LNil)))
     (gslt:append $sites (gslt:reply-sites $ps))))

; Each enclosing abstraction of a subject supplies one argument, from
; the outside in. Its spelling can be changed without exposing a slot.
(= (gslt:site-binds $x $y $depth $sites)
   (case (gslt:first-site $y $sites)
     (((some (site $n $side $path $names))
       (gslt:member (some $x) (gslt:take (- (gslt:length $names) $depth) $names)))
      (none False))))

(= (gslt:exposed $x LNil $left $right) LNil)
(= (gslt:exposed $x (LCons (site $n $side $path $locals) $sites) $left $right)
   (let* (($depth (gslt:length $locals)) ($rest (gslt:exposed $x $sites $left $right)))
     (if (and (not (== $side explicit))
              (or (gslt:site-binds $x $n $depth $left) (gslt:site-binds $x $n $depth $right)))
         (LCons $n $rest) $rest)))

(= (gslt:guarded-slots $formals ($left $other $premises) $x $subject)
   (if (gslt:member $x $formals) LNil
       (let* (($sites (gslt:sites support LNil LNil $subject))
              ($captures (gslt:sites support LNil LNil $left))
              ($additional (gslt:reply-sites $premises))
              ($right (case $other (((some $term) (gslt:sites support LNil LNil $term)) (none LNil)))))
         (gslt:exposed $x $sites (gslt:append $captures $additional) $right))))

(= (gslt:resolve-premises $ls $bound $clause LNil) LNil)
(= (gslt:resolve-premises $ls $bound $clause (LCons $p $ps))
   (let $scope (case $p
                 (((fresh $name $t) (if (== (gslt:guarded-slots $bound $clause $name $t) LNil)
                                      $bound (LCons $name $bound)))
                  ($other $bound)))
     (LCons (gslt:resolve-premise $ls $scope $p) (gslt:resolve-premises $ls $bound $clause $ps))))
(= (gslt:resolve-decl $ls $decl)
   (case $decl
     (((equation $n $c $ps $l $r $b)
       (let $formals (gslt:context-names $c)
         (equation $n $c (gslt:resolve-premises $ls $formals ($l (some $r) $ps) $ps) (gslt:resolve $ls $formals $l) (gslt:resolve $ls $formals $r) $b)))
      ((rewrite $n $c $ps $l $r $b)
       (let $formals (gslt:context-names $c)
         (rewrite $n $c (gslt:resolve-premises $ls $formals ($l none $ps) $ps) (gslt:resolve $ls $formals $l) (gslt:resolve $ls $formals $r) $b)))
      ($other $other))))
(= (gslt:resolve-decls $ls LNil) LNil)
(= (gslt:resolve-decls $ls (LCons $r $rs)) (LCons (gslt:resolve-decl $ls $r) (gslt:resolve-decls $ls $rs)))
