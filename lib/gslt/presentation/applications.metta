; ---- theories: closures, scopes, evaluation threading the next instance ----
(= (gslt:lookup-theory LNil $path) none)
(= (gslt:lookup-theory (LCons (scoped $p $c) $rest) $path) (if (== $p $path) (some $c) (gslt:lookup-theory $rest $path)))
(= (gslt:lookup-value LNil $name) none)
(= (gslt:lookup-value (LCons (named $n $v) $rest) $name) (if (== $n $name) (some $v) (gslt:lookup-value $rest $name)))
(= (gslt:env-lookup (genv LNil) $key) none)
(= (gslt:env-lookup (genv (LCons (modscope $k $s) $rest)) $key) (if (== $k $key) (some $s) (gslt:env-lookup (genv $rest) $key)))
(= (gslt:env-add (genv $table) $key $scope) (genv (LCons (modscope $key $scope) $table)))
(= (gslt:take $n LNil) LNil)
(= (gslt:take $n (LCons $x $xs)) (if (> $n 0) (LCons $x (gslt:take (- $n 1) $xs)) LNil))
(= (gslt:closure-values LNil $args) LNil)
(= (gslt:closure-values (LCons (pt $n $t $c) $ps) (LCons $v $vs)) (LCons (named $n $v) (gslt:closure-values $ps $vs)))
(= (gslt:value-instances (gvalue $i $e $o $b $d)) $o)
; ---- instances: an argument is an instance of a parameter's theory T when the identity on names is
; a typing morphism from T applied to the argument into the argument, T's equations and rewrites
; among the argument's. The bodies already resolve local variables and
; constants. Keep the whole typed declaration, including binding contexts,
; collection laws, indexed results, guards and judgment ports. Origins and
; display notation live outside the body. An equation can have a different
; name, while rewrite and inference names identify observable steps. ----
(= (gslt:law-body (equation $_name $ctx $ps $l $r $b))
   (law-body $ctx $ps $l $r $b))
(= (gslt:holds-declaration LNil $body) False)
(= (gslt:holds-declaration (LCons (item $o $l $b) $rest) $body)
   (if (or (== $b $body)
         (case (Pt $b $body)
           (((Pt (dequation $e1) (dequation $e2))
             (== (gslt:law-body $e1) (gslt:law-body $e2)))
            ($_ False))))
       True
       (gslt:holds-declaration $rest $body)))
(= (gslt:fits LNil $items) True)
(= (gslt:fits (LCons (item $o $l $b) $rest) $items)
   (if (gslt:holds-declaration $items $b) (gslt:fits $rest $items) False))
; the generic instance of a theory: the theory applied to the generic instances of its parameters'
; theories, (Val VALUE NEXT) or the refusal
(= (gslt:generic-args $env LNil $next) (Args LNil $next))
(= (gslt:generic-args $env (LCons (pt $n $c $closure) $ps) $next)
   (case (gslt:generic-value $env $closure $next)
     (((Val $v $n2) (case (gslt:generic-args $env $ps $n2) (((Args $vs $n3) (Args (LCons $v $vs) $n3)) ($bad $bad))))
      ($refused $refused))))
(= (gslt:generic-value $env (gclosure $tc $tparams $tbody $tkey $tcount) $next)
   (case (gslt:generic-args $env $tparams $next)
     (((Args $vs $n2) (gslt:run-closure $env (gclosure $tc $tparams $tbody $tkey $tcount) $vs $n2))
      ($refused $refused))))
; Check a formal interface in its own generic instance. Its declarations
; never enter the selected application and consume no occurrence numbers.
(= (gslt:instance-of $env $canonical $n $target (gclosure $tc $tparams $tbody $tkey $tcount) $v)
   (if (gslt:member $target (gslt:value-instances $v)) Checked
       (let $refusal (gslt:bad "an argument that is not an instance of its parameter's theory" ($canonical $n $target))
         (case (gslt:generic-value $env (gclosure $tc $tparams $tbody $tkey $tcount) 0)
           (((Val (gvalue $ti $te $to $tb $td) $unused)
             (let (gvalue $i $e $o $b $d) $v
               (if (gslt:fits $ti $i) Checked $refusal)))
            ($error $refusal))))))

(= (gslt:instances-ok $env $canonical LNil LNil) Checked)
(= (gslt:instances-ok $env $canonical (LCons (pt $n $t $c) $ps) (LCons $v $vs))
   (case (gslt:instance-of $env $canonical $n $t $c $v)
     ((Checked (gslt:instances-ok $env $canonical $ps $vs))
      ($bad $bad))))

; (Val VALUE NEXT) or the refusal
(= (gslt:run-closure $env (gclosure $canonical $params $body $key $count) $args $next)
   (if (not (== (gslt:length $args) (gslt:length $params)))
       (gslt:bad "a theory applied to another number of arguments than it takes" ($canonical (gslt:length $params) (gslt:length $args)))
       (case (gslt:instances-ok $env $canonical $params $args)
         ((Checked
           (let $theories (gslt:take $count (gslt:get-or (gslt:env-lookup $env $key) LNil))
             (case (gslt:eval $env (gscope $theories (gslt:closure-values $params $args)) $next $body (+ $next 1))
               (((Val (gvalue $i $e $o $b $d) $n2) (Val (gvalue $i $e (gslt:dedup (LCons $canonical $o)) $b $d) $n2))
                ($bad $bad)))))
          ($bad $bad)))))
(= (gslt:eval $env (gscope $theories $values) $inst $expr $next)
   (case $expr
     (((eref $name)
       ; A name that is no parameter is a theory without parameters: Rho is Rho().
       (case (gslt:lookup-value $values $name)
         (((some $v) (Val $v $next))
          (none
            (case (gslt:lookup-theory $theories (LCons $name LNil))
              (((some $closure) (gslt:run-closure $env $closure LNil $next)) (none (gslt:bad "an unknown name" $name))))))))
      ((eapply $path $args)
       (case (gslt:lookup-theory $theories $path)
         (((some $closure)
           (case (gslt:eval-list $env (gscope $theories $values) $inst $args $next LNil)
             (((Vals $vs $n2) (gslt:run-closure $env $closure $vs $n2)) ($bad $bad))))
          (none (gslt:bad "an unknown theory" (gslt:path-text $path))))))
      ((ejoin $left $right)
       (case (gslt:eval $env (gscope $theories $values) $inst $left $next)
         (((Val $first $n2)
           (case (gslt:eval $env (gscope $theories $values) $inst $right $n2)
             (((Val $second $n3) (case (gslt:join-values $first $second) (((Ok $v) (Val $v $n3)) ($bad $bad))))
              ($bad $bad))))
          ($bad $bad))))
      ((eextend $base $blocks)
       (case (case $base ((none (Val (gslt:empty-value) $next)) ((some $e) (gslt:eval $env (gscope $theories $values) $inst $e $next))))
         (((Val $start $n2) (case (gslt:apply-blocks $inst $start $blocks) (((Ok $v) (Val $v $n2)) ($bad $bad))))
          ($bad $bad))))
      ((elet $name $value $body)
       (case (gslt:eval $env (gscope $theories $values) $inst $value $next)
         (((Val $bound $n2) (gslt:eval $env (gscope $theories (LCons (named $name $bound) $values)) $inst $body $n2))
          ($bad $bad))))
      ((gslt:bad $why $what) (gslt:bad $why $what)))))
(= (gslt:eval-list $env $scope $inst LNil $next $acc) (Vals (gslt:reverse $acc) $next))
(= (gslt:eval-list $env $scope $inst (LCons $e $es) $next $acc)
   (case (gslt:eval $env $scope $inst $e $next)
     (((Val $v $n2) (gslt:eval-list $env $scope $inst $es $n2 (LCons $v $acc))) ($bad $bad))))
