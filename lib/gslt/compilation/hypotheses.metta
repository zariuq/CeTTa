; A judgment needs a context port if it can be called within a local
; block and can reach a family of local facts. Public calls always start
; with an empty context. Unrelated declarations keep their own ports.
;
; A local fact contains every operand, including any proof operand.
; It is available only in the block which introduced it. Going under
; another binder weakens the captured operands by one, as usual.

(= (hyp:prefix $p $names)
   (if (gslt:rule-prefix-used $p $names)
       (hyp:prefix (str:concat $p "_") $names) $p))
(= (hyp:labels LNil) LNil)
(= (hyp:labels (LCons (item $o (lbl $kind $name) $b) $rest))
   (LCons $name (hyp:labels $rest)))

; Use the same calls as stratification. The forward walk starts just
; inside each block. The reverse walk starts at the assumed families.
; Both walks include negative calls and close over recursive clauses.
(= (hyp:inside LNil) LNil)
(= (hyp:inside (LCons $first $rest))
   (let $tail (hyp:inside $rest)
     (case $first
       (((opening $hint $type $ps) (gslt:append (hyp:inside $ps) $tail))
        ((assuming $fact $ps) (gslt:append (gslt:asked-by $ps) $tail))
        ($_ $tail)))))
(= (hyp:roots (dinference $n $vs $ps $goal)) (hyp:inside $ps))
(= (hyp:reverse LNil) LNil)
(= (hyp:reverse (LCons ($from $to) $rest))
   (LCons ($to $from) (hyp:reverse $rest)))
(= (hyp:live $used $rules $edges)
   (let* (($roots (gslt:collect-fields hyp:roots $rules))
          ($local (gslt:leads-to (gslt:str-map-build $edges) $roots LNil))
          ($reads (gslt:leads-to (gslt:str-map-build (hyp:reverse $edges)) $used LNil)))
     (gslt:shared-names $local $reads)))

; A registered family can acquire a checked line whose premises
; reference any other declared family. Preserve that possible edge
; only in an open interface. Closed programs use their exact call graph.
(= (hyp:interface $open $ports $used $rules $edges)
   (if (== $used LNil) LNil
       (if $open (gslt:port-roots $ports) (hyp:live $used $rules $edges))))

(= (hyp:call $p $g (judgment $head $args))
   (judgment (gslt:format "{}call_{}" $p $head) (LCons $g $args)))
(= (hyp:fact $p (judgment $head $args))
   (apply (gslt:format "{}fact_{}" $p $head) $args))
(= (hyp:route $p $live $g (judgment $head $args))
   (let $call (judgment $head $args)
     (if (gslt:member $head $live) (hyp:call $p $g $call) $call)))

; The guard of a focus uses the same context and port order as an
; inference. Its arguments have already been read at their sorts.
(= (hyp:focus-call $p $live $stack $j $args)
   (let (judgment $head $fields) (hyp:route $p $live $stack (judgment $j $args))
     (gslt:premise-call (form (LCons (token $head) $fields)))))

(= (hyp:proof $p $live $g $op $a $b $x $y)
   (let $relation (if (and (gslt:member "~>" $live)
                        (and (not (== $op "/=")) (not (== $g (apply (str:concat $p "Empty") LNil)))))
                     (UsingFacts $op (tbase (str:concat $p "Context")) $g) $op)
     (proving $relation $a $b $x $y)))

; A latent field f[x] under fresh would become f(env.first, env.second)
; after packing the surrounding binders. Instead let the child see one
; slot over env, then compare it with f[x] in the original telescope.
; The two sides of the comparison have the same lexical depth.
(= (hyp:variables LNil) LNil)
(= (hyp:variables (LCons $name $rest)) (LCons (str:concat "$" $name) (hyp:variables $rest)))
(= (hyp:latent $pending $names (token $_)) LNil)
(= (hyp:latent $pending $names (form $fields))
   (case $fields
     (((LCons (token "@apply") (LCons (token $x) $args))
       (if (and (gslt:member $x $pending) (gslt:all-member $args $names))
           (LCons (form $fields) LNil) LNil))
      ((LCons (token "@rest") $_) LNil)
      ($other (hyp:latents $pending $names $fields)))))
(= (hyp:latents $pending $names LNil) LNil)
(= (hyp:latents $pending $names (LCons $x $xs))
   (gslt:append (hyp:latent $pending $names $x) (hyp:latents $pending $names $xs)))
(= (hyp:replace-fields $values $slots LNil) LNil)
(= (hyp:replace-fields $values $slots (LCons $x $xs))
   (LCons (hyp:replace-field $values $slots $x) (hyp:replace-fields $values $slots $xs)))
(= (hyp:replace-field $values $slots (token $name)) (token $name))
(= (hyp:replace-field $values $slots (form $fields))
   (case (gslt:index-of (form $fields) $values 0)
     (((some $i) (gslt:at $slots $i))
      (none (form (hyp:replace-fields $values $slots $fields))))))
(= (hyp:inputs $pending $e $names $stem $given)
   (if (or (== $pending LNil) (== $names (LCons $e LNil))) (Held $given LNil LNil)
       (let $terms (gslt:dedup (hyp:latents $pending (gslt:tokens $names) $given))
         (if (== $terms LNil) (Held $given LNil LNil)
             (let* (($prefix (str:concat $stem "held_"))
                    ($slots (gslt:reply-fields $prefix (token "env") $terms))
                    ($recovered (gslt:reply-fields $prefix (gslt:package $names) $terms)))
               (Held (hyp:replace-fields $terms $slots $given) $terms $recovered))))))

(= (hyp:premises $p $live $g LNil) LNil)
(= (hyp:premises $p $live $g (LCons $first $ps))
   (let $tail (hyp:premises $p $live $g $ps)
     (case $first
       (((judgment $j $args)
         (LCons (hyp:route $p $live $g $first) $tail))
        ((opening $hint $type $inside)
         (LCons (opening $hint $type (hyp:premises $p $live (gslt:lift-pattern 0 1 $g) $inside)) $tail))
        ((assuming (judgment $head $values) $inside)
         (let $inner (if (gslt:member $head $live)
                       (apply (str:concat $p "Push")
                         (LCons (hyp:fact $p (judgment $head $values)) (LCons $g LNil))) $g)
           (gslt:append (hyp:premises $p $live $inner $inside) $tail)))
        ((absent $asked) (LCons (absent (hyp:route $p $live $g $asked)) $tail))
        ((onceof $asked2) (LCons (onceof (hyp:route $p $live $g $asked2)) $tail))
        ((collecting $all $each $asked3) (LCons (collecting $all $each (hyp:route $p $live $g $asked3)) $tail))
        ((RuleTest $form)
         (if (== (gslt:shared-names $live (obligation:asked $form LNil)) LNil)
             (LCons $first $tail)
             (LCons (RuleTest (UnderFacts (tbase (str:concat $p "Context")) $g $form)) $tail)))
        ((proving $relation $s $t $x $y) (LCons (hyp:proof $p $live $g $relation $s $t $x $y) $tail))
        ($other (LCons (gslt:bad "malformed premise in a hypothetical judgment" $other) $tail))))))

(= (hyp:sort $name) (gslt:new-item assumptions sort $name (dsort $name none)))
(= (hyp:relation $name $types $in)
   (gslt:new-item assumptions judgment $name
      (djudgment $name (PortTelescope LNil $types) $in ordinary)))
(= (hyp:rule $name $vars $premises $goal)
   (gslt:new-item assumptions inference $name (dinference $name $vars $premises $goal)))
; Only free indices of families contribute parameters. The variable
; bound by a dependent product is already a bound index in its body.
(= (gslt:sort-names-in $type)
   (case $type
     (((tbase $sort) (if (== (get-metatype $sort) Expression) (gslt:names $sort) LNil))
      ((tpi $_ $arg $body) (gslt:append (gslt:sort-names-in $arg) (gslt:sort-names-in $body)))
      ((tarrow $arg $body) (gslt:append (gslt:sort-names-in $arg) (gslt:sort-names-in $body)))
      ((tfamily $_ $args) (gslt:collect-fields gslt:sort-names-in $args))
      ((tcoll $_ $arg) (gslt:sort-names-in $arg))
      ((tmulti $arg) (gslt:sort-names-in $arg)))))
(= (gslt:telescope-codes LNil) LNil)
(= (gslt:telescope-codes (LCons ($name $type) $rest))
   (LCons (gslt:pattern-sort (scheme:image-code none $type)) (gslt:telescope-codes $rest)))
(= (gslt:proof-operation $label $sort $part)
   (let* (($names (gslt:context-names $part))
          ($codes (gslt:telescope-codes $part))
          ($plain (== (gslt:collect-fields gslt:sort-names-in (scheme:values $part)) LNil)))
     (dterm (grule $label $sort (gslt:indexed-params $names $codes)
              (if $plain none (indexed $names $codes $sort)) bare))))

(= (hyp:op $op $sort $vars)
   (gslt:new-item assumptions term $op (gslt:proof-operation $op $sort $vars)))

; A local fact may itself be a request to infer an operand, such as a
; function applied to a newly bound variable. Return it before unifying
; in that case. Closed facts can be matched directly at the lookup site.
(= (hyp:open-facts LNil) False)
(= (hyp:open-facts (LCons $first $rest))
   (if (case $first
         (((opening $_ $_1 $ps) (hyp:open-facts $ps))
          ((assuming (judgment $_2 $args) $ps)
           (or (not (== (gslt:names-list $args) LNil)) (hyp:open-facts $ps)))
          ($_3 False)))
       True (hyp:open-facts $rest)))
(= (hyp:lookup-inputs LNil) 2)
(= (hyp:lookup-inputs (LCons (dinference $_ $_1 $ps $_2) $rest))
   (if (hyp:open-facts $ps) 1 (hyp:lookup-inputs $rest)))

; Lookup only inspects the local facts. Asking the original judgment
; recursively at a shorter context would duplicate ordinary derivations.
; Descending only makes sense when there is another fact below it.
(= (hyp:header $p $inputs $tail)
   (let* (($ctx (str:concat $p "Context")) ($fact (str:concat $p "Fact"))
          ($empty (str:concat $p "Empty")) ($push (str:concat $p "Push"))
          ($get (str:concat $p "lookup"))
          ($g (tbase $ctx)) ($f (tbase $fact))
          ($fields (LCons ("h" $f) (LCons ("g" $g) LNil)))
          ($stack (apply $push (LCons (fvar "h") (LCons (fvar "g") LNil))))
          ($here (judgment $get (LCons $stack (LCons (fvar "h") LNil))))
          ($inner (apply $push (LCons (fvar "q") (LCons (fvar "g") LNil))))
          ($both (apply $push (LCons (fvar "h") (LCons $inner LNil))))
          ($there (judgment $get (LCons $both (LCons (fvar "v") LNil))))
          ($seek (judgment $get (LCons $inner (LCons (fvar "v") LNil)))))
     (gslt:append
       (gslt:tuple-list
         ((hyp:sort $ctx) (hyp:sort $fact)
          (hyp:op $empty $ctx LNil) (hyp:op $push $ctx $fields)
          (hyp:relation $get (LCons $g (LCons $f LNil)) $inputs)
          (hyp:rule (str:concat $p "Here") $fields LNil $here)
          (hyp:rule (str:concat $p "There") (LCons ("v" $f) (LCons ("q" $f) $fields)) (LCons $seek LNil) $there)))
       $tail)))

(= (hyp:assumption $p $vs $claim $tail)
   (let* (($ctx (str:concat $p "Context")) ($fact (str:concat $p "Fact"))
          ((judgment $head $_) $claim)
          ($taken (gslt:context-names $vs))
          ($h (gslt:unused-binder-name "h" $taken))
          ($g (gslt:unused-binder-name "g" (LCons $h $taken)))
          ($stack (apply (str:concat $p "Push") (LCons (fvar $h) (LCons (fvar $g) LNil))))
          ($vars (LCons ($h (tbase $fact)) (LCons ($g (tbase $ctx)) $vs)))
          ($premise (judgment (str:concat $p "lookup")
                      (LCons $stack (LCons (hyp:fact $p $claim) LNil)))))
     (LCons (hyp:op (gslt:format "{}fact_{}" $p $head) $fact $vs)
       (LCons (hyp:rule (gslt:format "{}Given_{}" $p $head)
                $vars (LCons $premise LNil) (hyp:call $p $stack $claim))
         $tail))))

; The extra context port precedes the complete original telescope. In a
; dependent judgment later fields keep referring to the original names.
(= (hyp:extend $ctx (PortTelescope LNil $types))
   (PortTelescope LNil (LCons (tbase $ctx) $types)))
(= (hyp:extend $ctx (PortTelescope (LCons $x $xs) $types))
   (let $names (LCons $x $xs)
     (PortTelescope (LCons (gslt:unused-binder-name "context" $names) $names) (LCons $ctx $types))))

(= (hyp:judgment $p $used $origin $label $head $ports $n $observation $tail)
   (let* (($vs (condition:formals $ports))
          ($claim (judgment $head (gslt:conversion-variables $vs)))
          ($call (hyp:call $p (apply (str:concat $p "Empty") LNil) $claim))
          ($local (gslt:format "{}call_{}" $p $head))
          ($inside (hyp:extend (str:concat $p "Context") $ports))
          ($more (if (gslt:member $head $used) (hyp:assumption $p $vs $claim $tail) $tail)))
     (LCons (item $origin $label (djudgment $head $ports $n ordinary))
       (LCons (gslt:new-item assumptions judgment $local (djudgment $local $inside (+ 1 $n) $observation))
         (LCons (hyp:rule (gslt:format "{}Start_{}" $p $head) $vs (LCons $call LNil) $claim)
           $more)))))

(= (hyp:inference $p $live $name $vs $ps (judgment $j $args))
   (let $claim (judgment $j $args)
     (if (gslt:member $j $live)
       (let* (($g (gslt:unused-binder-name "context" (gslt:context-names $vs)))
              ($vars (LCons ($g (tbase (str:concat $p "Context"))) $vs)))
         (dinference $name $vars (hyp:premises $p $live (fvar $g) $ps)
           (hyp:call $p (fvar $g) $claim)))
       (dinference $name $vs
         (if (== (gslt:local-judgments $ps) LNil) $ps
             (hyp:premises $p $live (apply (str:concat $p "Empty") LNil) $ps))
         $claim))))

; A computed judgment has no written inferences. Its private clause
; asks the same typed premise as an explicit conversion or step caller.
; Initial telescope fields still provide the indices of both endpoints.
(= (hyp:computed $p $used $live $origin $label $j $ports $n $op $tail)
   (let* (($vs (condition:formals $ports))
          ($args (gslt:conversion-variables $vs))
          (($_ (LCons ($x $s) (LCons ($y $t) LNil))) (gslt:cut (- $n 1) $vs))
          ($name (gslt:format "{}Step_{}" $p $j))
          ($ps (LCons (proving $op $s $t (fvar $x) (fvar $y)) LNil))
          ($body (hyp:inference $p $live $name $vs $ps (judgment $j $args))))
     (hyp:judgment $p $used $origin $label $j $ports $n ordinary
       (LCons (gslt:new-item assumptions inference $name $body) $tail))))

(= (hyp:declarations $p $used $live LNil) LNil)
(= (hyp:declarations $p $used $live (LCons (item $origin $label $decl) $items))
   (let* (($tail (hyp:declarations $p $used $live $items))
          ($unchanged (LCons (item $origin $label $decl) $tail)))
     (case $decl
       (((djudgment $j $ports $n $observation)
         (if (not (gslt:member $j $live)) $unchanged
           (if (gslt:plain-observation $observation)
             (hyp:judgment $p $used $origin $label $j $ports $n $observation $tail)
             (hyp:computed $p $used $live $origin $label $j $ports $n $observation $tail))))
        ((dinference $name $vs $premises $claim)
         (LCons (item $origin $label (hyp:inference $p $live $name $vs $premises $claim)) $tail))
        ($other $unchanged)))))

; A projection such as proof-as-input chooses ports on the public
; judgment. Its private call receives the context as an additional input.
(= (hyp:shift-ports LNil) LNil)
(= (hyp:shift-ports (LCons $i $tail))
   (LCons (+ $i 1) (hyp:shift-ports $tail)))

(= (hyp:observations $prefix $live LNil) LNil)
(= (hyp:observations $prefix $live (LCons ($j $ports) $rest))
   (let $next (hyp:observations $prefix $live $rest)
     (LCons ($j $ports)
       (if (gslt:member $j $live)
           (let* (($head (gslt:format "{}call_{}" $prefix $j))
                  ($shifted (gslt:list-to-tuple (LCons 0 (hyp:shift-ports (gslt:tuple-list $ports))))))
             (LCons ($head $shifted) $next)) $next))))

; Formation equations have already been split from structural equations.
; They ask the diagonal judgments and their guards just like other rules.
(= (hyp:lower $layers (CheckedJudgments (language $name $types $terms $equations $rules) $forms $ports
                              $goals $laws $ordinary $sig $used $projected)
              (gvalue $items $ex $os $cs $nt) $observations)
   (let* (($p (hyp:prefix "Local_" (hyp:labels $items)))
          ($calls (gslt:declaration-bodies (gslt:append $ordinary $laws)))
          ($declared (gslt:append $equations (gslt:append $rules $calls)))
          ($edges (gslt:asked-edges $declared (gslt:computed-edges $ports)))
          ($live (hyp:interface (not (== (gslt:items-of-kind registry $items) LNil)) $ports $used $calls $edges))
          ($decls (hyp:declarations $p $used $live $items))
          ($out (if (== $live LNil) $decls (hyp:header $p (hyp:lookup-inputs $calls) $decls)))
          ($support (case (literal:raw $types)
                     (((Supported $_ $sorts $roots) (Supply $sorts $roots)) ($plain LNil)))))
     (case (gslt:bad-in $out)
       (((some $bad) (gslt:diagnostic $bad))
        (none (case (gslt:check-items $out)
                (((Ok $value)
                  (let $language (gslt:language-of $name (gvalue $value $ex $os $cs $nt))
                    (case (gslt:bad-in $language)
                      (((some $bad) (gslt:diagnostic $bad))
                       (none (hyp:goals $p $live $value
                               (gslt:check-declarations-in $layers (gslt:supported $language $support)
                                 $value (hyp:observations $p $live $observations))))))))
                 ($bad (gslt:diagnostic $bad)))))))))

; Only the executable compiler needs the local calling convention.
; The source declarations and their checked observations keep their names.
(= (hyp:goals $p $live $items $checked)
   (case $checked
     (((CheckedJudgments $reading $forms $ports $clauses $laws $ordinary $sig LNil $projected)
       (let* (($formed (hyp:declarations $p LNil $live $laws))
              ($page (if (gslt:member "~>" $live)
                       (LCons (item assumptions (lbl local-context $p) (LocalContext $p $live)) $items)
                       $items)))
         (gslt:checked-goals $reading $ports $clauses $formed
           (LCons (item assumptions (lbl guard-context $p) (LocalContext $p $live)) $page) $ordinary)))
      ($bad $bad))))
