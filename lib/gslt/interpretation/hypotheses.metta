; Turn a page with hypothetical judgments into a page with an explicit
; assumption parameter. Each public judgment starts at the empty context.
; The ordinary GSLT compiler handles the resulting declarations.
;
; A local fact contains every operand, including any proof operand.
; It is available only in the block which introduced it. Going under
; another binder weakens the captured operands by one, as usual.

(= (gslt:refusal $answer)
   (case $answer (((gslt:bad $why $what) (gslt:refused $why $what)) ($refused $refused))))

(= (hyp:prefix $p $names)
   (if (gslt:rule-prefix-used $p $names)
       (hyp:prefix (str:concat $p "_") $names) $p))
(= (hyp:labels LNil) LNil)
(= (hyp:labels (LCons (item $o (lbl $kind $name) $b) $rest))
   (LCons $name (hyp:labels $rest)))

(= (hyp:call $p $g (judgment $head $args))
   (judgment (gslt:format "{}call_{}" $p $head) (LCons $g $args)))
(= (hyp:fact $p (judgment $head $args))
   (apply (gslt:format "{}fact_{}" $p $head) $args))

(= (hyp:premises $p $g LNil) LNil)
(= (hyp:premises $p $g (LCons $first $ps))
   (let $tail (hyp:premises $p $g $ps)
     (case $first
       (((judgment $j $args)
         (LCons (hyp:call $p $g $first) $tail))
        ((opening $hint $type $inside)
         (LCons (opening $hint $type (hyp:premises $p (gslt:lift-pattern 0 1 $g) $inside)) $tail))
        ((assuming $fact $inside)
         (let $inner (apply (str:concat $p "Push") (LCons (hyp:fact $p $fact) (LCons $g LNil)))
           (gslt:append (hyp:premises $p $inner $inside) $tail)))
        ((absent $asked) (LCons (absent (hyp:call $p $g $asked)) $tail))
        ((proving $relation $s $t $x $y) (LCons $first $tail))
        ($other (LCons (gslt:bad "unsupported premise under local facts" $other) $tail))))))

(= (hyp:sort $name) (gslt:new-item assumptions sort $name (dsort $name none)))
(= (hyp:relation $name $types $in)
   (gslt:new-item assumptions judgment $name
      (djudgment $name (PortTelescope LNil $types) $in ordinary)))
(= (hyp:rule $name $vars $premises $goal)
   (gslt:new-item assumptions inference $name (dinference $name $vars $premises $goal)))
(= (gslt:sort-names-in $type) (gslt:names (scheme:image-code none $type)))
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

; Lookup only inspects the local facts. Asking the original judgment
; recursively at a shorter context would duplicate ordinary derivations.
(= (hyp:header $p $tail)
   (let* (($ctx (str:concat $p "Context")) ($fact (str:concat $p "Fact"))
          ($empty (str:concat $p "Empty")) ($push (str:concat $p "Push"))
          ($get (str:concat $p "lookup"))
          ($g (tbase $ctx)) ($f (tbase $fact))
          ($fields (LCons ("h" $f) (LCons ("g" $g) LNil)))
          ($stack (apply $push (LCons (fvar "h") (LCons (fvar "g") LNil))))
          ($here (judgment $get (LCons $stack (LCons (fvar "h") LNil))))
          ($there (judgment $get (LCons $stack (LCons (fvar "v") LNil))))
          ($seek (judgment $get (LCons (fvar "g") (LCons (fvar "v") LNil)))))
     (gslt:append
       (gslt:tuple-list
         ((hyp:sort $ctx) (hyp:sort $fact)
          (hyp:op $empty $ctx LNil) (hyp:op $push $ctx $fields)
          (hyp:relation $get (LCons $g (LCons $f LNil)) 1)
          (hyp:rule (str:concat $p "Here") $fields LNil $here)
          (hyp:rule (str:concat $p "There") (LCons ("v" $f) $fields) (LCons $seek LNil) $there)))
       $tail)))

(= (hyp:assumption $p $vs $claim $tail)
   (let* (($ctx (str:concat $p "Context")) ($fact (str:concat $p "Fact"))
          ((judgment $head $_) $claim)
          ($stack (apply (str:concat $p "Push") (LCons (fvar "h") (LCons (fvar "g") LNil))))
          ($vars (LCons ("h" (tbase $fact)) (LCons ("g" (tbase $ctx)) $vs)))
          ($premise (judgment (str:concat $p "lookup")
                      (LCons $stack (LCons (hyp:fact $p $claim) LNil)))))
     (LCons (hyp:op (gslt:format "{}fact_{}" $p $head) $fact $vs)
       (LCons (hyp:rule (gslt:format "{}Given_{}" $p $head)
                $vars (LCons $premise LNil) (hyp:call $p $stack $claim))
         $tail))))

(= (hyp:judgment $p $used $origin $label $head $types $inputs $tail)
   (let* (($n $inputs)
          ($vs (gslt:conversion-formals $types 0 LNil))
          ($claim (judgment $head (gslt:conversion-variables $vs)))
          ($call (hyp:call $p (apply (str:concat $p "Empty") LNil) $claim))
          ($local (gslt:format "{}call_{}" $p $head))
          ($more (if (gslt:member $head $used) (hyp:assumption $p $vs $claim $tail) $tail)))
     (LCons (item $origin $label (djudgment $head (PortTelescope LNil $types) $n ordinary))
       (LCons (hyp:relation $local (LCons (tbase (str:concat $p "Context")) $types) (+ 1 $n))
         (LCons (hyp:rule (gslt:format "{}Start_{}" $p $head) $vs (LCons $call LNil) $claim)
           $more)))))

(= (hyp:declarations $p $used LNil) LNil)
(= (hyp:declarations $p $used (LCons (item $origin $label $decl) $items))
   (let $tail (hyp:declarations $p $used $items)
     (case $decl
       (((djudgment $j (PortTelescope LNil $types) $n ordinary)
         (hyp:judgment $p $used $origin $label $j $types $n $tail))
        ((dinference $name $vs $premises $claim)
         (let* (($g (gslt:unused-binder-name "context" (gslt:context-names $vs)))
                ($vars (LCons ($g (tbase (str:concat $p "Context"))) $vs)))
           (LCons (item $origin $label
                    (dinference $name $vars (hyp:premises $p (fvar $g) $premises)
                      (hyp:call $p (fvar $g) $claim))) $tail)))
        ((dsort $s $info) (LCons (item $origin $label $decl) $tail))
        ((dterm $op) (LCons (item $origin $label $decl) $tail))
        ($other (LCons (gslt:bad "a local context needs ordinary judgments" $label) $tail))))))

; A projection such as proof-as-input chooses ports on the public
; judgment. Its private call receives the context as an additional input.
(= (hyp:shift-ports LNil) LNil)
(= (hyp:shift-ports (LCons $i $tail))
   (LCons (+ $i 1) (hyp:shift-ports $tail)))

(= (hyp:observations $prefix LNil) LNil)
(= (hyp:observations $prefix (LCons ($j $ports) $rest))
   (let* (($next (hyp:observations $prefix $rest))
          ($head (gslt:format "{}call_{}" $prefix $j))
          ($shifted (gslt:list-to-tuple (LCons 0 (hyp:shift-ports (gslt:tuple-list $ports))))))
     (LCons ($j $ports) (LCons ($head $shifted) $next))))

; Scope is elaborated once, after checking the original premises and
; before lowering the resulting ordinary judgments to transforms.
(= (hyp:lower (language $name $_ $_1 $_2 $_3) (gvalue $items $ex $os $cs $nt) $used $observations)
   (let* (($p (hyp:prefix "Local_" (hyp:labels $items)))
          ($out (hyp:header $p (hyp:declarations $p $used $items))))
     (case (gslt:bad-in $out)
       (((some $bad) (gslt:refusal $bad))
        (none (case (gslt:check-items $out)
                (((Ok $value)
                  (let $language (gslt:language-of $name (gvalue $value $ex $os $cs $nt))
                    (case (gslt:bad-in $language)
                      (((some $bad) (gslt:refusal $bad))
                       (none (gslt:compile-declarations $language (gvalue $value $ex $os $cs $nt)
                               (hyp:observations $p $observations)))))))
                 ($bad (gslt:refusal $bad)))))))))
