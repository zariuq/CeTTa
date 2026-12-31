; A directed step modulo the declared equations has three parts.
; A finite conversion reaches the redex, a single directed rule acts,
; and a second finite conversion reaches the reported result. Only the
; middle relation has the source's operational positions. Equality can
; move in any field, including the body of an abstraction.
;
; All four relations use the same indexed judgment and proof compiler.
; A checker follows the constructor at each node, so cycles in the
; equations do not require a conversion search during replay.

(= (proved:orientation $mode $label $ctx $guards $type $s $t)
   (dinference (str:concat $mode $label) $ctx $guards (proved:edge exchange $type $type $s $t)))
(= (proved:law $lang (EquationInstance $type (Views $left $right) $_ $_1 $forms
                       (rewrite $name $ctx $calls $a $b $spec)))
   (let* (($rule (rewrite $name $ctx $calls $a $b $spec))
          ($s (gslt:explicit-rule-pattern $rule $left left 0 LNil $a))
          ($t (gslt:explicit-rule-pattern $rule $right right 0 LNil $b))
          ($vars (gslt:explicit-rule-context $spec $ctx))
          ($guards (proved:conditions (literal:at $lang (equation $name)) $ctx $rule $calls $forms)))
     (LCons (proved:orientation "forward_" $name $vars $guards $type $s $t)
       (LCons (proved:orientation "reverse_" $name $vars $guards $type $t $s) LNil))))
(= (proved:directions $lang LNil) LNil)
(= (proved:directions $lang (LCons $instance $more))
   (gslt:append (proved:law $lang $instance) (proved:directions $lang $more)))
(= (proved:laws $lang $marked LNil) LNil)
(= (proved:laws $lang $marked (LCons $law $more))
   (case (gslt:law-readings $lang $marked $law)
     (((Alternatives $ordinary $indexed)
       (let $pairs (proved:directions $lang $ordinary)
         (gslt:append (proved:address 0 $pairs) (proved:laws $lang $marked $more))))
      ((gslt:invalid $reason $detail) (LCons (gslt:bad $reason $detail) LNil)))))

; Project a premise before giving the page its proof arguments. A
; premise inspecting a literal redex is distinct from a request for a
; whole reduction class. Equality evidence is explicit also when it
; occurs inside an inference that justifies a conversion.
(= (proved:premise $relation $p)
   (case $p
     (((judgment (Edge ordinary $a $b) $args) (judgment (Edge $relation $a $b) $args))
      ((proving "=" $a $b $s $t) (proved:edge equality $a $b $s $t))
      ((proving "~>" $a $b $s $t) (proved:edge $relation $a $b $s $t))
      ((opening $hint $type $ps) (opening $hint $type (proved:premise-edges $relation $ps)))
      ((assuming $fact $ps) (assuming $fact (proved:premise-edges $relation $ps)))
      ($other $other))))
(= (proved:premise-edges $relation LNil) LNil)
(= (proved:premise-edges $relation (LCons $p $ps))
   (LCons (proved:premise $relation $p) (proved:premise-edges $relation $ps)))
(= (proved:premises-at $relation LNil) LNil)
(= (proved:premises-at $relation (LCons (dinference $name $ctx $ps $goal) $more))
   (LCons (dinference $name $ctx (proved:premise-edges $relation $ps) $goal)
     (proved:premises-at $relation $more)))
(= (proved:relation $items $equations)
   (if (== (obligation:policy $items $equations) presentation) redex ordinary))
(= (proved:redex (dinference $name $ctx $ps (judgment (Edge ordinary $a $b) $args)))
   (LCons (dinference $name $ctx $ps (judgment (Edge redex $a $b) $args)) LNil))

(= (proved:through $source LNil) LNil)
(= (proved:through $source (LCons (Edge ordinary $a $b) $more))
   (let* (($key (Edge ordinary $a $b))
          ($given (proved:context $key $source))
          ($signature (LCons $a (LCons $a (LCons $b (LCons $b LNil)))))
          ($params (gslt:conversion-formals $signature 0 (proved:indices $key)))
          ((LCons $x (LCons $s (LCons $t (LCons $y LNil)))) (gslt:conversion-variables $params))
          ($guards (LCons (proved:edge equality $a $a $x $s)
                    (LCons (proved:edge redex $a $b $s $t)
                     (LCons (proved:edge equality $b $b $t $y) LNil))))
          ($name (gslt:format "through_{}" (gslt:length $more)))
          ($line (dinference $name (gslt:append $given $params) $guards
                   (proved:edge ordinary $a $b $x $y))))
     (LCons $line (proved:through $source $more))))

(= (proved:closures $source LNil) LNil)
(= (proved:closures $source (LCons $key $more))
   (let $tail (proved:closures $source $more)
     (case $key
       (((Edge equality $a $a)
         (let* (($given (proved:context $key $source))
                ($fields (LCons $a (LCons $a (LCons $a LNil))))
                ($params (gslt:conversion-formals $fields 0 (proved:indices $key)))
                ((LCons $x (LCons $y (LCons $z LNil))) (gslt:conversion-variables $params))
                ($i (gslt:length $more))
                ($base (dinference (gslt:format "stay_{}" $i) (gslt:append $given (gslt:take 1 $params))
                         LNil (proved:edge equality $a $a $x $x)))
                ($next (dinference (gslt:format "next_{}" $i) (gslt:append $given $params)
                         (LCons (proved:edge exchange $a $a $x $y)
                           (LCons (proved:edge equality $a $a $y $z) LNil))
                         (proved:edge equality $a $a $x $z))))
           (LCons $base (LCons $next $tail))))
        ($other $tail)))))

(= (proved:conversions $lang $terms $items LNil $roots $claims) $roots)
(= (proved:conversions $lang $terms $items (LCons $first $more) $roots $claims)
   (let* (($equations (LCons $first $more))
          ($inner (proved:relation $items $equations))
          ($laws (proved:premises-at ordinary (proved:laws $lang (conversion:partition $items) $equations)))
          ($keys (gslt:dedup (gslt:collect-fields proved:keys $roots)))
          ($through (proved:through $roots $keys))
          ($raw (proved:premises-at $inner (gslt:collect-fields proved:redex $roots)))
          ($all (gslt:append $through (gslt:append $raw (gslt:append $laws $claims))))
          ($closure (proved:closures $all (gslt:dedup (gslt:collect-fields proved:keys $all))))
          ($places (proved:contexts exchange $terms)))
     (gslt:append $through (gslt:append $closure
       (gslt:append $raw (gslt:append $laws $places))))))
