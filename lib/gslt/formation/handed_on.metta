; ---- what is handed on ----
; The declaration of a judgment says how it is written, and which of its parts a clause can leave out:
;
;   eval([W:World], Process) -> (Process) ::= [W "⊢"] _ "→" _;
;   run([W:World], Process) -> ([V:World], Process) ::= [W "⊢"] _ "⇒" [V "⊢"] _;
;
; A clause that neither reads nor changes the world leaves it out, and it is handed on: this is the reading of modular
; structural operational semantics (P. D. Mosses, 2004). A part that is left out is the same in the whole clause. So
; Step: if p → q then p ⇒ q;  runs in one world, W before and after. If a condition changes it, the clause hands the
; change on:  First: if p ⇒ q then p | o ⇒ q | o;  ends in the world V in which the condition ends. No condition behind it
; can leave the world out, since it is W or V there. A clause that mentions the world, by its name or in one of its
; judgments, writes it everywhere.
;
;   notation of a judgment  ((origin INST judgment NAME) (note:judged ITEMS PARTS)), ITEMS those of a constructor and
;                           (note:optional ITEMS), PARTS (handed:part I NAME TYPE) for each that can be left out
;   call                    (judgment HEAD ARGUMENTS), HEAD also (note:sign SHAPE SIGN) for a sign that the block does not
;                           declare, and (note:left NAME PLACES) for one that is written without these parts

; ---- the declaration ----
(= (handed:declared $decl)
   (let $label (gslt:label $decl)
     (if (gslt:member $label (LCons "JTelescope" (LCons "JTelescopeOutputs" LNil))) LNil
         (let* (($poly (gslt:member $label (LCons "JInputsPoly" (LCons "JOutputsPoly" (LCons "JStepPoly" (LCons "JPathPoly" (LCons "JEquationPoly" LNil)))))))
                ($at (if $poly 2 1)) ($inputs (gslt:items (gslt:child $decl $at)))
                ($outputs (if (gslt:member $label (LCons "JInputs" (LCons "JInputsPoly" LNil))) LNil (gslt:items (gslt:child $decl (+ $at 1))))))
           (handed:parts (gslt:append $inputs $outputs) 0)))))
(= (handed:parts LNil $i) LNil)
(= (handed:parts (LCons $sort $sorts) $i)
   (let $rest (handed:parts $sorts (+ $i 1))
     (if (== (gslt:label $sort) "JHanded") (LCons (handed:part $i (gslt:token (gslt:child $sort 0)) (gslt:type (gslt:child $sort 1))) $rest) $rest)))
; The items of a line of notation. A name is a place like _.
(= (handed:items $items) (let (handed:read $read $next) (handed:items-from $items 0) $read))
(= (handed:items-from LNil $i) (handed:read LNil $i))
(= (handed:items-from (LCons $item $items) $i)
   (case (gslt:label $item)
     (("JOptional"
       (let* (((handed:read $inside $j) (handed:items-from (gslt:items (gslt:child $item 0)) $i)) ((handed:read $rest $k) (handed:items-from $items $j)))
         (handed:read (LCons (note:optional $inside) $rest) $k)))
      ("JWord" (handed:with (note:word (gslt:judgment-sign (gslt:child $item 0))) (handed:items-from $items $i)))
      ("JColon" (handed:with (note:word ":") (handed:items-from $items $i)))
      ($place (handed:with (note:field $i) (handed:items-from $items (+ $i 1)))))))
(= (handed:with $item (handed:read $items $next)) (handed:read (LCons $item $items) $next))
(= (handed:judged $inst LNil $written) $written)
(= (handed:judged $inst (LCons ($name $notation) $more) $written)
   (LCons ((origin $inst judgment $name) $notation) (handed:judged $inst $more $written)))

; What the theory knows of its judgments: (handed:known NAME ITEMS PARTS PORTS INPUTS) for each
(= (handed:judgments $items (Notation $marked $sites $written $order)) (handed:each-judgment $items $written))
(= (handed:each-judgment LNil $written) LNil)
(= (handed:each-judgment (LCons (item $origin $label $body) $items) $written)
   (let $rest (handed:each-judgment $items $written)
     (case $body
       (((djudgment $name $ports $inputs $observation)
         (let* (((note:judged $text $parts) (gslt:get-or (gslt:lookup-type $written $origin) (note:judged LNil LNil)))
                ($count (case $ports (((scheme $vars $types) (gslt:length $types)) ((PortTelescope $names $types2) (gslt:length $types2))))))
           (LCons (handed:known $name $text $parts $count $inputs) $rest)))
        ($other $rest)))))

; ---- the clauses of a block ----
; Calls get their judgment and the parts that they leave out. (Ok CLAUSES) or all that is wrong
(= (handed:clauses $items $notation $clauses)
   (let $known (handed:judgments $items $notation)
     (if (== $known LNil) (Ok $clauses)
         (let $found (handed:each-clause $known $clauses)
           (case (handed:wrong $found) ((LNil (Ok $found)) ($some (gslt:all-bad $some))))))))
(= (handed:wrong LNil) LNil)
(= (handed:wrong (LCons $clause $clauses))
   (let $rest (handed:wrong $clauses) (case $clause (((gslt:bad $why $detail) (LCons $clause $rest)) ($good $rest)))))
(= (handed:each-clause $known LNil) LNil)
(= (handed:each-clause $known (LCons (item $origin $label $body) $clauses))
   (LCons (case $body
            (((dinference $name $context $premises $goal) (handed:inference $known (item $origin $label $body)))
             ((dequation (equation $name2 $context2 $premises2 $l $r $b)) (handed:rewriting $known $name2 $premises2 (item $origin $label $body)))
             ((drewrite (rewrite $name3 $context3 $premises3 $l3 $r3 $b3)) (handed:rewriting $known $name3 $premises3 (item $origin $label $body)))
             ($other (item $origin $label $body))))
     (handed:each-clause $known $clauses)))

; An inference: CALLS are what its judgments leave out, (handed:left SORT INPUT) for a condition and for the conclusion
(= (handed:inference $known (item $origin $label (dinference $name $context $premises $goal)))
   (let* (($named (handed:signed-each $known $premises)) ($end (handed:signed $known $goal))
          ($asked (handed:left-out $known $named)) ($told (handed:left-out $known (LCons $end LNil))))
     (case (gslt:bad-in ($named $end))
       (((some (gslt:bad $why $detail)) (gslt:bad $why ($name $detail)))
        (none
          (if (and (== $asked LNil) (== $told LNil)) (item $origin $label (dinference $name $context $named $end))
              (case (handed:sorts-wrong $known $name $context $named $end $asked $told (handed:sorts $asked $told))
                ((none (item $origin $label (dinference $name $context (handed:filled-each $known $asked $told condition $named) (handed:filled $known $asked $told conclusion $end))))
                 ($bad $bad)))))))))
; A rewrite has no world that it could hand on.
(= (handed:rewriting $known $name $premises (item $origin $label $body))
   (if (== $premises LNil) (item $origin $label $body)
       (let* (($named (handed:signed-each $known $premises)) ($asked (handed:left-out $known $named)))
         (case (gslt:bad-in $named)
           (((some (gslt:bad $why $detail)) (gslt:bad $why ($name $detail)))
            (none
              (case $asked
                ((LNil (item $origin $label (handed:with-premises $named $body)))
                 ((LCons (handed:left $part $at) $more)
                  (gslt:bad "a condition leaves out what nothing hands on to it" ($name (handed:part-name $part))))))))))))
(= (handed:with-premises $premises $body)
   (case $body
     (((dequation (equation $name $context $ps $l $r $b)) (dequation (equation $name $context $premises $l $r $b)))
      ((drewrite (rewrite $name2 $context2 $ps2 $l2 $r2 $b2)) (drewrite (rewrite $name2 $context2 $premises $l2 $r2 $b2))))))
(= (handed:part-name (handed:part $i $name $type)) $name)
(= (handed:part-type (handed:part $i $name $type)) $type)

; ---- the judgment of a sign ----
(= (handed:signed-each $known LNil) LNil)
(= (handed:signed-each $known (LCons $premise $premises)) (LCons (handed:signed $known $premise) (handed:signed-each $known $premises)))
(= (handed:signed $known $premise)
   (case $premise
     (((judgment (note:sign $shape $sign) $arguments) (handed:by-sign $known $shape $sign $arguments))
      ((judgment $head $arguments2) (handed:short $known $head $arguments2 False))
      ((absent (judgment (note:sign $shape2 $sign2) $arguments3))
       (case (handed:by-sign $known $shape2 $sign2 $arguments3)
         (((judgment $found $given) (gslt:absent-spelling $found $given)) ($bad $bad))))
      ((absent (judgment $head2 $arguments4)) (absent (handed:short $known $head2 $arguments4 True)))
      ((onceof $call) (onceof (handed:signed $known $call)))
      ((collecting $xs $x $call2) (collecting $xs $x (handed:signed $known $call2)))
      ((query (note:sign $shape3 $sign3) $arguments5)
       (case (handed:by-sign $known $shape3 $sign3 $arguments5) (((judgment $found2 $given2) (query $found2 $given2)) ($bad2 $bad2))))
      ((query (absence (note:sign $shape4 $sign4)) $arguments6)
       (case (handed:by-sign $known $shape4 $sign4 $arguments6)
         (((judgment $found3 $given3)
           (case (gslt:absent-spelling $found3 $given3) (((absent (judgment $j $inputs)) (query (absence $j) $inputs)) ($bad3 $bad3))))
          ($bad4 $bad4))))
      ((query (absence $j2) $arguments7) (let (judgment $h $as) (handed:short $known $j2 $arguments7 True) (query (absence $h) $as)))
      ((query $relation $arguments8) (let (judgment $h2 $as2) (handed:short $known $relation $arguments8 False) (query $h2 $as2)))
      ((opening $x $type $body) (opening $x $type (handed:signed-each $known $body)))
      ((assuming $fact $body2) (assuming (handed:signed $known $fact) (handed:signed-each $known $body2)))
      ((allof $collection $member $body3) (allof $collection $member (handed:signed $known $body3)))
      ($other $other))))
(= (handed:by-sign $known $shape $sign $arguments)
   (case (handed:with-sign $known $shape $sign)
     ((LNil (gslt:bad "undeclared judgment notation" $sign))
      ((LCons $name LNil) (judgment $name $arguments))
      ($several (gslt:bad "several judgments are written with this sign" ($sign (gslt:list-to-tuple $several)))))))
(= (handed:with-sign LNil $shape $sign) LNil)
(= (handed:with-sign (LCons (handed:known $name $items $parts $count $inputs) $known) $shape $sign)
   (let $rest (handed:with-sign $known $shape $sign)
     (if (== (Key $items)
             (Key (LCons (note:field 0) (LCons (note:word $sign) (LCons (note:field 1) (if (== $shape ascribed) (LCons (note:word ":") (LCons (note:field 2) LNil)) LNil))))))
         (LCons $name $rest) $rest)))
; J(a, b) without the parts that J can leave out has so many arguments less: (note:left J PLACES)
(= (handed:short $known $head $arguments $asked)
   (case (handed:of $known $head)
     (((handed:known $name $items $parts $count $inputs)
       (let* (($own (if $asked (handed:inputs-of $parts $inputs) $parts)) ($full (if $asked $inputs $count)))
         (if (if (== $own LNil) False (== (gslt:length $arguments) (- $full (gslt:length $own))))
             (judgment (note:left $head (handed:places $own)) $arguments)
             (judgment $head $arguments))))
      ($none (judgment $head $arguments)))))
(= (handed:of LNil $head) none)
(= (handed:of (LCons (handed:known $name $items $parts $count $inputs) $known) $head)
   (if (== (Key $name) (Key $head)) (handed:known $name $items $parts $count $inputs) (handed:of $known $head)))
(= (handed:inputs-of LNil $inputs) LNil)
(= (handed:inputs-of (LCons (handed:part $i $name $type) $parts) $inputs)
   (let $rest (handed:inputs-of $parts $inputs) (if (< $i $inputs) (LCons (handed:part $i $name $type) $rest) $rest)))
(= (handed:places LNil) LNil)
(= (handed:places (LCons (handed:part $i $name $type) $parts)) (LCons $i (handed:places $parts)))

; ---- what the calls leave out ----
; (handed:left PART WHERE) for each part, WHERE input or output
(= (handed:left-out $known LNil) LNil)
(= (handed:left-out $known (LCons $premise $premises))
   (gslt:append
     (case $premise
       (((judgment $head $arguments) (handed:left-by $known $head))
        ((absent (judgment $head2 $arguments2)) (handed:left-by $known $head2))
        ((onceof $call) (handed:left-out $known (LCons $call LNil)))
        ((collecting $xs $x $call2) (handed:left-out $known (LCons $call2 LNil)))
        ((query (absence $j) $arguments3) (handed:left-by $known $j))
        ((query $relation $arguments4) (handed:left-by $known $relation))
        ((opening $x $type $body) (handed:left-out $known $body))
        ((assuming $fact $body2) (handed:left-out $known (LCons $fact $body2)))
        ((allof $collection $member $body3) (handed:left-out $known (LCons $body3 LNil)))
        ($other LNil)))
     (handed:left-out $known $premises)))
(= (handed:left-by $known $head)
   (case $head
     (((note:left $name $places)
       (case (handed:of $known $name)
         (((handed:known $n $items $parts $count $inputs) (handed:left-at $parts $places $inputs)) ($none LNil))))
      ($whole LNil))))
(= (handed:left-at LNil $places $inputs) LNil)
(= (handed:left-at (LCons (handed:part $i $name $type) $parts) $places $inputs)
   (let $rest (handed:left-at $parts $places $inputs)
     (if (gslt:member $i $places) (LCons (handed:left (handed:part $i $name $type) (if (< $i $inputs) input output)) $rest) $rest)))
(= (handed:sorts $asked $told) (gslt:dedup (handed:types (gslt:append $told $asked))))
(= (handed:types LNil) LNil)
(= (handed:types (LCons (handed:left $part $where) $left)) (LCons (handed:part-type $part) (handed:types $left)))
; Of one sort: the parts at inputs, or those at outputs
(= (handed:at $type $where LNil) LNil)
(= (handed:at $type $where (LCons (handed:left (handed:part $i $name $sort) $at) $left))
   (let $rest (handed:at $type $where $left) (if (and (== (Key $sort) (Key $type)) (== $at $where)) (LCons $name $rest) $rest)))

; The names that stand for the parts of a sort: the one before, and the one after if a condition changes it
(= (handed:before $type $asked $told) (gslt:at (gslt:append (handed:at $type input $told) (gslt:append (handed:at $type input $asked) (LCons none LNil))) 0))
(= (handed:after $type $asked $told)
   (case (handed:at $type output $asked) (((LCons $name $more) $name) (LNil (handed:before $type $asked $told)))))

; Whether a condition is asked in what one before it has changed
(= (handed:read-later $type $changed LNil) False)
(= (handed:read-later $type $changed (LCons (handed:left (handed:part $i $name $sort) $at) $left))
   (if (== (Key $sort) (Key $type))
       (if (== $at output) (handed:read-later $type True $left) (if $changed True (handed:read-later $type $changed $left)))
       (handed:read-later $type $changed $left)))

; ---- the law ----
(= (handed:sorts-wrong $known $name $context $premises $goal $asked $told LNil) none)
(= (handed:sorts-wrong $known $name $context $premises $goal $asked $told (LCons $type $types))
   (let* (($before (handed:before $type $asked $told)) ($changed (handed:at $type output $asked))
          ($names (gslt:dedup (LCons $before $changed))) ($all (gslt:append $premises (LCons $goal LNil)))
          ($written (gslt:append (gslt:context-names (undeclared:formals $context)) (undeclared:premise-names $all))))
     (case (handed:mentioned $names $written)
       (((some $which) (gslt:bad "a clause that mentions a part writes it everywhere" ($name $which)))
        (none
          (if (handed:some-written $known $type $all) (gslt:bad "a clause that mentions a part writes it everywhere" ($name (gslt:at $names 0)))
              (if (== (handed:at $type input $told) LNil) (gslt:bad "a condition leaves out what the conclusion does not hand on to it" ($name (gslt:at $names 0)))
                  (if (or (> (gslt:length $changed) 1) (handed:read-later $type False $asked))
                      (gslt:bad "a condition changes what a later one leaves out: write it, and their order is said" ($name (gslt:at $changed 0)))
                      (if (and (not (== $changed LNil)) (== (handed:at $type output $told) LNil))
                          (gslt:bad "a condition changes what the conclusion does not hand on" ($name (gslt:at $changed 0)))
                          (handed:sorts-wrong $known $name $context $premises $goal $asked $told $types))))))))))
(= (handed:mentioned LNil $written) none)
(= (handed:mentioned (LCons $name $names) $written) (if (gslt:member $name $written) (some $name) (handed:mentioned $names $written)))
; Whether a call writes a part of this sort that it could leave out
(= (handed:some-written $known $type LNil) False)
(= (handed:some-written $known $type (LCons $premise $premises))
   (if (case $premise
         (((judgment $head $arguments) (handed:writes $known $type $head))
          ((absent (judgment $head2 $arguments2)) (handed:asks-in $known $type $head2))
          ((onceof $call) (handed:some-written $known $type (LCons $call LNil)))
          ((collecting $xs $x $call2) (handed:some-written $known $type (LCons $call2 LNil)))
          ((opening $x $sort $body) (handed:some-written $known $type $body))
          ((assuming $fact $body2) (handed:some-written $known $type (LCons $fact $body2)))
          ($other False)))
       True (handed:some-written $known $type $premises)))
; After not a call has no outputs.
(= (handed:asks-in $known $type $head)
   (case $head
     (((note:left $name $places)
       (case (handed:of $known $name)
         (((handed:known $n $items $parts $count $inputs) (handed:has-part $type (handed:without $places (handed:inputs-of $parts $inputs)))) ($none False))))
      ($whole
       (case (handed:of $known $whole)
         (((handed:known $n2 $items2 $parts2 $count2 $inputs2) (handed:has-part $type (handed:inputs-of $parts2 $inputs2))) ($none2 False)))))))
(= (handed:writes $known $type $head)
   (case $head
     (((note:left $name $places)
       (case (handed:of $known $name)
         (((handed:known $n $items $parts $count $inputs) (handed:has-part $type (handed:without $places $parts))) ($none False))))
      ($whole
       (case (handed:of $known $whole)
         (((handed:known $n2 $items2 $parts2 $count2 $inputs2) (handed:has-part $type $parts2)) ($none2 False)))))))
(= (handed:without $places LNil) LNil)
(= (handed:without $places (LCons (handed:part $i $name $type) $parts))
   (let $rest (handed:without $places $parts) (if (gslt:member $i $places) $rest (LCons (handed:part $i $name $type) $rest))))
(= (handed:has-part $type LNil) False)
(= (handed:has-part $type (LCons (handed:part $i $name $sort) $parts)) (if (== (Key $sort) (Key $type)) True (handed:has-part $type $parts)))

; ---- the clause with all its parts ----
(= (handed:filled-each $known $asked $told $role LNil) LNil)
(= (handed:filled-each $known $asked $told $role (LCons $premise $premises))
   (LCons (handed:filled $known $asked $told $role $premise) (handed:filled-each $known $asked $told $role $premises)))
(= (handed:filled $known $asked $told $role $premise)
   (case $premise
     (((judgment (note:left $name $places) $arguments) (judgment $name (handed:arguments $known $asked $told $name $places $arguments)))
      ((absent (judgment (note:left $name2 $places2) $arguments2)) (absent (judgment $name2 (handed:arguments $known $asked $told $name2 $places2 $arguments2))))
      ((onceof $call) (onceof (handed:filled $known $asked $told $role $call)))
      ((collecting $xs $x $call2) (collecting $xs $x (handed:filled $known $asked $told $role $call2)))
      ((opening $x $type $body) (opening $x $type (handed:filled-each $known $asked $told $role $body)))
      ((assuming $fact $body2) (assuming (handed:filled $known $asked $told $role $fact) (handed:filled-each $known $asked $told $role $body2)))
      ($other $other))))
(= (handed:arguments $known $asked $told $name $places $arguments)
   (let (handed:known $n $items $parts $count $inputs) (handed:of $known $name)
     (handed:put (handed:left-at $parts $places $inputs) $asked $told 0 $arguments)))
(= (handed:put $left $asked $told $i $arguments)
   (case $left
     (((LCons (handed:left (handed:part $at $name $type) $where) $more)
       (if (== $i $at)
           (let $rest (handed:put $more $asked $told (+ $i 1) $arguments)
             (LCons (fvar (if (== $where input) (handed:before $type $asked $told) (handed:after $type $asked $told))) $rest))
           (case $arguments
             (((LCons $a $as) (let $rest2 (handed:put $left $asked $told (+ $i 1) $as) (LCons $a $rest2)))
              ($none $none)))))
      ($nothing $arguments))))
