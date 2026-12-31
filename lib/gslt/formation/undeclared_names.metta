; ---- names that an inference does not declare ----
; An inference can leave out the declaration of a name. Then every place of the name gives it a sort: the argument of a
; constructor or of a judgment, an end of a comparison, the body of a binder, and in ?f[a, b] the sorts of a and b with
; that of the whole. The places are solved together (scheme:solve), as for the names of rewrites and equations where a
; theory has sort parameters. The reader adds the declarations when it reads the block, so all that comes after it finds
; every name declared. A name whose places have different sorts is refused, and so is one that no place gives a sort.
;
; A name without arguments for which there is a constructor stands for this constructor. If the constructor comes in a later
; theory, the name was taken for a variable by then, and the inference is refused. An inference can also ask a judgment that
; a later theory declares. Then its names wait until the theory is complete (undeclared:finish).
;
; The notation of a theory keeps marks for this beside the origins of its declarations: ((undeclared:waiting ORIGIN) LNil),
; and for each block of inferences ((undeclared:variables ORIGIN) NAMES) with its names, each with an inference that has it.

; ---- which names ----
(= (undeclared:premise-names LNil) LNil)
(= (undeclared:premise-names (LCons $premise $rest))
   (let $more (undeclared:premise-names $rest)
     (case $premise
       (((judgment $head $arguments) (gslt:append (gslt:names-list $arguments) $more))
        ((absent $call) (gslt:append (undeclared:premise-names (LCons $call LNil)) $more))
        ((onceof $call2) (gslt:append (undeclared:premise-names (LCons $call2 LNil)) $more))
        ((collecting $xs $x $call3)
         (LCons $xs (gslt:append (gslt:drop-name $x (undeclared:premise-names (LCons $call3 LNil))) $more)))
        ((opening $hint $type $body) (gslt:append (undeclared:premise-names $body) $more))
        ((assuming $fact $body2)
         (gslt:append (undeclared:premise-names (LCons $fact LNil)) (gslt:append (undeclared:premise-names $body2) $more)))
        ((proving $sign $a $b $left $right) (gslt:append (gslt:names $left) (gslt:append (gslt:names $right) $more)))
        ($other $more)))))
(= (undeclared:formals $context) (case $context (((scheme $vars $formals) $formals) ($plain $plain))))
(= (undeclared:names $constants (dinference $name $context $premises $goal))
   (gslt:filter-out (gslt:dedup (undeclared:premise-names (gslt:append $premises (LCons $goal LNil))))
     (gslt:append (gslt:context-names (undeclared:formals $context)) $constants)))
; The names that a clause does not declare. The rest of a collection is none of them, and neither are the member x of a
; condition forAll(xs, x, ..) and a name in a condition that a side binds, as in  x # p  beside ^x.p.
(= (undeclared:of-clause $clause)
   (case $clause
     (((dinference $name $context $premises $goal) (undeclared:names LNil $clause))
      ((equation $name2 $context2 $premises2 $left2 $right2 $b2) (undeclared:open $context2 $premises2 $left2 $right2))
      ((rewrite $name3 $context3 $premises3 $left3 $right3 $b3) (undeclared:open $context3 $premises3 $left3 $right3)))))
(= (undeclared:open $context $premises $left $right)
   (let* (($patterns (LCons $left (LCons $right (place:patterns $premises))))
          ($asked (if (== $premises LNil) LNil (gslt:filter-out (gslt:names-of-premises $premises) (place:binder-names $patterns)))))
     (gslt:filter-out (gslt:dedup (gslt:append (gslt:names $left) (gslt:append (gslt:names $right) $asked)))
       (gslt:append (gslt:context-names $context) (gslt:rest-names-list $patterns)))))
(= (undeclared:of-item (item $origin $label $body))
   (case $body
     (((dequation $equation) (undeclared:of-clause $equation))
      ((drewrite $rewrite) (undeclared:of-clause $rewrite))
      ($inference (undeclared:of-clause $inference)))))
(= (undeclared:missing $constants LNil) none)
(= (undeclared:missing $constants (LCons (item $origin $label $inference) $rest))
   (case (undeclared:names $constants $inference)
     ((LNil (undeclared:missing $constants $rest))
      ($names (some ($label $names))))))
; How many of the arguments of each judgment are its inputs
(= (undeclared:inputs LNil) LNil)
(= (undeclared:inputs (LCons (item $origin $label $body) $items))
   (let $rest (undeclared:inputs $items) (case $body (((djudgment $name $ports $inputs $observation) (LCons ($name $inputs) $rest)) ($other $rest)))))

; What the names of a theory are read with: (Naming CONSTANTS SIGNATURE), or what is wrong with its declarations
(= (undeclared:naming $items)
   (case (scheme:complete-vocabulary $items)
     (((Ok $all) (let $signature (scheme:signature $all) (Naming (gslt:value-nullaries $items) $signature))) ($bad $bad))))
; The items of a block of inferences with all their names declared, (undeclared:found ITEMS MARKS), or what is wrong. ITEMS
; come before it, with their notation. A name that is written like a constructor without arguments is refused here. Where
; other clauses of the module are in the notation of the language it would be this constructor (written:says).
(= (undeclared:declare $items (Notation $marked $sites $written $order) $inferences)
   (case (undeclared:missing (gslt:value-nullaries $items) $inferences)
     ((none (undeclared:found $inferences LNil))
      ((some $missing) (undeclared:supply $items $written $inferences $missing)))))
; A reader that accepts implicit parameters solves all the positions together.
(= (undeclared:supply $items $written $inferences $_missing)
   (case (undeclared:naming $items)
     (((Naming $constants $signature)
       (undeclared:each (undeclared:words $items $written (undeclared:in-block $inferences)) (undeclared:inputs $items)
         (Naming $constants $signature) $inferences LNil LNil LNil))
      ($bad $bad))))
(= (undeclared:in-block $clauses) (gslt:dedup (gslt:collect-fields undeclared:of-item $clauses)))
; Those of the names that are the word of a constructor without arguments, each with this constructor
(= (undeclared:words $items LNil $names) LNil)
(= (undeclared:words $items (LCons ($origin $notation) $written) $names)
   (let $more (undeclared:words $items $written $names)
     (case $notation
       (((LCons (note:word $word) LNil)
         (if (gslt:member $word $names)
             (case (gslt:item-introduced $items $origin) (((some (item $o (lbl $kind $label) $body)) (LCons ($word $label) $more)) ($other $more)))
             $more))
        ($longer $more)))))
; In rewrites and equations a name without a declaration is a variable, but none that is written like a constructor without
; arguments. Before # stands a name in any case. CLAUSES are the items of a block, with their constants in place.
; (Ok CLAUSES) or what is wrong
(= (undeclared:rules $items (Notation $marked $sites $written $order) $clauses)
   (let $words (undeclared:words $items $written (gslt:dedup (gslt:collect-fields undeclared:in-terms $clauses)))
     (if (== $words LNil) (Ok $clauses) (let $wrong (undeclared:alike $words $clauses) (gslt:all-bad $wrong)))))
(= (undeclared:in-terms (item $origin $label $body))
   (let ($kind ($sign $name $context $premises $left $right $b)) $body
     (gslt:filter-out (undeclared:of-item (item $origin $label $body)) (undeclared:before-hash $premises))))
(= (undeclared:before-hash LNil) LNil)
(= (undeclared:before-hash (LCons $premise $premises))
   (let $rest (undeclared:before-hash $premises) (case $premise (((fresh $x $term) (LCons $x $rest)) ($other $rest)))))
(= (undeclared:alike $words LNil) LNil)
(= (undeclared:alike $words (LCons (item $origin $label $body) $clauses))
   (let $more (undeclared:alike $words $clauses)
     (case (undeclared:word-among $words (undeclared:in-terms (item $origin $label $body)))
       (((some ($which $constructor))
         (LCons (undeclared:written-alike
                  (case $body (((dequation (equation $name $c $ps $l $r $b)) $name) ((drewrite (rewrite $name2 $c2 $ps2 $l2 $r2 $b2)) $name2)))
                  $which $constructor) $more))
        (none $more)))))
(= (undeclared:written-alike $name $which $constructor)
   (gslt:bad "a name without a declaration is written like a constructor" ($name $which $constructor)))
(= (undeclared:each $words $inputs $naming LNil $done $marks $wrong)
   (case $wrong ((LNil (undeclared:found (gslt:reverse $done) $marks)) ($some (gslt:all-bad (gslt:reverse $some))))))
(= (undeclared:each $words $inputs $naming (LCons (item $origin $label $inference) $rest) $done $marks $wrong)
   (let* (((dinference $name $context $premises $goal) $inference) ((Naming $constants $signature) $naming)
          ($names (undeclared:names $constants $inference)))
     (case (undeclared:word-among $words $names)
       (((some ($which $constructor))
         (undeclared:each $words $inputs $naming $rest $done $marks
           (LCons (undeclared:written-alike $name $which $constructor) $wrong)))
        (none
         (case (undeclared:read $inputs $naming LNil $inference)
           (((Ok $complete)
             (undeclared:each $words $inputs $naming $rest (LCons (item $origin $label $complete) $done)
               (undeclared:noted $origin $name $names $marks) $wrong))
            ((undeclared:waits $same)
             (undeclared:each $words $inputs $naming $rest (LCons (item $origin $label $same) $done)
               (LCons ((undeclared:waiting $origin) LNil) $marks) $wrong))
            ((Apart $which $sorts)
             (undeclared:each $words $inputs $naming $rest $done $marks (LCons (undeclared:apart $name $which $sorts) $wrong)))
            ($bad (undeclared:each $words $inputs $naming $rest $done $marks (LCons $bad $wrong))))))))))
; An inference with its names written out below their binders, and declared
(= (undeclared:read $inputs $naming $known $inference)
   (let (Naming $constants $signature) $naming
     (case (below:inference $inputs $constants $known $inference)
       (((Ok $explicit)
         ; What waits for a judgment of a later theory is read again then: its inputs are not known yet.
         (case (undeclared:solved $naming $known $explicit) (((undeclared:waits $written) (undeclared:waits $inference)) ($read $read))))
        ($bad $bad)))))
(= (undeclared:word-among $words LNil) none)
(= (undeclared:word-among $words (LCons $name $names))
   (case (gslt:lookup-type $words $name) (((some $label) (some ($name $label))) (none (undeclared:word-among $words $names)))))
(= (undeclared:apart $name $which $sorts)
   (gslt:bad "a name without a declaration stands at places of different sorts" ($name (undeclared:called $which) (undeclared:shown-sorts $sorts))))
(= (undeclared:shown-sorts $sorts) (gslt:list-to-tuple (undeclared:each-shown $sorts)))
(= (undeclared:each-shown LNil) LNil)
(= (undeclared:each-shown (LCons $sort $sorts)) (let* (($first (gslt:show-type $sort)) ($rest (undeclared:each-shown $sorts))) (LCons $first $rest)))
(= (undeclared:called $which) (case $which (((scheme:binder $k $x) $x) ($name $name))))

; The marks of a block with those names of an inference that are new in it
(= (undeclared:noted $origin $name $names $marks)
   (case $marks
     (((LCons ((undeclared:variables $first) $known) $others)
       (LCons ((undeclared:variables $first) (undeclared:in $name (gslt:filter-out $names (gslt:context-names $known)) $known)) $others))
      ((LCons $waiting $more) (let $later (undeclared:noted $origin $name $names $more) (LCons $waiting $later)))
      (LNil (if (== $names LNil) LNil (LCons ((undeclared:variables $origin) (undeclared:in $name $names LNil)) LNil))))))
(= (undeclared:in $name LNil $known) $known)
(= (undeclared:in $name (LCons $which $names) $known) (LCons ($which $name) (undeclared:in $name $names $known)))

; ---- when the theory is complete ----
; The items with the names of the waiting inferences declared, and the notation without the marks, (Ok ITEMS NOTATION), or
; what is wrong. An inference that waits still asks something that nothing declares, and the compiler tells it.
(= (undeclared:finish $items (Notation $marked $sites $written $order))
   (let* (((undeclared:marks $waiting $variables $rest) (undeclared:marks-in $sites)) ($notation (Notation $marked $rest $written $order)))
     (case (undeclared:late (gslt:value-nullaries $items) $variables)
       (((some $late) (gslt:bad "a name without a declaration is a constructor of a later theory" $late))
        (none
         (if (== $waiting LNil) (Ok $items $notation)
             (case (undeclared:declare $items $notation (undeclared:items $waiting $items))
               (((undeclared:found $found $marks) (let $all (undeclared:replaced $found $items) (Ok $all $notation)))
                ($bad $bad)))))))))
(= (undeclared:marks-in LNil) (undeclared:marks LNil LNil LNil))
(= (undeclared:marks-in (LCons ($key $names) $sites))
   (let (undeclared:marks $waiting $variables $rest) (undeclared:marks-in $sites)
     (case $key
       (((undeclared:waiting $origin) (undeclared:marks (LCons $origin $waiting) $variables $rest))
        ((undeclared:variables $origin2) (undeclared:marks $waiting (gslt:append $names $variables) $rest))
        ($other (undeclared:marks $waiting $variables (LCons ($key $names) $rest)))))))
; A name in one of the blocks for which there is a constructor now, (some (INFERENCE NAME)), or none
(= (undeclared:late $constants $variables)
   (if (== $variables LNil) none
       (case $constants
         ((LNil none)
          ((LCons $constant $more)
           (case (gslt:lookup-type $variables $constant) (((some $name) (some ($name $constant))) (none (undeclared:late $more $variables)))))))))
(= (undeclared:items $origins LNil) LNil)
(= (undeclared:items $origins (LCons (item $origin $label $body) $items))
   (let $rest (undeclared:items $origins $items) (if (gslt:member $origin $origins) (LCons (item $origin $label $body) $rest) $rest)))
(= (undeclared:replaced $found LNil) LNil)
(= (undeclared:replaced $found (LCons (item $origin $label $body) $items))
   (let $rest (undeclared:replaced $found $items)
     (LCons (case (gslt:item-introduced $found $origin) (((some $complete) $complete) (none (item $origin $label $body)))) $rest)))

; ---- an inference with all its declarations ----
; An inference that declares some names more
(= (undeclared:with $known $inference)
   (if (== $known LNil) $inference
       (case $inference
         (((dinference $name (scheme $vars $formals) $premises $goal)
           (dinference $name (scheme $vars (gslt:append $formals $known)) $premises $goal))
          ((dinference $name2 $formals2 $premises2 $goal2) (dinference $name2 (gslt:append $formals2 $known) $premises2 $goal2))
          ($other $other)))))
(= (undeclared:without $names LNil) LNil)
(= (undeclared:without $names (LCons ($name $type) $rest))
   (let $more (undeclared:without $names $rest) (if (gslt:member $name $names) $more (LCons ($name $type) $more))))
; (Ok INFERENCE), with every name declared: the given ones first and then the others in the order in which they come.
; KNOWN are sorts of names that were found already, and the inference can have them (undeclared:with). Otherwise
; (Apart NAME SORTS), the different sorts of the places of a name, (undeclared:waits INFERENCE) if a name stands only in what
; nothing declares by now, or what is wrong.
(= (undeclared:solved $naming $known (dinference $name $context $premises $goal))
   (let* (($vars (case $context (((scheme $vs $fs) $vs) ($plain LNil)))) ((Naming $constants $signature) $naming)
          ($told (gslt:context-names $known)) ($given (undeclared:without $told (undeclared:formals $context)))
          ($names (undeclared:names $constants (dinference $name $given $premises $goal)))
          ($open (gslt:append (gslt:filter-out $names $told) (undeclared:binders $premises))))
     (case (if (== $open LNil) (Sorts LNil) (undeclared:sorts $signature $vars (gslt:append $given $known) $open $premises $goal))
       (((Sorts $found)
         (let* (($all (undeclared:ordered (gslt:append $given (undeclared:listed $names (gslt:append $known $found))))) ($asked (undeclared:bound $found $premises)))
           (Ok (dinference $name (if (== $vars LNil) $all (scheme $vars $all)) $asked $goal))))
        ((Apart $which $sorts)
         (case (undeclared:dependent $sorts)
           (((LCons $function LNil)
             (undeclared:solved $naming (LCons ($which $function) $known) (dinference $name $context $premises $goal)))
            ($others (Apart $which $sorts)))))
        (unknown-yet (undeclared:waits (dinference $name $context $premises $goal)))
        ((gslt:bad $why $detail) (gslt:bad $why ($name $detail)))))))
; The binders whose sort is not known yet, (opening NAME (scheme:undeclared K) ..), and the conditions with their sorts
(= (undeclared:binders LNil) LNil)
(= (undeclared:binders (LCons $premise $premises))
   (let $rest (undeclared:binders $premises)
     (case $premise
       (((opening $x (scheme:undeclared $k) $body) (LCons (scheme:binder $k $x) (gslt:append (undeclared:binders $body) $rest)))
        ((opening $y $type $body2) (gslt:append (undeclared:binders $body2) $rest))
        ((assuming $fact $body3) (gslt:append (undeclared:binders $body3) $rest))
        ($other $rest)))))
(= (undeclared:bound $found LNil) LNil)
(= (undeclared:bound $found (LCons $premise $premises))
   (let $rest (undeclared:bound $found $premises)
     (LCons
       (case $premise
         (((opening $x (scheme:undeclared $k) $body)
           (opening $x (gslt:get-or (gslt:lookup-type $found (scheme:binder $k $x)) (tbase $x)) (undeclared:bound $found $body)))
          ((opening $y $type $body2) (opening $y $type (undeclared:bound $found $body2)))
          ((assuming $fact $body3) (assuming $fact (undeclared:bound $found $body3)))
          ($other $other)))
       $rest)))
; Where the sort of ?f[a] depends on a, each use tells another one. One place tells the sort of f itself, and the check of
; the whole inference reads the uses.
(= (undeclared:dependent LNil) LNil)
(= (undeclared:dependent (LCons $sort $sorts))
   (let $rest (undeclared:dependent $sorts) (case $sort (((tpi $x $from $to) (LCons $sort $rest)) ($other $rest)))))
(= (undeclared:listed LNil $sorts) LNil)
(= (undeclared:listed (LCons $name $names) $sorts)
   (let* (((some $type) (gslt:lookup-type $sorts $name)) ($more (undeclared:listed $names $sorts))) (LCons ($name $type) $more)))
; A name stands behind the ones that its sort speaks of.
(= (undeclared:ordered $context)
   (case (undeclared:next (gslt:context-names $context) $context LNil)
     (((Next $entry $others) (let $rest (undeclared:ordered $others) (LCons $entry $rest)))
      (none $context))))
(= (undeclared:next $names LNil $before) none)
(= (undeclared:next $names (LCons ($name $type) $rest) $before)
   (if (gslt:any-member (gslt:remove-name $name (undeclared:mentioned $type)) $names)
       (undeclared:next $names $rest (LCons ($name $type) $before))
       (Next ($name $type) (gslt:append (gslt:reverse $before) $rest))))
(= (undeclared:mentioned $type)
   (case $type
     (((tbase (apply $family $fields)) (gslt:names-list $fields))
      ((tarrow $a $b) (gslt:append (undeclared:mentioned $a) (undeclared:mentioned $b)))
      ((tpi $x $c $d) (gslt:append (undeclared:mentioned $c) (undeclared:mentioned $d)))
      ((tmulti $e) (undeclared:mentioned $e))
      ((tcoll $kind $f) (undeclared:mentioned $f))
      ((tfamily $head $sorts) (gslt:collect-fields undeclared:mentioned $sorts))
      ($other LNil))))

; ---- conditions outside of the binders ----
; An inference asks a condition below the binders that its inputs mention. A rewrite does so with a step on a name, t ~> u, and
; with a test of all members, and asks everything else outside of all binders. There a name that mentions the binders around it
; would mean less than the rewrite says, and the name of a binder that nothing else tells would be another one than it seems:
;   if (App t a) ~> u then (Lam ^x.t) ~> (Lam ^x.u);      if holds(t) then (Lam ^x.t) ~> t;      if (Var x) ~> u then (Lam ^x.t) ~> u;
(= (undeclared:asked-outside $items $clauses) (undeclared:each-outside (undeclared:inputs $items) $clauses))
(= (undeclared:each-outside $inputs LNil) LNil)
(= (undeclared:each-outside $inputs (LCons (item $origin $label $body) $clauses))
   (let $rest (undeclared:each-outside $inputs $clauses)
     (case $body
       (((drewrite $rewrite) (gslt:append (undeclared:outside-of $inputs $rewrite) $rest))
        ((dequation $equation) (gslt:append (undeclared:outside-of $inputs $equation) $rest))
        ($other $rest)))))
(= (undeclared:outside-of $inputs ($kind $name $context $premises $left $right $b))
   (if (== $premises LNil) LNil
       (let* (($moves (undeclared:without-judgments $premises))
              ($places (gslt:append (place:roots (undeclared:found-by-judgments $inputs $premises))
                                    (place:answers (place:all LNil $left $right (place:parts $moves $moves)))))
              ($asked (gslt:dedup (gslt:filter-out (undeclared:asked-at-root $inputs $places $premises) (gslt:context-names $context)))))
         (if (== $asked LNil) LNil (undeclared:not-there $name $places (place:binder-names (LCons $left (LCons $right LNil))) $asked)))))
(= (undeclared:without-judgments LNil) LNil)
(= (undeclared:without-judgments (LCons $premise $premises))
   (let $rest (undeclared:without-judgments $premises)
     (if (undeclared:asks-judgment $premise) $rest (LCons $premise $rest))))
; A query about every member cannot export a binding through the
; collection. In particular a test on an empty collection binds none.
(= (undeclared:asks-judgment $p)
   (case $p
     (((query $_ $_2) True)
      ((allof $_3 $_4 $body) (undeclared:asks-judgment $body))
      ($_5 False))))
(= (undeclared:found-by-judgments $inputs LNil) LNil)
(= (undeclared:found-by-judgments $inputs (LCons $premise $premises))
   (let $rest (undeclared:found-by-judgments $inputs $premises)
     (case $premise
       (((query $relation $arguments) (gslt:append (gslt:names-list (below:after (below:count $inputs $relation $arguments) $arguments)) $rest))
        ($step $rest)))))
; The names that stand outside of all binders in what the conditions ask with
(= (undeclared:asked-at-root $inputs $places LNil) LNil)
(= (undeclared:asked-at-root $inputs $places (LCons $premise $premises))
   (let* (($rest (undeclared:asked-at-root $inputs $places $premises)) ($first (undeclared:asks-at-root $inputs $places $premise))) (gslt:append $first $rest)))
(= (undeclared:asks-at-root $inputs $places $premise)
   (case $premise
     (((query $relation $arguments)
       (let $asked (undeclared:at-root (below:places-in LNil (gslt:take (below:count $inputs $relation $arguments) $arguments)))
         (if (== (gslt:lookup-type $inputs $relation) none)
             (undeclared:located $places $asked)
             $asked)))
      ((step $s $t) (undeclared:in-term $s))
      ((path $s2 $t2) (undeclared:in-term $s2))
      ((allof $collection $member $body)
       (if (== (gslt:get-or (place:decisive LNil $collection $places) LNil) LNil)
           (gslt:remove-name $member (undeclared:asks-at-root $inputs $places $body)) LNil))
      ($other LNil))))
; An undeclared relation is a row of external data. An operand
; introduced only in that row is free even when its spelling is
; also used by a local binder. A variable already seen under a
; binder still has to satisfy the declared capture conditions.
(= (undeclared:located $places LNil) LNil)
(= (undeclared:located $places (LCons $name $more))
   (let $rest (undeclared:located $places $more)
     (if (== (place:decisive LNil $name $places) none) $rest (LCons $name $rest))))
(= (undeclared:in-term $term) (case $term (((fvar $x) LNil) ($several (undeclared:at-root (below:places-in LNil (LCons $several LNil)))))))
(= (undeclared:at-root LNil) LNil)
(= (undeclared:at-root (LCons (place:at $x $slots $role) $places))
   (let $rest (undeclared:at-root $places) (if (== $slots LNil) (LCons $x $rest) $rest)))
; What is wrong with these names: all other places stand below binders, or there is none and it is the name of a binder.
(= (undeclared:not-there $name $places $binders LNil) LNil)
(= (undeclared:not-there $name $places $binders (LCons $x $names))
   (let $rest (undeclared:not-there $name $places $binders $names)
     (case (place:decisive LNil $x $places)
       (((some LNil) $rest)
        ((some $slots)
         (LCons (gslt:bad "a condition asks about a name outside of the binders around it: declare the name, and it does not mention them, or ask below them with scopedStep or in an inference" ($name $x)) $rest))
        (none
         (if (gslt:member $x $binders)
             (LCons (gslt:bad "a condition names a binder that does not stand around it: a rewrite asks below binders only a step on a name and a test of all members" ($name $x)) $rest)
             $rest))))))

; ---- names that a rewrite or an equation applies ----
; In  Comm: for(y <- x) p | x!(q) ~> ?p[@q];  p is a function of y. A name with arguments has to have the sort of a function
; for the compiler, so it gets the one that its places tell. Where it stands without arguments, below its binders, it gets
; them: ?p[y]. The other names need no declaration in a rewrite, nor does one that stands outside of all binders in the
; place of a function, as f in  (Map f (Cons x xs)) ~> (Cons ?f[x] (Map f xs)).
(= (undeclared:functions $items $clauses)
   (if (== (gslt:collect-fields undeclared:applied-in $clauses) LNil) (Ok $clauses)
       (case (undeclared:naming $items)
         (((Naming $constants $signature)
           (let $read (undeclared:each-function $signature $clauses) (case (handed:wrong $read) ((LNil (Ok $read)) ($some (gslt:all-bad $some))))))
          ($bad $bad)))))
(= (undeclared:each-function $signature LNil) LNil)
(= (undeclared:each-function $signature (LCons (item $origin $label $body) $clauses))
   (let $rest (undeclared:each-function $signature $clauses)
     (LCons
       (case $body
         (((drewrite $clause) (case (undeclared:function-in $signature $clause) (((Ok $rewrite) (item $origin $label (drewrite $rewrite))) ($bad $bad))))
          ((dequation $clause2) (case (undeclared:function-in $signature $clause2) (((Ok $equation) (item $origin $label (dequation $equation))) ($bad2 $bad2))))
          ($other (item $origin $label $body))))
       $rest)))
(= (undeclared:applied-in (item $origin $label $body))
   (case $body (((drewrite $rewrite) (undeclared:applied $rewrite)) ((dequation $equation) (undeclared:applied $equation)) ($other LNil))))
(= (undeclared:applied ($kind $name $context $premises $left $right $b))
   ; A freshness test can use an application. It cannot change which
   ; binders the other occurrences of its head may depend on.
   (let* (($places (LCons $left (LCons $right (place:patterns $premises))))
          ($all (gslt:append $places (undeclared:kept-from $premises)))
          ($heads (gslt:dedup (gslt:filter-out (undeclared:heads $all) (gslt:context-names $context)))))
     (if (== $heads LNil) LNil (undeclared:not-alone $heads (below:places-in LNil $places)))))
; The terms behind #
(= (undeclared:kept-from LNil) LNil)
(= (undeclared:kept-from (LCons $premise $premises))
   (let $rest (undeclared:kept-from $premises) (case $premise (((fresh $x $term) (LCons $term $rest)) ($other $rest)))))
(= (undeclared:not-alone LNil $places) LNil)
(= (undeclared:not-alone (LCons $x $names) $places)
   (let $rest (undeclared:not-alone $names $places) (if (== (place:decisive LNil $x $places) (some LNil)) $rest (LCons $x $rest))))
(= (undeclared:heads LNil) LNil)
(= (undeclared:heads (LCons $pattern $patterns)) (gslt:append (gslt:invoked-names $pattern) (undeclared:heads $patterns)))

(= (undeclared:function-in $signature ($kind $name $context $premises $left $right $b))
   (let $names (undeclared:applied ($kind $name $context $premises $left $right $b))
     (if (== $names LNil) (Ok ($kind $name $context $premises $left $right $b))
         (let* (($sides (LCons $left (LCons $right LNil))) ($clause (below:clause LNil $names LNil))
                ($edit (below:edit $clause (below:only $names (below:places-in LNil $sides)) LNil 0))
                ($l (below:term $edit LNil 0 $left)) ($r (below:term $edit LNil 0 $right))
                ($all (gslt:dedup (gslt:append (undeclared:open $context $premises $l $r) $names)))
                ($vars (case $b (((parameters $vs) $vs) ($none LNil)))))
           (case (gslt:bad-in ($l $r))
             (((some (gslt:bad $why $detail)) (gslt:bad $why ($name $detail)))
              (none
                (case (undeclared:sorts-with $signature $vars $context $all $names $premises (note:both $l $r))
                  (((Sorts $found)
                    (let $known (undeclared:listed $names $found) (Ok ($kind $name (gslt:append $context $known) $premises $l $r $b))))
                   ((Apart $which $sorts) (undeclared:apart $name $which $sorts))
                   (unknown-yet (gslt:bad "nothing gives a name without a declaration its sort" ($name $names)))
                   ((gslt:bad $why2 $detail2) (gslt:bad $why2 ($name $detail2))))))))))))

; ---- the sorts of the places ----
; (Sorts FOUND) with ("x" TYPE) for each open name, (Apart NAME SORTS) or what is wrong
(= (undeclared:sorts $signature $vars $formals $open $premises $goal)
   (undeclared:sorts-with $signature $vars $formals $open $open $premises $goal))
; Only the sorts of the names that are WANTED have to be found. GOAL can also be the two sides of a rewrite.
(= (undeclared:sorts-with $signature $vars $formals $open $wanted $premises $goal)
   (let* (((Signature $kind $kinds $ops $judgments $outer) $signature)
          ((Env $args $free $_1) (scheme:rule-env $signature $vars $formals))
          ($within (scheme:under $signature $args)) ($scope (gslt:append $free (undeclared:marked $open)))
          ((Conditions $_2 $before) (scheme:conditions $within $args $scope LNil calls 0 $premises))
          ($after (undeclared:ends $within $args $scope $goal))
          ((Checks $checks $wrong) (undeclared:readable (gslt:append $before $after)))
          ((Places $placed $carried $subst) (undeclared:places $checks LNil))
          ((Carried $waiting $start) (undeclared:carry $carried $subst)))
     (case (undeclared:joined $placed LNil $start)
       (((Joined $sorts $met)
         (let* (($all (undeclared:parameter-found $args $formals $sorts (undeclared:carry-all $waiting $met)))
                ($found (undeclared:types $kinds $args $sorts $all $wanted)))
           (case (gslt:bad-in $found)
             ((none (Sorts $found))
              ((some $bad)
               (case $wrong
                 (((some (gslt:bad "unavailable judgment signature" $judgment)) unknown-yet)
                  ((some (gslt:bad "unknown constructor in a scheme" $constructor)) unknown-yet)
                  ((some $first) $first)
                  ($none $bad))))))))
        ((Apart $which $places)
         (let $different (gslt:dedup (undeclared:type-list $kinds $args $places)) (Apart $which $different)))))))
(= (undeclared:ends $signature $args $scope $goal)
   (case $goal
     (((note:both $left $right)
       (let (Ends $a $b $l $r $checks) (scheme:endpoints $signature $scope LNil result $left $right) (LCons (direction $a $b) $checks)))
      ($judgment (let (Conditions $_ $checks2) (scheme:premise $signature $args $scope LNil result $judgment) $checks2)))))
(= (undeclared:marked LNil) LNil)
(= (undeclared:marked (LCons $name $names)) (LCons ($name scheme:undeclared) (undeclared:marked $names)))
; The places that can be read, and the first one that cannot: an unknown constructor or judgment, a wrong number of
; arguments. If all names have their sorts from other places, the check of the whole inference tells it.
(= (undeclared:readable $checks)
   (case (gslt:bad-in $checks)
     ((none (Checks $checks none))
      ($wrong (let $good (undeclared:without-bad $checks) (Checks $good $wrong))))))
(= (undeclared:without-bad LNil) LNil)
(= (undeclared:without-bad (LCons $check $checks))
   (let $rest (undeclared:without-bad $checks) (case (gslt:bad-in $check) ((none (LCons $check $rest)) ($wrong $rest)))))
; What holds without regard to the names is solved first. What contradicts itself there is left to that check, too.
(= (undeclared:places LNil $subst) (Places LNil LNil $subst))
(= (undeclared:places (LCons $check $checks) $subst)
   (case $check
     (((same $a $b) (undeclared:places $checks (undeclared:met $a $b $subst)))
      ($other
       (let (Places $placed $carried $all) (undeclared:places $checks $subst)
         (case $other
           (((scheme:placed $name $sort) (Places (LCons ($name $sort) $placed) $carried $all))
            ($collection (Places $placed (LCons $collection $carried) $all)))))))))
(= (undeclared:met $a $b $subst) (case (logic:unify $a $b $subst 0) (((OkS $next $count) $next) (Fail $subst))))
(= (undeclared:meet LNil $subst) $subst)
(= (undeclared:meet (LCons $check $checks) $subst)
   (undeclared:meet $checks (case $check (((same $a $b) (undeclared:met $a $b $subst)) ((direction $c $d) (undeclared:met $c $d $subst)) ($other $subst)))))
; The collections whose sort is known now, (Carried WAITING SUBST) with those that still wait
(= (undeclared:carry $carried $subst)
   (case (scheme:first-carried $carried $subst)
     (((Known $checks $others) (undeclared:carry $others (undeclared:meet $checks $subst)))
      (none (Carried $carried $subst)))))
(= (undeclared:carry-all $carried $subst)
   (case (undeclared:carry $carried $subst)
     (((Carried LNil $end) $end)
      ((Carried (LCons (scheme:carried $result $structure $options) $rest) $now)
       (undeclared:carry-all $rest (undeclared:met $result $structure $now))))))
; All places of each name have one sort, (Joined SORTS SUBST), or those of a name do not, (Apart NAME SORTS).
(= (undeclared:joined $placed $sorts $subst) (undeclared:join $placed $placed $sorts $subst))
(= (undeclared:join $all LNil $sorts $subst) (Joined $sorts $subst))
(= (undeclared:join $all (LCons ($name $sort) $placed) $sorts $subst)
   (case (gslt:lookup-type $sorts $name)
     ((none (undeclared:join $all $placed (LCons ($name $sort) $sorts) $subst))
      ((some $first)
       (case (logic:unify $first $sort $subst 0)
         (((OkS $next $count) (undeclared:join $all $placed $sorts $next))
          (Fail (let $places (undeclared:sorts-of $name $all $subst) (Apart $name $places)))))))))
(= (undeclared:sorts-of $name LNil $subst) LNil)
(= (undeclared:sorts-of $name (LCons ($other $sort) $placed) $subst)
   (let $more (undeclared:sorts-of $name $placed $subst)
     (if (if (== $other $name) (logic:is-ground $subst $sort) False)
         (let $here (logic:walk-deep $subst $sort) (LCons $here $more)) $more)))
; Where the places leave one sort open and the inference has one sort parameter that no declaration uses, it is this one:
;   First[T] . |- member(x, (Cons x xs))
(= (undeclared:parameter-found $args $formals $sorts $subst)
   (case $args
     (((LCons ($sort $formal) LNil)
       (case (gslt:dedup (undeclared:unknown-in $subst $sorts))
         (((LCons $unknown LNil)
           (if (gslt:member $sort (undeclared:used-sorts $formals)) $subst (undeclared:met $unknown $formal $subst)))
          ($others $subst))))
      ($several $subst))))
(= (undeclared:unknown-in $subst LNil) LNil)
(= (undeclared:unknown-in $subst (LCons ($name $sort) $sorts))
   (gslt:append (undeclared:unknown (logic:walk-deep $subst $sort)) (undeclared:unknown-in $subst $sorts)))
(= (undeclared:unknown $code)
   (case $code
     (((LVar $id $level) (LCons $code LNil))
      ((apply $head $fields) (gslt:collect-fields undeclared:unknown $fields))
      ($other LNil))))
(= (undeclared:used-sorts LNil) LNil)
(= (undeclared:used-sorts (LCons ($name $type) $rest)) (gslt:append (gslt:base-sorts $type) (undeclared:used-sorts $rest)))

; ---- a sort as a declaration writes it ----
(= (undeclared:types $kinds $args $sorts $subst LNil) LNil)
(= (undeclared:types $kinds $args $sorts $subst (LCons $name $names))
   (LCons
     (case (gslt:lookup-type $sorts $name)
       (((some $sort)
         (if (logic:is-ground $subst $sort) ($name (undeclared:type $kinds $args (logic:walk-deep $subst $sort)))
             (gslt:bad "nothing gives a name without a declaration its sort" (undeclared:called $name))))
        ($none (gslt:bad "nothing gives a name without a declaration its sort" (undeclared:called $name)))))
     (undeclared:types $kinds $args $sorts $subst $names)))
; scheme:code read backwards
(= (undeclared:type $kinds $args $code)
   (case $code
     (((apply $head $fields)
       (case ($head $fields)
         (((Arrow (LCons $a (LCons $b LNil))) (tarrow (undeclared:type $kinds $args $a) (undeclared:type $kinds $args $b)))
          ((Multi (LCons $c LNil)) (tmulti (undeclared:type $kinds $args $c)))
          ((HashBag (LCons $d LNil)) (tcoll bag (undeclared:type $kinds $args $d)))
          ((HashSet (LCons $e LNil)) (tcoll set (undeclared:type $kinds $args $e)))
          ((Vec (LCons $f LNil)) (tcoll vec (undeclared:type $kinds $args $f)))
          ($named
           (let ($sort $arity) (undeclared:sort-of $kinds $head)
             (if (> $arity 0) (tfamily $sort (undeclared:type-list $kinds $args $fields))
                 (tbase (if (== $fields LNil) $sort (apply $sort $fields)))))))))
      ((sort-pi $name $from $to) (tpi $name (undeclared:type $kinds $args $from) (undeclared:type $kinds $args $to)))
      ((fvar $parameter) (tbase (undeclared:parameter $args $parameter)))
      ($other $other))))
(= (undeclared:type-list $kinds $args LNil) LNil)
(= (undeclared:type-list $kinds $args (LCons $code $codes))
   (LCons (undeclared:type $kinds $args $code) (undeclared:type-list $kinds $args $codes)))
(= (undeclared:sort-of LNil $code) ($code 0))
(= (undeclared:sort-of (LCons ($sort (Kind $named $arity)) $kinds) $code)
   (if (== $named $code) ($sort $arity) (undeclared:sort-of $kinds $code)))
(= (undeclared:parameter LNil $name) $name)
(= (undeclared:parameter (LCons ($sort (fvar $formal)) $args) $name)
   (if (== $formal $name) $sort (undeclared:parameter $args $name)))
