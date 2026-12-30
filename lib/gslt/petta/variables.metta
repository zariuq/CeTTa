; Which places of a name are one variable.
;
; PeTTa has one variable for each name of an equation, wherever the name stands.
; (+ (let $x 1 $x) (let $x $b $x)) compares $b with 1, and (pair (match $s (p $y)
; $y) (match $s (q $y) $y)) is a join. If one let, match, arm or lambda has all
; places of a name, the name is its variable. Otherwise the name is an unknown of
; the form that has them all, (@some $x FORM), and each place determines it or
; compares it.
;
; What a collapse finds does not go out, nor what foldall and forall go through,
; nor the body of (map-atom LIST $x BODY). What is known before goes in. The
; branches of if, the arms of case and the members of superpose never meet. A
; lambda has new variables for each call, except for names that also stand
; outside of it.

; FORM with (@some $x …) where a name needs it, and with patterns that need no
; evaluation, see below. KNOWN are the names with a value from outside. A name that
; is an unknown can have a value in a pattern, and then the pattern is a call with
; names of its own. So this goes on until no unknown is new.
(= (variable:settled $words $known $form) (variable:settled-from 1 $words $known LNil $form))
(= (variable:settled-from $round $words $known $unknowns $form)
   (let* (($plain (variable:plain-lets $words $known (gslt:format "{}" $round) $form))
          ($names (gslt:filter-out (gslt:filter-out (gslt:dedup (petta:formals $plain)) $known) (variable:unknowns $plain))) ($joined (variable:joined $names $plain))
          ($now (gslt:dedup (variable:unknowns $joined))))
     (if (== (gslt:length $now) (gslt:length $unknowns)) $joined (variable:settled-from (+ $round 1) $words $known $now $joined))))
(= (variable:unknowns $form)
   (case $form
     (((form (LCons (token "@some") (LCons (token $x) (LCons $inside LNil)))) (LCons $x (variable:unknowns $inside)))
      ((form $fields) (gslt:collect-fields variable:unknowns $fields))
      ($_ LNil))))
; FORM with (@some $x …) for these names. They have no value from outside.
(= (variable:joined LNil $form) $form)
(= (variable:joined (LCons $x $names) $form) (variable:joined $names (variable:one True "0" $x $form)))

; Nowhere, Inside if $x stands only where it does not go out, or Open.
(= (variable:place $x $form)
   (case $form
     (((token $y) (if (== $x $y) Open Nowhere))
      ((form (LCons (token $word) $operands))
       (if (== $word $x) Open
           (case (Said $word $operands)
             (((Said "collapse" $all) (variable:inside (variable:place-among $x $all)))
              ((Said "foldall" (LCons $step (LCons $all2 $first)))
               (variable:wider (variable:place-among $x (LCons $step $first)) (variable:inside (variable:place $x $all2))))
              ((Said "forall" (LCons $all3 $test)) (variable:wider (variable:place-among $x $test) (variable:inside (variable:place $x $all3))))
              ((Said "|->" (LCons $parameters $body)) (if (gslt:member $x (petta:formals $parameters)) Nowhere (variable:place-among $x $body)))
              ($_ (case (variable:each-member $word $operands)
                    (((Each $lists $names $body2)
                      (variable:wider (variable:place-among $x $lists) (variable:inside (variable:place-among $x (LCons $body2 $names)))))
                     ($_1 (variable:place-among $x $operands)))))))))
      ((form $fields) (variable:place-among $x $fields))
      ($_2 Nowhere))))
(= (variable:place-among $x LNil) Nowhere)
(= (variable:place-among $x (LCons $form $forms)) (variable:wider (variable:place $x $form) (variable:place-among $x $forms)))
(= (variable:inside $place) (if (== $place Open) Inside $place))
(= (variable:wider $a $b) (if (or (== $a Open) (== $b Open)) Open (if (== $a Nowhere) $b $a)))
(= (variable:in? $x $form) (not (== (variable:place $x $form) Nowhere)))
; (map-atom LIST $x BODY) and its like: (Each LISTS NAMES BODY).
(= (variable:each-member $word $operands)
   (case ($word $operands)
     ((("map-atom" (LCons $list (LCons (token $x) (LCons $body LNil)))) (Each (LCons $list LNil) (LCons (token $x) LNil) $body))
      (("filter-atom" (LCons $list2 (LCons (token $x2) (LCons $body2 LNil)))) (Each (LCons $list2 LNil) (LCons (token $x2) LNil) $body2))
      (("foldl-atom" (LCons $list3 (LCons $first (LCons (token $a) (LCons (token $x3) (LCons $body3 LNil))))))
       (Each (LCons $list3 (LCons $first LNil)) (LCons (token $a) (LCons (token $x3) LNil)) $body3))
      ($_ none))))

; Whether $x is one variable for several of these forms, which are evaluated one
; after the other. What does not go out meets only what comes before it.
(= (variable:meets? $x $forms) (variable:meets-after? False $x $forms))
(= (variable:meets-after? $open $x LNil) False)
(= (variable:meets-after? $open $x (LCons $form $forms))
   (case (variable:place $x $form)
     ((Nowhere (variable:meets-after? $open $x $forms))
      (Inside (if $open True (variable:meets-after? False $x $forms)))
      (Open (if (or $open (variable:itself? $x $form)) True (variable:meets-after? True $x $forms))))))
(= (variable:itself? $x $form)
   (case $form (((token $y) (== $x $y)) ((form (LCons (token "@written") $written)) (variable:in? $x (form $written))) ($_ False))))

; ALONE says that $x stands nowhere outside of FORM. AT is where the form stands,
; for new names.
(= (variable:one $alone $at $x $form)
   (if (not (variable:in? $x $form)) $form
       (case $form
         (((form (LCons (token $word) $operands))
           (case (Said $word $operands)
             (((Said "let" (LCons $pattern (LCons $value (LCons $body LNil)))) (variable:in-scope $alone $at $x $form "let" $pattern $value $body))
              ((Said "match" (LCons $space (LCons $atom (LCons $body2 LNil)))) (variable:in-scope $alone $at $x $form "match" $atom $space $body2))
              ((Said "let*" (LCons (form $pairs) (LCons $body3 LNil))) (variable:as-let $alone $at $x $form (program:nested-lets $pairs $body3)))
              ((Said "chain" (LCons $value4 (LCons $pattern4 (LCons $body4 LNil)))) (variable:as-let $alone $at $x $form (petta:form3 "let" $pattern4 $value4 $body4)))
              ((Said "case" (LCons $value5 (LCons (form $arms) LNil)))
               (if (and (== (variable:place $x $value5) Open) (variable:in? $x (form $arms))) (variable:some $at $x $form)
                   (petta:form2 "case" (variable:one False (code:into $at 1) $x $value5) (form (variable:arms $at 2 $x $arms)))))
              ((Said "if" (LCons $condition $branches))
               (if (and (== (variable:place $x $condition) Open) (variable:in? $x (form $branches))) (variable:some $at $x $form)
                   (form (LCons (token "if") (variable:each False $at 1 $x (LCons $condition $branches))))))
              ((Said "superpose" (LCons (form $members) LNil)) (petta:form1 "superpose" (form (variable:each False $at 1 $x $members))))
              ((Said "hyperpose" (LCons (form $members2) LNil)) (petta:form1 "hyperpose" (form (variable:each False $at 1 $x $members2))))
              ((Said "|->" (LCons $parameters (LCons $body6 LNil)))
               (if $alone (petta:form2 "|->" $parameters (variable:one True (code:into $at 2) $x $body6)) (variable:some $at $x $form)))
              ((Said "quote" $_) (variable:some $at $x $form))
              ((Said "eval" $_4) (variable:some $at $x $form))
              ((Said "@written" $_5) (variable:some $at $x $form))
              ((Said "add-atom" (LCons $space7 $atom7)) (if (variable:in? $x (form $atom7)) (variable:some $at $x $form) (variable:among $alone $at $x $form)))
              ((Said "remove-atom" (LCons $space8 $atom8)) (if (variable:in? $x (form $atom8)) (variable:some $at $x $form) (variable:among $alone $at $x $form)))
              ((Said "@some" (LCons $y (LCons $inside LNil))) (petta:form2 "@some" $y (variable:one $alone (code:into $at 2) $x $inside)))
              ($_1 (case (variable:each-member $word $operands)
                     (((Each $lists $names $body9)
                       (if (and (== (variable:place-among $x $lists) Open) (variable:in? $x (form (LCons $body9 $names)))) (variable:some $at $x $form)
                           (let $first (variable:each False $at 1 $x $lists)
                             (form (LCons (token $word)
                               (gslt:append $first
                                 (gslt:append $names (LCons (if (gslt:member (token $x) $names) $body9 (variable:one $alone (code:into $at 9) $x $body9)) LNil))))))))
                      ($_2 (variable:among $alone $at $x $form))))))))
          ((form $fields) (variable:among $alone $at $x $form))
          ($_3 (variable:some $at $x $form))))))
; A call, or any other form with its parts one after the other.
(= (variable:among $alone $at $x (form $fields))
   (if (variable:meets? $x $fields) (variable:some $at $x (form $fields)) (form (variable:each $alone $at 0 $x $fields))))
(= (variable:each $alone $at $n $x $forms)
   (variable:each-from (if $alone (== (variable:count $x $forms) 1) False) $at $n $x $forms))
(= (variable:each-from $alone $at $n $x LNil) LNil)
(= (variable:each-from $alone $at $n $x (LCons $form $forms))
   (LCons (variable:one $alone (code:into $at $n) $x $form) (variable:each-from $alone $at (+ $n 1) $x $forms)))
(= (variable:count $x LNil) 0)
(= (variable:count $x (LCons $form $forms)) (+ (if (variable:in? $x $form) 1 0) (variable:count $x $forms)))
; (let PATTERN VALUE BODY), (match SPACE PATTERN BODY): the value comes first.
(= (variable:in-scope $alone $at $x $form $word $pattern $value $body)
   (if (gslt:member $x (petta:formals $pattern))
       (if (== (variable:place $x $value) Open) (variable:some $at $x $form)
           (variable:scoped $word $pattern (variable:one False (code:into $at 1) $x $value) $body))
       (if (variable:meets? $x (LCons $value (LCons $body LNil))) (variable:some $at $x $form)
           (let (LCons $value1 (LCons $body1 LNil)) (variable:each $alone $at 1 $x (LCons $value (LCons $body LNil)))
             (variable:scoped $word $pattern $value1 $body1)))))
(= (variable:scoped $word $pattern $value $body)
   (if (== $word "let") (petta:form3 "let" $pattern $value $body) (petta:form3 "match" $value $pattern $body)))
; What is another way to write some lets stays as it is, if nothing changes.
(= (variable:as-let $alone $at $x $form $lets)
   (let $changed (variable:one $alone $at $x $lets) (if (== (Key $changed) (Key $lets)) $form $changed)))
(= (variable:arms $at $n $x LNil) LNil)
(= (variable:arms $at $n $x (LCons $arm $arms))
   (LCons
     (case $arm
       (((form (LCons $pattern (LCons $body LNil)))
         (if (gslt:member $x (petta:formals $pattern)) $arm (form (LCons $pattern (LCons (variable:one False (code:into $at $n) $x $body) LNil)))))
        ($_ $arm)))
     (variable:arms $at (+ $n 1) $x $arms)))

; $x as an unknown of FORM. The body of (map-atom LIST $x BODY) has a copy of
; what has no value yet. If $x stands nowhere before, it gets another name there.
; Otherwise only a run knows whether it has a value.
(= (variable:some $at $x $form)
   (let (Copied $_ $own) (variable:copied False $at $x $form) (petta:form2 "@some" (token $x) $own)))
; (Copied BEFORE FORM): whether $x can have a value after it.
(= (variable:copied $before $at $x $form)
   (if (not (variable:in? $x $form)) (Copied $before $form)
       (case $form
         (((form (LCons (token $word) $operands))
           (case (Said $word $operands)
             (((Said "collapse" (LCons $all LNil))
               (let (Copied $_ $one) (variable:copied $before (code:into $at 1) $x $all) (Copied $before (petta:form1 "collapse" $one))))
              ((Said "let" (LCons $pattern (LCons $value (LCons $body LNil))))
               (let* (((Copied $then $value1) (variable:copied $before (code:into $at 1) $x $value))
                      ((Copied $last $body1) (variable:copied (if (gslt:member $x (petta:formals $pattern)) True $then) (code:into $at 2) $x $body)))
                 (Copied $last (petta:form3 "let" $pattern $value1 $body1))))
              ((Said "|->" (LCons $parameters $_1))
               (if (gslt:member $x (petta:formals $parameters)) (Copied $before $form) (variable:copied-each $before $at 0 $x (LCons (token $word) $operands))))
              ($_2 (case (variable:each-member $word $operands)
                     (((Each $lists $names $body3)
                       (let (Copied $after (form $lists1)) (variable:copied-each $before $at 0 $x $lists)
                         (if (variable:in? $x (form (LCons $body3 $names)))
                             (if $after (Copied True (gslt:bad "only a run can tell whether this variable has a value before each member" $x))
                                 (let* (($new (LCons ($x (token (gslt:format "{} {}_" (unfold:own-name $x) $at))) LNil)) ($names1 (code:put-all $new $names)) ($body4 (code:put $new $body3)))
                                   (Copied $after (form (LCons (token $word) (gslt:append $lists1 (gslt:append $names1 (LCons $body4 LNil))))))))
                             (Copied $after (form (LCons (token $word) (gslt:append $lists1 (gslt:append $names (LCons $body3 LNil)))))))))
                      ($_3 (variable:copied-each $before $at 0 $x (LCons (token $word) $operands)))))))))
          ((form $fields) (variable:copied-each $before $at 0 $x $fields))
          ($_4 (Copied True $form))))))
(= (variable:copied-each $before $at $n $x LNil) (Copied $before (form LNil)))
(= (variable:copied-each $before $at $n $x (LCons $form $forms))
   (let* (((Copied $then $one) (variable:copied $before (code:into $at $n) $x $form)) ((Copied $last (form $more)) (variable:copied-each $then $at (+ $n 1) $x $forms)))
     (Copied $last (form (LCons $one $more)))))

; ---- patterns of a let ----
; PeTTa evaluates the pattern of a let. So a variable takes the place of a call in
; it, (undo (sound $k)), and a let compares this variable with the call, for some
; $k. An expression with a variable at its head is a call too, if this variable
; has a value. (@data PATTERN) is what stands under quote. FORM comes back with
; patterns that need no evaluation. KNOWN are the names with a value.
(= (variable:plain-lets $words $known $at $form)
   (case $form
     (((form (LCons (token $word) $operands))
       (case (Said $word $operands)
         (((Said "let" (LCons $pattern (LCons $value (LCons $body LNil))))
           ; PeTTa calls what stands in the pattern first, and then what is in the value.
           (let (Lifted $plain $calls) (program:lifted $words (Let $known) (gslt:format "b{}" $at) $pattern)
             (if (== $calls LNil)
                 (petta:form3 "let" $plain (variable:plain-lets $words $known (code:into $at 1) $value)
                   (variable:plain-lets $words (gslt:append (petta:formals $plain) $known) (code:into $at 2) $body))
                 (variable:plain-lets $words $known (code:into $at 3) (program:nested-lets $calls (petta:form3 "let" $plain $value $body))))))
          ((Said "match" (LCons $space (LCons $atom (LCons $body2 LNil))))
           (petta:form3 "match" (variable:plain-lets $words $known (code:into $at 1) $space) $atom
             (variable:plain-lets $words (gslt:append (petta:formals $atom) $known) (code:into $at 2) $body2)))
          ((Said "let*" (LCons (form $pairs) (LCons $body3 LNil))) (variable:plain-as-let $words $known $at $form (program:nested-lets $pairs $body3)))
          ((Said "chain" (LCons $value4 (LCons $pattern4 (LCons $body4 LNil)))) (variable:plain-as-let $words $known $at $form (petta:form3 "let" $pattern4 $value4 $body4)))
          ((Said "case" (LCons $value5 (LCons (form $arms) LNil)))
           (petta:form2 "case" (variable:plain-lets $words $known (code:into $at 1) $value5) (form (variable:plain-arms $words $known $at 2 $arms))))
          ((Said "|->" (LCons $parameters (LCons $body6 LNil)))
           (petta:form2 "|->" $parameters (variable:plain-lets $words (gslt:append (petta:formals $parameters) $known) (code:into $at 1) $body6)))
          ((Said "quote" $written9)
           (let $kinds (program:kinds-for $words "quote" 1) (if (== $kinds LNil) $form (form (LCons (token "quote") (variable:plain-operands $words $known $at 1 $kinds $written9))))))
          ((Said "eval" $_5) $form)
          ((Said "@written" $_6) $form)
          ((Said "switch" (LCons $value8 (LCons (form $arms8) LNil)))
           (variable:plain-lets $words $known $at (petta:form2 "case" $value8 (form (variable:without-empty $arms8)))))
          ((Said "sealed" (LCons (form $sealed) (LCons $body8 LNil)))
           (let $new (program:own-variables $at (petta:formals (form $sealed)))
             (variable:plain-lets $words $known (code:into $at 1) (variable:sealed $new (code:put $new $body8)))))
          ((Said "@some" (LCons (token $x) (LCons $inside LNil)))
           (petta:form2 "@some" (token $x) (variable:plain-lets $words (LCons $x $known) (code:into $at 1) $inside)))
          ($_1 (case (variable:each-member $word $operands)
                 (((Each $lists $names $body7)
                   (form (LCons (token $word)
                     (gslt:append (variable:plain-each $words $known $at 1 $lists)
                       (gslt:append $names (LCons (variable:plain-lets $words (gslt:append (petta:formals (form $names)) $known) (code:into $at 9) $body7) LNil))))))
                  ($_2 (form (LCons (token $word) (variable:plain-operands $words $known $at 1 (program:kinds-for $words $word (gslt:length $operands)) $operands))))))))))
      ((form (LCons (form $inner) $operands2))
       (form (LCons (variable:plain-lets $words $known (code:into $at 0) (form $inner))
         (variable:plain-operands $words $known $at 1 (program:kinds-after $words (form $inner) (gslt:length $operands2)) $operands2))))
      ((form $fields) (form (variable:plain-each $words $known $at 1 $fields)))
      ($_3 $form))))
(= (variable:plain-each $words $known $at $n LNil) LNil)
(= (variable:plain-each $words $known $at $n (LCons $form $forms))
   (LCons (variable:plain-lets $words $known (code:into $at $n) $form) (variable:plain-each $words $known $at (+ $n 1) $forms)))
(= (variable:without-empty LNil) LNil)
(= (variable:without-empty (LCons $arm $arms))
   (let $more (variable:without-empty $arms) (case $arm (((form (LCons (token "Empty") $_)) $more) ($_1 (LCons $arm $more))))))
(= (variable:sealed LNil $form) $form)
(= (variable:sealed (LCons ($x $new) $rest) $form) (petta:form2 "@some" $new (variable:sealed $rest $form)))
; What a function takes as it is written, by its declaration, is (@written FORM).
(= (variable:plain-operands $words $known $at $n $kinds LNil) LNil)
(= (variable:plain-operands $words $known $at $n $kinds (LCons $form $forms))
   (case $kinds
     (((LCons Written $more)
       (LCons (case $form (((form (LCons (token "@written") $_)) $form) ($_1 (petta:form1 "@written" $form))))
         (variable:plain-operands $words $known $at (+ $n 1) $more $forms)))
      ((LCons $_2 $more2)
       (LCons (variable:plain-lets $words $known (code:into $at $n) $form) (variable:plain-operands $words $known $at (+ $n 1) $more2 $forms)))
      ($_3 (variable:plain-each $words $known $at $n (LCons $form $forms))))))
(= (variable:plain-as-let $words $known $at $form $lets)
   (let $plain (variable:plain-lets $words $known $at $lets) (if (== (Key $plain) (Key $lets)) $form $plain)))
(= (variable:plain-arms $words $known $at $n LNil) LNil)
(= (variable:plain-arms $words $known $at $n (LCons $arm $arms))
   (LCons
     (case $arm
       (((form (LCons $pattern (LCons $body LNil)))
         (form (LCons $pattern (LCons (variable:plain-lets $words (gslt:append (petta:formals $pattern) $known) (code:into $at $n) $body) LNil))))
        ($_ $arm)))
     (variable:plain-arms $words $known $at (+ $n 1) $arms)))
