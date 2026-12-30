; Two routes may disagree on the spelling of an operator yet have
; provably equal images on its entire telescope. Compare the domains
; first. Both images receive the same formal arguments, with earlier
; slots in scope for the types of the later ones.
(= (square:parameters LNil $result $i $names $values)
   (Parameters LNil LNil
     (gslt:type-atom (gslt:edit-type (InstantiateFormals $names $values) 0 $result))))
(= (square:parameters (LCons ($name $type) $rest) $result $i $names $values)
   (let* (($slot (format-args "slot{}" ($i)))
          ($type-at (gslt:edit-type (InstantiateFormals $names $values) 0 $type))
          ((Parameters $slots $domains $answer)
           (square:parameters $rest $result (+ $i 1) (LCons $name $names)
             (LCons (rigid-index $type-at $slot) $values))))
     (Parameters (LCons $slot $slots) (LCons (gslt:type-atom $type-at) $domains) $answer)))

(= (square:arguments LNil LNil) LNil)
(= (square:arguments (LCons $slot $slots) (LCons $type $types))
   (LCons ((Free $type) $slot) (square:arguments $slots $types)))

; Images of dependent types may contain applications of abstractions.
(= (square:sorts LNil $profile) (Ok LNil))
(= (square:sorts (LCons $sort $rest) $profile)
   (let $form (if (== (get-metatype $sort) Expression)
                  (gslt:normalize-equation-term $sort 0 $profile) (Ok $sort))
     (case $form
       (((Ok $value)
         (case (square:sorts $rest $profile)
           (((Ok $tail) (Ok (LCons $value $tail))) ($bad $bad))))
        ($bad $bad)))))

(= (square:signature $start $via $types $library $profile)
   (case (ind:route $start (gslt:receipt-fields via $via) (Symbols $types LNil LNil) $library $profile)
     (((Ok $_ (Symbols $sorts LNil LNil)) (square:sorts $sorts $profile))
      ($bad $bad))))

(= (square:template (template $n $body)) (template $n $body))
(= (square:template (packed $_ $body)) (template 1 $body))
(= (square:template (variadic $head $_)) (template 1 ($head (@rest ^0))))

(= (square:instance $image $args $profile)
   (let (template $n $body) (square:template $image)
     (if (== $n (gslt:length $args))
         (if (== $n 0) (Ok $body)
             (gslt:evaluate-proof-application $body (gslt:proof-lambdas $body $n)
               (gslt:list-to-tuple $args) $profile))
         (TransportPending operator-arity $image))))

; Treat the slots as schematic, including those omitted by one side.
; Proving an equation for a single closed instance would lose this law.
(= (square:operator (Routes $start $direct $via $program $library $profile)
                   (grule $head $sort $params $algebra $_) $left $right)
   (let* (((Parameters $slots $domains $result)
           (square:parameters (gslt:map-formals $params)
             (gslt:operator-codomain $sort $algebra) 0 LNil LNil))
          ($types (LCons $result $domains)))
     (case (Pair (square:signature $start $direct $types $library $profile)
                 (square:signature $start $via $types $library $profile))
       (((Pair (Ok (LCons $out $arguments)) (Ok $other))
         (if (gslt:alpha-eq (LCons $out $arguments) $other)
             (let $args (square:arguments $slots $arguments)
               (case (Pair (square:instance $left $args $profile)
                           (square:instance $right $args $profile))
                 (((Pair (Ok $a) (Ok $b))
                   (case (receipt:derive-under $program $head
                           (schematic (gslt:tagged parameters $slots) (premises))
                           (prove $out $a = $b) $profile)
                     (((Ok $_2) (Ok))
                      ($_3 (TransportPending operator-equation $head)))))
                  ($_4 (TransportPending operator-image $head)))))
             (TransportPending operator-sorts $head)))
        ($_5 (TransportPending operator-signature $head))))))

(= (square:operators $routes LNil LNil LNil) (Ok))
(= (square:operators $routes (LCons $op $ops) (LCons $a $left) (LCons $b $right))
   (case (if (gslt:alpha-eq $a $b) (Ok) (square:operator $routes $op $a $b))
     (((Ok) (square:operators $routes $ops $left $right)) ($bad $bad))))

; Read a schematic equation at the actual receiving stage. This also
; installs that stage's providers before opening the operator slots.
(= (square:signature-law $from $direct $via $tip (Symbols $s $ops $ports)
                         (Symbols $t $more $heads) $library $profile)
   (if (gslt:alpha-eq ($s $ports) ($t $heads))
       (case (gslt:compile-probe-stage $from $library)
         (((Ok (StageProgram $stage (Presented $q $lang $named) $pg))
           (let $start (StageProgram $stage (Presented $q $lang $named) $pg)
             (case (gslt:compile-inference-stage $tip $library)
               (((Ok (StageProgram $_ $_1 $program))
                 (square:operators (Routes $start $direct $via $program $library $profile)
                   (gslt:language-terms $lang) $ops $more))
                ($bad $bad)))))
          ($bad $bad)))
       (TransportPending vocabulary $from)))

; A path, an equation and a proper step are invariant under conversion
; of their endpoints. A judgment, a guard or a test of identity need not
; be. This permission belongs to a question and cannot certify a map by
; itself. A batch uses it only when each component can.
(= (square:ends $question $tail)
   (case $question
     (((between $x $y) (LCons $x (LCons $y $tail)))
      ((observe $_ $mode $x $y)
       (if (or (== $mode step) (or (== $mode conversion) (== $mode modulo)))
           (LCons $x (LCons $y $tail)) none))
      ($_2 none))))

(= (square:batch LNil) LNil)
(= (square:batch (LCons $q $qs))
   (case (square:batch $qs) ((none none) ($tail (square:ends $q $tail)))))

(= (square:reading $request)
   (case (ind:questions $request)
     (((Ok single) (square:ends $request LNil))
      ((Ok $list) (square:batch $list))
      ($_ none))))

; Compare actual endpoints in addition to the generic operator equations.
; A dependent field can change its type as an earlier argument changes.
(= (square:image $point $via $library $profile)
   (gslt:follow-probe-route $point (gslt:receipt-fields via $via) $library $profile))

(= (square:equal (Pair (Ok (StagePoint (StageProgram $s $_ $pg) (Object $p) $a))
                        (Ok (StagePoint (StageProgram $t $_2 $text) (Object $q) $b))) $profile)
   (if (and (gslt:same $s $t) (and (gslt:same $pg $text) (gslt:alpha-eq $p $q)))
       (if (gslt:alpha-eq $a $b) (Ok)
           (case (view:prove declared $pg $profile = $p $a $b)
             (((Ok $_3) (Ok))
              ($_4 (TransportPending endpoint-equation ($p $a $b))))))
       (TransportPending endpoint-sorts ($p $q))))

(= (square:compare $point $left $right $library $profile)
   (case (Pair (square:image $point $left $library $profile)
               (square:image $point $right $library $profile))
     (((Pair (Ok $a) (Ok $b)) (square:equal (Pair (Ok $a) (Ok $b)) $profile))
      ((Pair (Ok $_) $bad) $bad)
      ((Pair $bad $_2) $bad))))

; Close the support under the selected arrows. A path around a cycle
; may change a term. Mark the whole typed point, not just its vertex.
(= (square:children $stage $point LNil $more $library $profile) (Ok $more))
(= (square:children $stage $point (LCons (arrow $from $hop) $rest) $more $library $profile)
   (if (gslt:same $from $stage)
       (case (gslt:follow-probe-route $point (LCons $hop LNil) $library $profile)
         (((Ok $next) (square:children $stage $point $rest (LCons $next $more) $library $profile))
          ($bad $bad)))
       (square:children $stage $point $rest $more $library $profile)))

(= (square:orbit $square LNil $seen $fuel) (Ok))
(= (square:orbit (Square $from $left $right $edges $library $profile)
                 (LCons $point $rest) $seen $fuel)
   (let* (((StagePoint (StageProgram $stage $_ $_2) (Object $type) $term) $point)
          ($key (at $stage (gslt:alpha-canon LNil $type) (gslt:alpha-canon LNil $term)))
          ($law (Square $from $left $right $edges $library $profile)))
     (if (gslt:member $key $seen)
         (square:orbit $law $rest $seen $fuel)
         (if (== $fuel 0) (TransportPending endpoint-orbit $key)
             (case (if (gslt:same $stage $from)
                       (square:compare $point $left $right $library $profile) (Ok))
               (((Ok)
                 (case (square:children $stage $point $edges $rest $library $profile)
                   (((Ok $more) (square:orbit $law $more (LCons $key $seen) (- $fuel 1)))
                    ($bad $bad))))
                ($bad $bad)))))))

(= (square:all $law LNil $library $profile $fuel) (Ok))
(= (square:all $law (LCons $x $rest) $library $profile $fuel)
   (case (gslt:probe-point $x $library $profile)
     (((Ok $p)
       (case (square:orbit $law (LCons $p LNil) LNil $fuel)
         (((Ok) (square:all $law $rest $library $profile $fuel)) ($bad $bad))))
      ($bad $bad))))

; A finite visit can run out of room for the orbit. Later visits
; increase the allowance independently of which diagram is visited.
(= (square:check $permission $from $direct $via $tip $wanted $got $library $profile $where)
   (if (gslt:alpha-eq $got $wanted) (Ok)
       (case $permission
         (((AtEndpoints (LCons $point $rest) $edges $depth)
           (case (square:signature-law $from $direct $via $tip $wanted $got $library $profile)
             (((Ok)
               (square:all (Square $from $direct $via $edges $library $profile)
                 (LCons $point $rest) $library $profile (+ (+ 1 (gslt:length $edges)) $depth)))
              ($bad $bad))))
          ($_ (gslt:invalid "the two routes give different syntax actions" $where))))))

(= (square:purpose $use $edges)
   (case $use
     (((ForQuestion $request $depth)
       (case (square:reading $request)
         ((none strict) ($points (AtEndpoints $points $edges $depth)))))
      ($_ strict))))
