; To image a provider header, open its telescope on rigid indices.
; A source index occurring in the sort vector can be read back from
; that position. Reapply the entire source telescope to check repeated
; occurrences and binding. Indices with no determined value stay open.
(= (gslt:read-index $sorts $index LNil) (gslt:bound-index-atom $index))
(= (gslt:read-index $sorts $index (LCons $path $more))
   (case (gslt:equation-place $sorts $path 0 LNil)
     (((EquationPlace $value $_ $_2)
       (if (== (gslt:free-index-depth $value 0) 0)
           $value (gslt:read-index $sorts $index $more)))
      ($_3 (gslt:read-index $sorts $index $more)))))

(= (gslt:table-indices $schema $sorts $count)
   (if (== $count 0) LNil
       (let* (($i (- $count 1))
              ($places (gslt:equation-hole-paths $schema $i LNil)))
         (LCons (gslt:read-index $sorts $i $places) (gslt:table-indices $schema $sorts $i)))))

; Read the indices determined by the header once. The result retains
; the rigid operands for checking operations on all possible tuples.
(= (provider:header $map $name $sorts $source $target $profile)
   (let* (($n (gslt:length (gslt:port-types $source)))
          ($rigid (gslt:tuple-list (gslt:rigid-arguments $n))))
     (case (gslt:table-shape $source $rigid $profile)
       (((Ok $schema)
         (let $indices (gslt:table-indices $schema $sorts $n)
           (case (gslt:table-shape $source $indices $profile)
             (((Ok $old)
               (if (gslt:alpha-eq $old $sorts)
                   (let* (($image (gslt:judgment-image $map $name))
                          ($args (gslt:stage-term-arguments $map LNil 0 $indices))
                          ($new (gslt:render-image-fields $image $args)))
                     (case (gslt:table-shape $target $new $profile)
                       (((Ok $types) (Ok (Header $image $types $rigid)))
                        ($bad $bad))))
                   (TransportPending source-provider-telescope ($name $sorts))))
              ($bad $bad)))))
        ($bad $bad)))))

; A header fixes the indices of its dependent types. It does not fix
; the channel action. Compare the latter on distinct rigid operands,
; including under any binders introduced by field templates.
(= (provider:operands $map $name $sorts $profile)
   (case (gslt:lookup-type (gslt:interp-collections $map) (QueryTypes $name))
     (((some (Telescopes $source $target))
       (case (provider:header $map $name $sorts $source $target $profile)
         (((Ok (Header $image $types $args))
           (if (== (gslt:free-index-depth $types 0) 0)
               (case (classes:applications (gslt:render-image-fields $image $args) $profile)
                 (((Ok $fields) (Ok (Ports (gslt:judgment-target $image) $types $args $fields)))
                  ($bad $bad)))
               (TransportPending dependent-provider-ports $name)))
          ($bad $bad))))
      (none (TransportPending provider-telescope $name)))))

; Built-in membership reads the whole carrier first, then an element
; of its mapped sort. Reordering the carrier is handled by the ordinary
; member citation image. The port action must retain that same pair.
(= (provider:members $map $name $sorts $profile)
   (case (provider:operands $map $name $sorts $profile)
     (((Ok (Ports $label $types $args $fields))
       (if (and (gslt:alpha-eq $args $fields)
                (gslt:alpha-eq (gslt:stage-sort $map $sorts) $types))
           (Ok (LCons (collection-members $label $types) LNil))
           (TransportPending collection-provider-ports $name)))
      ($bad $bad))))

; A native endpoint reads one position directly or packs a sequence
; of positions with a constructor. Its partner must use the complement.
(= (provider:end $side $expression)
   (if (gslt:map-section $side $expression)
       (case (gslt:receipt-fields $side $expression)
         (((LCons $sort (LCons $head $ports))
           (if (== (get-type $head) Number)
               (if (== $ports LNil) (End $sort none (LCons $head LNil)) none)
               (End $sort (some $head) $ports)))
          ($_ none)))
       none))

(= (provider:term $map none (LCons $arg LNil)) $arg)
(= (provider:term $map (some $head) $args) (gslt:stage-application $map $head $args))

(= (provider:channels $map $args $from $to $profile)
   (case (Pair (provider:end from $from) (provider:end to $to))
     (((Pair (End $s $f $ins) (End $t $g $outs))
       (if (gslt:permutation (gslt:range-from 0 (gslt:length $args)) (gslt:append $ins $outs))
           (let* (($x (provider:term $map $f (gslt:select-ports $ins $args)))
                  ($y (provider:term $map $g (gslt:select-ports $outs $args)))
                  ($request (Channels (gslt:stage-sort $map $s) $x (gslt:stage-sort $map $t) $y)))
             (case (gslt:bad-in $request)
               ((none (classes:applications $request $profile))
                ((some $bad) $bad))))
           (gslt:bad "relation endpoints must use each port exactly once" ($from $to))))
      ($_ (gslt:bad "a relation step needs two endpoints" ($from $to))))))

; A supplied interpretation resolves even equal field templates. Check
; its actual selectors on the projected fields rather than choosing an
; arbitrary order for indistinguishable fields.
(= (provider:receiving $label $types LNil) none)
(= (provider:receiving $label $types (LCons $entry $rest))
   (case $entry
     (((relation-step $other $sorts $_ $_2)
       (if (gslt:alpha-eq ($other $sorts) ($label $types)) (some $entry)
           (provider:receiving $label $types $rest)))
      ($_3 (provider:receiving $label $types $rest)))))

(= (provider:check $name $channels $fields $entry $profile)
   (let (relation-step $_ $_2 $from $to) $entry
     (case (provider:channels (gslt:interp-empty) $fields $from $to $profile)
       (((Ok $actual)
         (if (gslt:alpha-eq $channels $actual)
             (Ok (LCons $entry LNil))
             (TransportPending step-provider-ports $name)))
        ($bad $bad)))))

; Without an explicit receiver, consider both possible shapes of each
; endpoint. A unique solution supplies a declaration to check. Ambiguous
; port positions or decompositions require a receiving interpretation.
(= (provider:positions $fields LNil) (some LNil))
(= (provider:positions $fields (LCons $arg $rest))
   (case (Pair (gslt:index-of $arg $fields 0) (provider:positions $fields $rest))
     (((Pair (some $i) (some $tail)) (some (LCons $i $tail)))
      ($_ none))))

(= (provider:options $tag $type $value $fields)
   (let $one (case (gslt:index-of $value $fields 0)
          (((some $i) (LCons (Option (gslt:prepend-field $tag ($type $i)) (LCons $i LNil)) LNil))
           (none LNil)))
     (if (and (== (get-metatype $value) Expression) (not (== $value ())))
         (let ($head $args) (decons-atom $value)
           (if (== (get-type $head) String)
               (case (provider:positions $fields (gslt:tuple-list $args))
                 (((some $ports)
                   (let $end (gslt:prepend-field $tag (gslt:prepend-field $type (gslt:tagged $head $ports)))
                     (LCons (Option $end $ports) $one)))
                  (none $one)))
               $one))
         $one)))

(= (provider:outputs $all $from $ins LNil $more) $more)
(= (provider:outputs $all $from $ins (LCons (Option $to $outs) $rest) $more)
   (let $tail (provider:outputs $all $from $ins $rest $more)
     (if (gslt:permutation $all (gslt:append $ins $outs))
         (LCons (Pair $from $to) $tail) $tail)))
(= (provider:plans $all LNil $outputs) LNil)
(= (provider:plans $all (LCons (Option $from $ins) $rest) $outputs)
   (provider:outputs $all $from $ins $outputs (provider:plans $all $rest $outputs)))

(= (provider:step $name (Ports $label $types $args $fields) $channels (some $available) $profile)
   (case (provider:receiving $label $types $available)
     (((some $entry) (provider:check $name $channels $fields $entry $profile))
      (none (gslt:refused "the receiving stage drops a relation declaration or fact"
              (relation-step $label $types))))))
(= (provider:step $name (Ports $label $types $args $fields) $channels none $profile)
   (let* (((Channels $from $x $to $y) $channels)
          ($keys (gslt:alpha-canon-list LNil $fields))
          ($ins (provider:options from $from (gslt:alpha-canon LNil $x) $keys))
          ($outs (provider:options to $to (gslt:alpha-canon LNil $y) $keys))
          ($all (gslt:range-from 0 (gslt:length $keys))))
     (case (provider:plans $all $ins $outs)
       (((LCons (Pair $left $right) LNil)
         (provider:check $name $channels $fields (relation-step $label $types $left $right) $profile))
        ($_ (TransportPending step-provider-ports $name))))))

(= (provider:transition $map $name $sorts $from $to $receiver $profile)
   (case (provider:operands $map $name $sorts $profile)
     (((Ok $ports)
       (let (Ports $_ $_2 $args $_3) $ports
         (case (provider:channels $map $args $from $to $profile)
           (((Ok $channels) (provider:step $name $ports $channels $receiver $profile))
            ($bad $bad)))))
      ($bad $bad))))
