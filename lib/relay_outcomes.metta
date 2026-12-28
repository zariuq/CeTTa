; When the caller asks only for possible final bags, two
; routes with equal outputs and consumption can share reads.
; Their positions and multiplicity cannot then be recovered.
!(import! &self session)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

(= (outcome:item (transform $name $take $read (make (Returned $tag $i $answer))))
   (let* (($linear (sort-atom (cdr-atom $take))) ($hold (cdr-atom $read)))
     (quote (Effect $name $linear $hold (Returned $tag outcome $answer)))))

(= (outcome:covers (Effect $k $take $read $make) (Effect $j $take2 $read2 $make2))
   (and (== $make $make2) (and (== $take $take2) (ev:subset $read $read2))))

(= (outcome:insert $effects $new)
   (if (foldl-atom $effects False $found $old (or $found (outcome:covers $old $new)))
       $effects
       (cons-atom $new (filter-atom $effects $old (not (outcome:covers $new $old))))))

(= (outcome:rule (Effect $name $linear $hold $returned))
   (let* (($take (cons-atom take $linear)) ($read (cons-atom read $hold)))
     (quote (transform $name $take $read (make $returned)))))

(= (outcome:rules $rs)
   (let $keep (foldl-atom $rs () $acc $row (outcome:insert $acc (outcome:item $row)))
     (map-atom (reverse $keep) $item (outcome:rule $item))))

(= (outcome:compile $tag $session) (outcome:project (session:compile $tag $session)))
(= (outcome:project $request)
   (case $request
     (((Requires $premise (Transform $body $projection))
       (let $shapes (cons-atom (quote (step one)) (outcome:rules (cdr-atom $body)))
         (quote (Requires $premise (Transform $shapes $projection)))))
      ($other $other))))
(= (outcome:grant $owner $tag $session)
   (case (outcome:compile $tag $session)
     (((Requires $premise $t) (world:grant $owner (quote (Requires $premise $t))))
      ($bad $bad))))
