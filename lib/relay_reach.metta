!(import! &self pattern)

; What a search has shown: which places of a map can be reached.
;
; A map is a tuple of roads (Road FROM TO). Variables make a road a
; schema: (Road (km $n) (km (s $n))) leads from every milestone to the
; next. Places are terms.
; A map can also be one that has to be asked: (Asked LOOK), where LOOK is
; a function from a place to the tuple of places to which its roads lead.
; Nothing here knows more about such a map than LOOK tells, so whoever
; supplies LOOK sees every look and can count them. No place is looked at
; twice in one search or one check.
;
; Reports are evidence for or against "the goal can be reached":
;   (Path PLACE ...)        a walk from the start to the goal
;   (Explored (At PLACE BEFORE) ...)
;                           all places that can be reached, the newest
;                           first, each with the place from which it was
;                           entered, the start with itself; the goal is
;                           not one of them
;   (Fence PATTERN ...)     a region: it contains the start, every road
;                           that starts inside ends inside, and the goal
;                           is outside. It says nothing about ways to
;                           the places inside
;   (Unfinished SEEN NEXT)  the budget ran out; reach:resume goes on
;   (Unbound PLACE)         a road from this place leads to a place that
;                           the map leaves open; only a fence can help
;   (Malformed ATOM)        this is not a road, so this is not a map
; reach:check reads a report against the present map and trusts nothing
; else. Only a path shows Reachable, only Explored and Fence show
; Unreachable, and a fence that does not fit shows nothing. A fence says
; something about all roads, so on a map that is asked it shows nothing
; either. A goal with
; variables stands for all its instances: Reachable says that one of
; them can be reached, Unreachable that none can.
; Maps and reports may come from anywhere, so their shape is looked at
; before their parts: a variable is not a road, whatever it could become.

(= (reach:member $x $xs) (foldl-atom $xs False $yes $y (if $yes True (== $x $y))))

; An atom with this word at its head and this many parts in all.
(= (reach:shaped $x $head $size)
   (if (== (get-metatype $x) Expression)
     (if (== (size-atom $x) $size) (== (car-atom $x) $head) False) False))

; Whether all atoms of a map are roads, or it can be asked.
(= (reach:map $roads)
   (if (reach:shaped $roads Asked 2) Map
     (if (== (get-metatype $roads) Expression)
       (foldl-atom $roads Map $found $road
         (if (== $found Map) (if (reach:shaped $road Road 3) Map (Malformed $road)) $found))
       (Malformed $roads))))

; The other end of a road from this place, or None.
(= (reach:end $road $place)
   (case (copy_term $road)
     (((Road $from $to) (unify $from $place (To $to) None)) ($other None))))
; Where the roads from a place lead: one look at the map.
(= (reach:next $roads $place)
   (if (reach:shaped $roads Asked 2) (let $look (index-atom $roads 1) ($look $place))
     (foldl-atom $roads () $ends $road
       (case (reach:end $road $place)
         (((To $to) (if (reach:member $to $ends) $ends (cons-atom $to $ends)))
          (None $ends))))))
; The same map, asked place by place: $note is told every place at which
; somebody looks.
(= (reach:asked $roads $note)
   (Asked (fn place (let $noted ($note place) (reach:next $roads place)))))
; What a look has shown is a tuple, or it is nothing.
(= (reach:tuple $ends) (== (get-metatype $ends) Expression))

; Search in breadth. Seen lists the places with those before them; each
; is entered once. The budget counts places whose roads are followed, so
; a search that goes on with N more has come as far as one that had both
; at once. reach:search returns how far it has come, (Explored ...) with nothing
; left to do or (Unfinished ...), and reach:tell what that says about a
; goal: the walk to it if it has been seen.
(= (reach:explore $roads $start $goal $budget)
   (let $state (reach:search $roads $start $goal $budget) (reach:tell $goal $state)))
(= (reach:search $roads $start $goal $budget)
   (case (reach:map $roads)
     ((Map (if (pattern:closed ($start $goal))
             (reach:go $roads () $goal (cons-atom (At $start $start) ()) (cons-atom $start ()) $budget)
             (Unbound ($start $goal))))
      ($wrong $wrong))))
(= (reach:tell $goal $state)
   (case (reach:entries $state)
     (((Entries $seen)
        (let $way (reach:walk $seen $goal) (if (== (reach:kind $way) Path) $way $state)))
      ($none $state))))

; The place before this one, in brackets; empty if it was not seen.
(= (reach:before $seen $place)
   (foldl-atom $seen () $hit (At $p $from) (if (== $p $place) (cons-atom $from ()) $hit)))
(= (reach:known $seen $place) (not (== (reach:before $seen $place) ())))
; Back to the start, which comes before itself. Who came before is older,
; so one pass from the newest to the oldest finds the way or its gap,
; whatever the list may be.
(= (reach:walk $seen $goal)
   (foldl-atom $seen (To $goal ()) $state $entry
     (case $state
       (((To $place $path)
          (if (if (reach:shaped $entry At 3) (== (index-atom $entry 1) $place) False)
            (let* (($from (index-atom $entry 2)) ($longer (cons-atom $place $path)))
              (if (== $from $place) (cons-atom Path $longer) (To $from $longer)))
            $state))
        ($found $found)))))

; What a list of entries shows about this map, read from the oldest to
; the newest: the start with itself, and then each new place from one
; that is known already, by a road of the map. The first entry that does
; not fit is kept apart, in brackets, with the reason. (Out PLACE ENDS)
; is what the look at each place has shown.
(= (reach:tree $roads $entries)
   (foldl-atom (foldl-atom $entries () $old $entry (cons-atom $entry $old))
     (Tree () () ()) (Tree $seen $outs $odd) $entry
     (case (reach:entry $roads $outs $seen $entry)
       (((Entered $out)
          (let* (($more (cons-atom $entry $seen)) ($all (cons-atom $out $outs))) (Tree $more $all $odd)))
        ($why (if (== $odd ()) (let $first (cons-atom $why ()) (Tree $seen $outs $first))
                (Tree $seen $outs $odd)))))))
(= (reach:entry $roads $outs $seen $entry)
   (if (not (reach:shaped $entry At 3)) (Malformed $entry)
     (if (not (pattern:closed $entry)) (Unbound $entry)
       (let (At $place $from) $entry
         (if (if (== $seen ()) (== $place $from)
               (if (reach:known $seen $place) False (reach:shown $outs $from $place)))
           (let $ends (reach:next $roads $place)
             (if (reach:tuple $ends) (Entered (Out $place $ends)) (Unbound $place)))
           (NoWay $entry))))))
(= (reach:shown $outs $from $to)
   (foldl-atom $outs False $yes (Out $place $ends)
     (if $yes True (if (== $place $from) (reach:inside $ends $to) False))))
; The places from which a road leads to an unknown one, with that one, in
; the order in which they were entered.
(= (reach:open $outs $seen)
   (foldl-atom $outs () $open (Out $place $ends)
     (case (foldl-atom $ends Closed $new $end
             (if (== $new Closed) (if (reach:known $seen $end) Closed (To $end)) $new))
       (((To $end) (cons-atom (Open $place $end) $open)) ($closed $open)))))

; A search goes on from what its report shows about the present map, also
; when roads have been added or taken away since. Places that no road
; explains any more are forgotten, and the search looks again wherever a
; road leads to a place that it does not know.
(= (reach:resume $roads $goal $report $budget)
   (let $state (reach:search-on $roads $goal $report $budget) (reach:tell $goal $state)))
(= (reach:search-on $roads $goal $report $budget)
   (case (reach:map $roads)
     ((Map (case (reach:entries $report)
             (((Entries $entries)
                (let (Tree $seen $outs $odd) (reach:tree $roads $entries)
                  (if (== $seen ()) (Malformed $report)
                    (if (pattern:closed $goal)
                      (let $queue (map-atom (reach:open $outs $seen) (Open $place $end) $place)
                        (reach:go $roads $outs $goal $seen $queue $budget))
                      (Unbound $goal)))))
              ($none $report))))
      ($wrong $wrong))))
(= (reach:entries $report)
   (case (reach:kind $report)
     ((Explored (let $entries (cdr-atom $report) (Entries $entries)))
      (Unfinished
        (if (== (size-atom $report) 3)
          (let $seen (index-atom $report 1)
            (if (== (reach:kind $seen) Seen) (let $entries (cdr-atom $seen) (Entries $entries)) None))
          None))
      ($other None))))

; What a look has shown already is not looked up again.
(= (reach:ends $roads $outs $place)
   (case (foldl-atom $outs New $found (Out $p $ends) (if (== $p $place) (Known $ends) $found))
     (((Known $ends) $ends) ($new (reach:next $roads $place)))))
(= (reach:go $roads $outs $goal $seen $queue $budget)
   (if (if (== $queue ()) True (if (reach:known $seen $goal) True (not (== (> $budget 0) True))))
     (reach:state $seen $queue)
     (let* (($place (car-atom $queue)) ($ends (reach:ends $roads $outs $place)))
       (if (if (reach:tuple $ends) (pattern:closed $ends) False)
         (let (Grown $all $rest)
              (foldl-atom $ends (Grown $seen (cdr-atom $queue)) (Grown $s $q) $end
                (if (reach:known $s $end) (Grown $s $q)
                  (let* (($more (cons-atom (At $end $place) $s)) ($tail (cons-atom $end ()))
                         ($line (union-atom $q $tail))) (Grown $more $line))))
           (reach:go $roads $outs $goal $all $rest (- $budget 1)))
         (Unbound $place)))))
(= (reach:state $seen $queue)
   (if (== $queue ()) (cons-atom Explored $seen)
     (let* (($s (cons-atom Seen $seen)) ($n (cons-atom Next $queue))) (Unfinished $s $n))))

; One pattern covers a term if the term is an instance of it: unifying
; must not say anything new about the term. The trial is made with
; copies, so that no pattern leaves a mark on the term for the next one.
(= (reach:covers $pattern $term)
   (let* (($fresh (copy_term $pattern)) ($trial (copy_term $term)))
     (case (unify $fresh $trial (Found $trial) None)
       (((Found $same) (=alpha $same $term)) (None False)))))
(= (reach:inside $region $term)
   (foldl-atom $region False $yes $pattern (if $yes True (reach:covers $pattern $term))))
(= (reach:touches $region $term)
   (foldl-atom $region False $yes $pattern
     (if $yes True
       (let* (($fresh (copy_term $pattern)) ($trial (copy_term $term)))
         (unify $fresh $trial True False)))))

; Every road, met with every pattern of the region at its beginning.
(= (reach:leaves $region $road)
   (foldl-atom $region Kept $found $pattern
     (if (== $found Kept)
       (case ((copy_term $road) (copy_term $pattern))
         ((((Road $from $to) $place)
            (case (unify $from $place (Road $from $to) None)
              (((Road $here $there)
                  (if (reach:inside $region $there) Kept (Road $here $there)))
               (None Kept))))))
       $found)))
(= (reach:kept $region $roads)
   (foldl-atom $roads Kept $found $road
     (if (== $found Kept) (reach:leaves $region $road) $found)))

(= (reach:kind $report)
   (if (== (get-metatype $report) Expression)
     (if (== $report ()) None
       (let $head (car-atom $report) (if (== (get-metatype $head) Symbol) $head None)))
     None))
(= (reach:check $roads $start $goal $report)
   (case (reach:map $roads)
     ((Map (case (reach:kind $report)
             ((Path (reach:check-path $roads $start $goal (cdr-atom $report)))
              (Explored (reach:check-explored $roads $start $goal (cdr-atom $report)))
              (Fence (if (reach:shaped $roads Asked 2) Unknown
                       (reach:check-fence $roads $start $goal (cdr-atom $report))))
              (Unfinished Unknown)
              (Unbound Unknown)
              ($other (Rejected NoReport)))))
      ($wrong (Rejected $wrong)))))

(= (reach:check-fence $roads $start $goal $region)
   (if (not (reach:inside $region $start)) (DoesNotFit (Misses $start))
     (if (reach:touches $region $goal) (DoesNotFit (Contains $goal))
       (case (reach:kept $region $roads)
         ((Kept Unreachable) ($road (DoesNotFit $road)))))))

; The report of a finished search is right if all its entries fit, from
; this start, and no road leads on. For a region without the ways to its
; places there is Fence.
(= (reach:check-explored $roads $start $goal $entries)
   (let (Tree $seen $outs $odd) (reach:tree $roads $entries)
     (if (not (== $odd ())) (let $why (car-atom $odd) (Rejected $why))
       (if (not (== (reach:before $seen $start) (cons-atom $start ()))) (Rejected (Misses $start))
         (if (reach:touches (map-atom $seen (At $place $from) $place) $goal) (Rejected (Contains $goal))
           (let $open (reach:open $outs $seen)
             (if (== $open ()) Unreachable
               (let (Open $place $end) (car-atom $open) (Rejected (NewRoad $place $end))))))))))

; A step is right if it is an instance of a road.
(= (reach:check-path $roads $start $goal $places)
   (if (== $places ()) (Rejected Empty)
     (if (not (pattern:closed $places)) (Rejected (Unbound $places))
       (if (not (== (car-atom $places) $start)) (Rejected (Misses $start))
         (case (foldl-atom (cdr-atom $places) (Now (car-atom $places)) $state $to
                 (case $state
                   (((Now $from) (if (reach:leads $roads $from $to) (Now $to) (NoRoad $from $to)))
                    ($broken $broken))))
           (((Now $last) (if (reach:covers $goal $last) Reachable (Rejected (EndsAt $last))))
            ($broken (Rejected $broken))))))))
(= (reach:leads $roads $from $to)
   (let $ends (reach:next $roads $from)
     (if (reach:tuple $ends) (reach:inside $ends $to) False)))
