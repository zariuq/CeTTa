; Alternate the eastern helper. Check both the full and withdrawn
; observations after every edit. Rebuild the study every W edits,
; or retain the entire chain when W is zero.
!(include "../../examples/relay/observations/live_stations.metta")
!(import! &self system)
!(import! &self str)

(= (close-series $studies)
   (foldl-atom $studies True $ok $s (and (== (request $s Close) cancelled) $ok)))

; When two configurations recur, retain the first study of each.
; Select by the entire ordered program list. The request to a study
; still checks its read dependencies. Grants never travel with it.
(= (choose-study $window $i $studies $old $new)
   (if (== $window pair)
     (case $studies
       (((Only $base)
          (let $child (update-one $base $old $new)
            (Next $child (Both $old $base $new $child) 1)))
        ((Both $xs $a $ys $b)
          (if (== $new $xs) (Next $a $studies 0)
            (if (== $new $ys) (Next $b $studies 0) Miss)))))
     (let* (($restart (if (== $window 0) False (== (% $i $window) 0)))
            ($child (if $restart (learn:study $new &trials matches-map (By instrument))
                               (update-one (car-atom $studies) $old $new)))
            (True (if $restart (close-series $studies) True)))
       (Next $child (cons-atom $child (if $restart () $studies)) (if $restart 4 1)))))

(= (finish-series $window $studies)
   (if (== $window pair)
     (case $studies
       (((Only $base) (close-series (cons-atom $base ())))
        ((Both $_a $base $_b $child) (close-series (cons-atom $child (cons-atom $base ()))))))
     (close-series $studies)))

(= (change (Series $left $right $old $studies $ok $calls) $i $window)
   (let* (($odd (== (% $i 2) 1))
          ($from (if $odd twice step))
          ($to (if $odd step twice))
          ($_remove (remove-atom &east (quote (= (stage twice) $from))))
          ($_add (add-atom &east (quote (= (stage twice) $to))))
          ((Read $e) (refresh $left))
          ((Kept $w) (refresh $right))
          ((Resolved $new) (resolve-pair $e $w &ambiguous))
          ((Next $child $keep $fresh) (choose-study $window $i $studies $old $new))
          ((Selected (Stations $east $west)) (request $child (At (seed west))))
          ((Ambiguous $both) (request $child (At (seed))))
          ((Comparisons (Run $n) (Reused $k) (Unselected 0)) (request $child Comparisons))
          ($judge (if (== $fresh 0) True (and (== $n $fresh) (== $k (if (== $fresh 1) 1 0)))))
          ($east-ok (== (describe $east) (Map (Then $to step))))
          ($west-ok (== (describe $west) (Map (Then twice step))))
          ($correct (and $ok
                    (and (and $east-ok $west-ok) (and $judge (== (size-atom $both) 2))))))
     (Series $e $w $new $keep $correct (+ $calls $fresh))))

(= (measure-edits $n $window)
   (let* (($start (system:monotonic-ns))
          ($base (learn:study &before &trials matches-map (By instrument)))
          ((Series $e $w $_ $studies $ok $calls)
            (foldl-atom (range-atom 1 (+ $n 1)) (Series &left &right &before (if (== $window pair) (Only $base) (cons-atom $base ())) True 4)
               $state $i (change $state $i $window)))
          ($closed (finish-series $window $studies))
          ($a (release $e))
          ($b (release $w)))
     (Edits $n (Window $window) (Correct $ok) (Calls $calls)
            (Closed $closed $a $b) (ElapsedNs (- (system:monotonic-ns) $start)))))

!(case (system:args)
  ((($count $every)
    (let* (($n (str:string->number (str:concat $count "")))
           ($w (if (== (str:concat $every "") "pair") pair (str:string->number (str:concat $every "")))))
      (if (and (learn:order $n) (or (== $w pair) (learn:order $w))) (measure-edits $n $w) (Usage edits window))))
   ($_ (Usage edits window))))
