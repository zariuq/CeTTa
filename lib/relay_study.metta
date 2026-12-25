!(import! &self consult)
!(import! &self science (revise synthesize))
!(import-as! &self mathematics math)
!(import! &self family-equations (tel:drop tel:head tel:take))
!(import! &self inspect)
!(import! &self effects (AskFor chainProgram Program Return))

; Questions name stations by their ordinal in the shared alphabet.
; The answer carries the station in its type.
(: Reading (Inductive 0 (Pi q Nat (Sort 0))
    (Constructors (reported (Pi q Nat (Pi v Nat (Reading q)))))))
(: replies (Definition (Pi q Nat (Sort 0)) (fn q (Reading q))))
(: packet (Definition (Sort 0) (Sigma q Nat (Reading q))))
(: task (Definition (Sort 0) (Program Nat (Ref replies) (Ref packet))))
(: follow (Definition (Pi p (Ref task) (Pi q (Ref task) (Ref task)))
  (fn p (fn q (Ref chainProgram Nat (Ref replies) (Ref packet) (Ref packet) p (fn x q))))))

(: Study (Inductive 0 (Sort 0)
     (Constructors (sample (Pi q Nat Study))
       (again (Pi sub Study Study))
       (followed (Pi l Study (Pi r Study Study))))))

(= (study:source)
   (quote (Source
    (Record (: rec.observe (Pi s Study (Ref task))))
    (Record (= (rec.observe (sample $site))
       (AskFor Nat (Ref replies) (Ref packet) $site
          (fn x (Return Nat (Ref replies) (Ref packet) (Pair $site x))))))
    (Record (= (rec.observe (again $s))
       (App (App (Ref follow) (rec.observe $s)) (rec.observe $s))))
    (Record (= (rec.observe (followed $l $r))
       (App (App (Ref follow) (rec.observe $l)) (rec.observe $r)))))))
(= (study:plan) (inspect:install (math:freeze) Study (study:source)))

; Sharing a repeated sub-study must not share the reading.
(= (study:tree $sites)
   (case $sites
     ((() EmptyStudy)
      (($q) (quote (sample $q)))
      ($more
        (let* (($i (// (size-atom $more) 2))
               ($left (tel:take $more $i))
               ($right (tel:drop $more $i))
               ($a (study:tree $left)))
          (if (== $left $right) (quote (again $a))
             (let $b (study:tree $right) (quote (followed $a $b)))))))))

(= (study:station $names $action)
   (case (filter-atom (range-atom 0 (size-atom $names)) $i (== (index-atom $names $i) $action))
     ((($i) (foldl-atom (range-atom 0 $i) zero $n $j (succ $n)))
      ($other Ambiguous))))

(= (study:design $plan $width $m $n $names $limit)
   (case (synthesize $width $m $n $names $limit)
      (((Experiment $word)
         (let $sites (map-atom $word $action (study:station $names $action))
           (if (foldl-atom $sites True $ok $s (and $ok (not (== $s Ambiguous))))
             (let $term (study:tree $sites)
                (quote (StudyPlan $plan $width $m $n $word $sites ($term))))
             AmbiguousStation)))
       ($unknown $unknown))))

(= (study:describe (StudyPlan $plan $width $m $n $word $sites ($task)))
   (quote (Experiment $word $task)))
(= (study:run (StudyPlan $plan $width $m $n $word $sites $args))
   (consult:start $plan $args sample))

(= (study:standard)
   (new $place
     (let $_ (in $place (import! &self study))
       (in $place (study:plan)))))

; An alternate compiler input is accepted only as a conservative
; extension by checked definitions. Constructor sets, equation
; occurrences, ordering and the inspection paths must agree exactly.
(= (study:dependency $row)
   (case $row
     (((Contextual 0 (: $name (Definition $type $value))) $name)
      ((Contextual 0 (: $name (Opaque $type $value))) $name)
      ($other ()))))
(= (study:compatible $plan)
   (let* (((Inspection $m $name $view) $plan)
          ((Inspection $baseline $n $expected) (study:standard))
          ($basis (cdr-atom (module:scoped $baseline)))
          ($fixed (map-atom $basis $r (study:dependency $r)))
          ($actual (module:scoped $m)))
      (if (and (== $name $n) (and (== $view $expected) (== (tel:head $actual) ScopedRecords)))
          (let $project (filter-atom (cdr-atom $actual) $row
                 (let $decl (study:dependency $row)
                    (or (== $decl ())
                      (foldl-atom $fixed False $seen $k (or $seen (== $k $decl))))))
            (== $project $basis))
          False)))

; Prefer the current leaf when the later questions may never be asked.
; This implements the sequencing of study:source, not general bind.
(= (study:stream (StudyPlan $plan $width $m $n $word $sites ($script)))
   (study:open-stream $plan $script))
(= (study:open-stream $plan $script)
   (if (study:compatible $plan)
       (consult:start $plan (cons-atom $script ()) (Each sample))
       DifferentProgram))

; Only constructor numerals are measurements in this interpretation.
; In particular an opaque natural is not the reading zero.
(= (study:number $v)
   (case $v
      ((zero 0)
       ((succ $k) (let $n (study:number $k) (if (== $n Unknown) Unknown (+ $n 1))))
       ($other Unknown))))

(= (study:data $sites $events)
   (if (== (size-atom $sites) (size-atom $events))
     (let $rows (map-atom (range-atom 0 (size-atom $sites)) $i
          (let $site (index-atom $sites $i)
            (case (index-atom $events $i)
               (((Observed (Consult $at $path sample $q) $sender $raw (Reading $rq) (reported $id $v))
                  (if (and (== $q $site) (and (== $rq $site) (== $id $site)))
                      (study:number $v) Unknown))
                ($other Unknown)))))
       (if (foldl-atom $rows True $ok $v (and $ok (not (== $v Unknown))))
           (Measurements $rows)
           NotMeasurements))
     CountMismatch))

; Replaying the typed client checks the history without contacting
; any participant. Re-evaluate the models against today's Edge rows.
(= (study:assess $study $events) (study:review sample $study $events))
(= (study:assess-stream $study $events)
    (let (StudyPlan $plan $width $m $n $word $sites $args) $study
       (if (study:compatible $plan)
           (study:review (Each sample) $study $events)
           DifferentProgram)))
(= (study:review $mode (StudyPlan $plan $width $m $n $word $sites $args) $events)
   (case (consult:replay $plan $args $mode $events)
      (((Replayed $x)
         (case (study:data $sites $events)
            (((Measurements $data)
               (let $posterior (revise $width $m $n $word $data)
                 (quote (Evidence $word $data $posterior))))
             ($bad $bad))))
       ($other $other))))
