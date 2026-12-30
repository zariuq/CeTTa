; Either switch lights the lamp. The signature has eight Boolean tables.
; One element suffices because the three predicates are nullary.
!(include "model_pages.metta")
!(import-as! &self finite-model fm)
!(import! &self detect)
!(bind! &sig (quote (Signature () ((east 0) (west 0) (lit 0)))))
!(bind! &laws (quote (((Neg east) (Pos lit))
                      ((Neg west) (Pos lit))
                      ((Pos east) (Pos west) (Neg lit)))))
!(bind! &east (cons-atom ((Pos east)) &laws))
!(bind! &west (cons-atom ((Pos west)) &laws))

; A second account of the wiring. Both routes can explain one table.
(: Wiring (Inductive 0 (Pi e Bool (Pi w Bool (Pi l Bool (Sort 0))))
    (Constructors (via-east (Pi w Bool (Wiring True w True)))
                  (via-west (Pi e Bool (Wiring e True True)))
                  (off (Wiring False False False)))))
(= (explain (Model 1 () ((east ($e)) (west ($w)) (lit ($l)))))
   (let* (($goal (quote (Wiring $e $w $l)))
          ($terms (quote ((via-east $w) (via-west $e) off)))
          ($paths (filter-atom $terms $p (== Checked (car-atom (type:check $p $goal))))))
     (At $e $w $l $paths)))

(= (trial $cs $rank)
   (let* (($m (fm:table &sig 1 $rank))
          ((Satisfies $n) (fm:check &sig $cs $m))) $m))
(= (below $cs $end)
   (if (== $end 0) (empty)
     (let $i (- $end 1) (amb (trial $cs $i) (below $cs $i)))))

(= (as-page $rows)
   (if (== $rows ()) done-page
     (row (car-atom $rows) (as-page (cdr-atom $rows)))))
(= (items done-page) ())
(= (items (row $x $xs)) (cons-atom $x (items $xs)))
(= (vote $cs $model)
   (case (fm:check &sig $cs $model)
     (((Satisfies $_n) keep)
      ((Falsified $_m $_n) drop)
      ($other (Undecided $other)))))

; The prefix is already known to satisfy the old theory. Screen it
; again against the extension. The tail has already passed both tests.
(= (finish $job $page $cs)
   (let* (($keep (screen (as-page $page) (fn m (vote $cs m))))
          ((Page $tail complete) (take $job 8)))
     (items (join-pages $keep (as-page $tail)))))

; Fresh enumeration visits a different order. Bag equality detects repeats.
(= (review $cs $rows)
   (let $fresh (reify (let (Witness $m $n) (fm:search &sig $cs 1) $m))
     (Models (map-atom $rows $m (explain $m))
             (SameBagAsFresh (== (reify (superpose $rows)) $fresh)))))

; Only the unopened lower ranks change. Each copy owns its own ticket.
(= (extend $base $page $cs)
   (let* (($job (work:fork $base))
          (((Open $ticket (below $old $end))) (work:choices $job))
          (replaced (work:replace $job $ticket (below $cs $end))))
     (review $cs (finish $job $page $cs))))

(= (dark $cs) (detect:ask lamp &sig $cs (Neg lit) 1 1))

; Rank 7 has all three bits set. Leave the other seven unopened.
!(bind! &base (search (amb (trial &laws 7) (below &laws 7))))
!(work:schedule &base dfs)
!(take &base 1 1)
!(bind! &page (let (Page $rows more) (take &base 1) $rows))
!(First (map-atom &page $m (explain $m)))
!(type:equal (Wiring True True True) (via-east True) (via-west True))
!(East (extend &base &page &east))
!(West (extend &base &page &west))
!(type:check (via-east True) (Wiring False True True))
; With east off the entire first page disappears.
!(NoEast (extend &base &page (cons-atom ((Neg east)) &laws)))

; Both branches exclude darkness. A paused search has yet to rule it out.
!(bind! &old (dark &east))
!(bind! &cut (detect:search &old 3))
!(detect:replay &old &cut)
!(bind! &cover (detect:resume &old &cut 5))
!(detect:replay &old &cover)
!(detect:replay (dark &west) &cover)
!(detect:replay (dark &west) (detect:search (dark &west) 8))

; Withdraw east. The original owner retained the unfiltered remainder.
; Relabelling the old exclusion still fails when its rows are checked.
!(bind! &now (cdr-atom &east))
!(bind! &rows (finish &base &page &now))
!(Withdrawn (review &now &rows))
!(detect:resume (dark &now) &cut 5)
!(let (Evidence $old $body) &cover
   (detect:replay (dark &now) (Evidence (dark &now) $body)))
!(let ($m) (filter-atom &rows $row (fm:literal $row (Neg lit)))
   (Counterexample (explain $m)
     (detect:replay (dark &now) (Evidence (dark &now) (Candidate $m)))))
