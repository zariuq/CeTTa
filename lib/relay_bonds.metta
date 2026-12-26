!(import! &self pattern)

; What a group can bring about, and what one person can.
;
; An arena (Arena PEOPLE STATES ACTS NEXT) says who takes part, which
; states there are, what can be chosen, and what comes of it: ACTS is a
; function from a person to a function from a state to the tuple of acts;
; NEXT is a function from a state to a function from the acts of all, one
; each in the order of PEOPLE, to the next state. All act at the same
; time, and nobody knows the acts of the others in the same round. To
; wait is an act, so something can always happen.
;
; Reports, for a group and a goal (a function from states to True, False):
;   (Forced (At STATE RANK ACTS) ...)
;                the group can bring the goal about, whatever the others
;                do: at rank 0 the goal is reached; otherwise, if the
;                group acts so, each outcome has a lower rank
;   (Again (At STATE RANK ACTS) ...)
;                it can bring it about again and again: at rank 0 the goal
;                holds, and the acts lead to listed states; otherwise each
;                outcome has a lower rank
;   (Kept STATE ...)
;                it cannot: the goal is not among these states, and
;                whatever the group does, the others can stay among them
; bonds:check reads a report against the arena and believes nothing else.
; Kept is evidence against the goal; that no Forced was found is not.

(= (bonds:member $x $xs) (foldl-atom $xs False $yes $y (if $yes True (== $x $y))))
(= (bonds:all $xs $test) (foldl-atom $xs True $ok $x (if $ok ($test $x) False)))
(= (bonds:some $xs $test) (foldl-atom $xs False $ok $x (if $ok True ($test $x))))

; All ways in which everybody can act in a state.
(= (bonds:choices (Arena $people $states $acts $next) $state)
   (foldl-atom $people (()) $all $p (bonds:extended $all (($acts $p) $state))))

; What can come out if the group acts as in $a and the others as they like.
(= (bonds:outcomes (Arena $people $states $acts $next) $group $state $a)
   (let (All $ways $n)
        (foldl-atom $people (All (()) 0) (All $ways $i) $p
          (let* (($own (if (bonds:member $p $group) (let $x (index-atom $a $i) (cons-atom $x ())) (($acts $p) $state)))
                 ($more (bonds:extended $ways $own)) ($j (+ $i 1))) (All $more $j)))
     (foldl-atom $ways () $out $b (let $t (($next $state) $b) (if (bonds:member $t $out) $out (cons-atom $t $out))))))
; Each of the ways so far, with each of these acts.
(= (bonds:extended $ways $acts)
   (foldl-atom $acts () $more $x
     (union-atom $more (map-atom $ways $so-far (let $one (cons-atom $x ()) (union-atom $so-far $one))))))

; The entry of a state in a list, in brackets; empty if there is none.
(= (bonds:entry $entries $state)
   (foldl-atom $entries () $hit (At $s $rank $acts) (if (== $s $state) (cons-atom (At $s $rank $acts) ()) $hit)))
(= (bonds:listed $entries $state) (not (== (bonds:entry $entries $state) ())))
(= (bonds:rank $entries $state)
   (case (bonds:entry $entries $state) ((((At $s $rank $acts)) (Rank $rank)) ($none None))))

; An act of the group after which all outcomes pass a test, as (Act A).
; What the others do in A does not matter: it is their first act.
(= (bonds:act-into (Arena $people $states $acts $next) $group $state $test)
   (bonds:first-into (Arena $people $states $acts $next) $group $state $test
     (foldl-atom $people (()) $all $p
       (let $own (($acts $p) $state)
         (bonds:extended $all (if (if (bonds:member $p $group) True (== $own ())) $own (let $x (car-atom $own) (cons-atom $x ()))))))))
(= (bonds:first-into $arena $group $state $test $choices)
   (foldl-atom $choices None $found $a
     (if (== $found None)
       (if (bonds:all (bonds:outcomes $arena $group $state $a) $test) (Act $a) None)
       $found)))

; Round by round: the states from which an act of the group leads to
; states that are listed already.
(= (bonds:grow $arena $group $entries $rank)
   (let* (((Arena $people $states $acts $next) $arena)
          ($more (foldl-atom $states $entries $all $s
                   (if (bonds:listed $entries $s) $all
                     (case (bonds:act-into $arena $group $s (fn t (bonds:listed $entries t)))
                       (((Act $a) (cons-atom (At $s $rank $a) $all)) ($none $all)))))))
     (if (== (size-atom $more) (size-atom $entries)) $entries
       (bonds:grow $arena $group $more (+ $rank 1)))))

; An arena may be given as a call, and is computed once. If it was
; refused, that is the answer.
(= (bonds:forces $given $group $goal $start)
   (let $arena $given
     (case $arena
       (((Arena $people $states $acts $next)
          (let* (($first (foldl-atom $states () $all $s (if ($goal $s) (cons-atom (At $s 0 Done) $all) $all)))
                 ($entries (bonds:grow $arena $group $first 1)))
            (if (bonds:listed $entries $start) (cons-atom Forced $entries)
              (let $rest (filter-atom $states $s (not (bonds:listed $entries $s))) (cons-atom Kept $rest)))))
        ($other $other)))))

; Again and again: shrink the region until from each of its states the
; group can force a goal from which it can stay in the region.
(= (bonds:again $given $group $goal $start)
   (let $arena $given
     (case $arena (((Arena $people $states $acts $next) (bonds:region $arena $group $goal $start $states)) ($other $other)))))
(= (bonds:region $arena $group $goal $start $region)
   (let* (($first (foldl-atom $region () $all $s
                    (if ($goal $s)
                      (case (bonds:act-into $arena $group $s (fn t (bonds:member t $region)))
                        (((Act $a) (cons-atom (At $s 0 $a) $all)) ($none $all)))
                      $all)))
          ($entries (bonds:grow $arena $group $first 1))
          ($left (filter-atom $region $s (bonds:listed $entries $s))))
     (if (not (bonds:member $start $left)) (Not-again $start)
       (if (== (size-atom $left) (size-atom $region))
         (let $kept (filter-atom $entries $e (let (At $s $rank $a) $e (bonds:member $s $left))) (cons-atom Again $kept))
         (bonds:region $arena $group $goal $start $left)))))

; Reading reports. Shapes first: a variable is no entry and no state.
(= (bonds:kind $report)
   (if (== (get-metatype $report) Expression)
     (if (== $report ()) None
       (let $head (car-atom $report) (if (== (get-metatype $head) Symbol) $head None)))
     None))
(= (bonds:shaped $entry)
   (if (== (get-metatype $entry) Expression)
     (if (== (size-atom $entry) 4) (if (== (car-atom $entry) At) (pattern:closed $entry) False) False) False))
; What is wrong with an entry, or Fine.
(= (bonds:entry-check $arena $group $goal $again $entries $entry)
   (let* (((Arena $people $states $acts $next) $arena) ((At $s $rank $a) $entry))
     (if (not (bonds:member $s $states)) (NoState $s)
       (if (== $rank 0)
         (if (not (== ($goal $s) True)) (NoGoal $s)
           (if $again
             (if (not (bonds:member $a (bonds:choices $arena $s))) (NoAct $s $a)
               (if (bonds:all (bonds:outcomes $arena $group $s $a) (fn t (bonds:listed $entries t))) Fine (Leaves $s $a)))
             Fine))
         (if (not (bonds:member $a (bonds:choices $arena $s))) (NoAct $s $a)
           (if (bonds:all (bonds:outcomes $arena $group $s $a)
                 (fn t (case (bonds:rank $entries t) (((Rank $r) (== (< $r $rank) True)) ($none False)))))
             Fine (NotNearer $s $a)))))))

(= (bonds:check $given $group $goal $start $told)
   (let* (($arena $given) ($report $told) ($kind (if (== (bonds:kind $arena) Arena) (bonds:kind $report) (NoArena $arena))))
     (case $kind
       ((Forced (let $entries (cdr-atom $report) (bonds:check-entries $arena $group $goal $start $entries False)))
        (Again (let $entries (cdr-atom $report) (bonds:check-entries $arena $group $goal $start $entries True)))
        (Kept (let $region (cdr-atom $report) (bonds:check-kept $arena $group $goal $start $region)))
        ((NoArena $arena) (Rejected $kind))
        ($other (Rejected NoReport))))))
(= (bonds:check-entries $arena $group $goal $start $entries $again)
   (if (not (bonds:all $entries (fn e (bonds:shaped e)))) (Rejected Malformed)
     (case (bonds:twice $entries)
       (((Twice $s) (Rejected (Twice $s)))
        ($once
          (if (not (bonds:listed $entries $start)) (Rejected (Misses $start))
            (let $wrong (foldl-atom $entries Fine $found $e
                          (if (== $found Fine) (bonds:entry-check $arena $group $goal $again $entries $e) $found))
              (if (== $wrong Fine) (if $again CanAgain Can) (Rejected $wrong)))))))))
(= (bonds:twice $entries)
   (foldl-atom $entries Once $found $e
     (if (== $found Once)
       (let (At $s $rank $a) $e
         (if (> (foldl-atom $entries 0 $n (At $t $r $b) (if (== $t $s) (+ $n 1) $n)) 1) (Twice $s) Once))
       $found)))
(= (bonds:check-kept $arena $group $goal $start $region)
   (let (Arena $people $states $acts $next) $arena
     (if (not (pattern:closed $region)) (Rejected Malformed)
       (if (not (bonds:member $start $region)) (Rejected (Misses $start))
         (let $wrong (foldl-atom $region Fine $found $s
                       (if (== $found Fine)
                         (if (not (bonds:member $s $states)) (NoState $s)
                           (if (not (== ($goal $s) False)) (Goal $s)
                             (if (bonds:all (bonds:choices $arena $s)
                                   (fn a (bonds:some (bonds:outcomes $arena $group $s a) (fn t (bonds:member t $region)))))
                               Fine (WayOut $s))))
                         $found))
           (if (== $wrong Fine) Cannot (Rejected $wrong)))))))

; The arena in which all others keep a habit: $habit is a function from a
; person to a function from a state to the act that this person takes. An
; act that the arena does not offer there cannot be taken: such a person
; has no act, and then nothing comes about.
(= (bonds:habitual (Arena $people $states $acts $next) $group $habit)
   (Arena $people $states
     (fn p (fn s (if (bonds:member p $group) (($acts p) s)
                   (let $own (($habit p) s) (filter-atom (($acts p) s) $a (== $a $own)))))) $next))

; People who do not see the state itself. A right act for each state is no
; guarantee for a group that cannot tell the states apart, so here the
; group reckons with all states that fit what it has seen.
;   $together   what a state shows to all members: a function of the state
;   $own        what it shows to one member alone, now: a function from a
;               person to a function of the state. Each member also sees
;               which acts it can choose from
;   $possible   the states that are possible at the beginning. They have to
;               look alike to the group
; What a member saw alone before does not count, unless the state has it.
; The answer is an arena again. Its states are (Maybe STATE ...), all that
; is possible by then. The act of a member is a plan, (Plan (If SIGHT ACT)
; ...), with an act for each thing that this member may see alone. All
; others are one person, Others, who also says which state it really was.
; (bonds:surely GOAL) holds if the group can be sure of the goal. So
; bonds:forces and bonds:check serve here as they are.
(= (bonds:unseen $arena $group $together $own $possible)
   (let* (((Arena $people $states $acts $next) $arena) ($start (bonds:maybe $states $possible))
          ($members (filter-atom $people $p (bonds:member $p $group))) ($all (union-atom $members (Others)))
          ($offers (fn p (fn b (if (== p Others) (bonds:real-acts $arena $members b) (bonds:plans $arena $own p b)))))
          ($learn (fn b (fn plans (bonds:learned $arena $members $together $own b plans)))))
     (if (bonds:member Others $people) (Refused (Taken Others))
     (if (not (== (size-atom $start) (+ 1 (size-atom $possible)))) (Refused (NoStates $possible))
       (if (> (size-atom (bonds:different (map-atom $possible $s ($together $s)))) 1) (Refused (NotAlike $possible))
         (let $sets (bonds:spread (Arena $all () $offers $learn) () ($start)) (Arena $all $sets $offers $learn)))))))
(= (bonds:surely $goal) (fn b (bonds:all (cdr-atom b) $goal)))
(= (bonds:different $xs) (foldl-atom $xs () $all $x (if (bonds:member $x $all) $all (union-atom $all (cons-atom $x ())))))
; A set of states is written in the order of the arena.
(= (bonds:maybe $states $some) (let $in (filter-atom $states $s (bonds:member $s $some)) (cons-atom Maybe $in)))
(= (bonds:sight (Arena $people $states $acts $next) $own $p $s) (let* (($sees (($own $p) $s)) ($can (($acts $p) $s))) (Sees $sees $can)))
(= (bonds:plans $arena $own $p $b)
   (foldl-atom (bonds:different (map-atom (cdr-atom $b) $s (bonds:sight $arena $own $p $s))) ((Plan)) $plans (Sees $sees $can)
     (foldl-atom $can () $all $act
       (union-atom $all (map-atom $plans $plan (let $if (If (Sees $sees $can) $act) (union-atom $plan (cons-atom $if ()))))))))
(= (bonds:planned $plan $sight) (foldl-atom (cdr-atom $plan) None $act (If $s $a) (if (== $s $sight) $a $act)))
; What the others do, in each of the states: (Really STATE ACTS). None at
; all if one of them has no act in one of the states: there nothing comes
; about, so the group cannot be sure of anything.
(= (bonds:real-acts (Arena $people $states $acts $next) $members $b)
   (let* (($rest (filter-atom $people $p (not (bonds:member $p $members))))
          ($found (foldl-atom (cdr-atom $b) () $all $s
                    (if (== $all None) None
                      (let $ways (bonds:choices (Arena $rest $states $acts $next) $s)
                        (if (== $ways ()) None (union-atom $all (map-atom $ways $a (Really $s $a)))))))))
     (if (== $found None) () $found)))
(= (bonds:next-really (Arena $people $states $acts $next) $members $own $plans (Really $s $others))
   (let (Joint $all $i $j)
        (foldl-atom $people (Joint () 0 0) (Joint $all $i $j) $p
          (if (bonds:member $p $members)
            (let* (($act (bonds:planned (index-atom $plans $i) (bonds:sight (Arena $people $states $acts $next) $own $p $s)))
                   ($more (union-atom $all (cons-atom $act ()))) ($k (+ $i 1))) (Joint $more $k $j))
            (let* (($act (index-atom $others $j)) ($more (union-atom $all (cons-atom $act ()))) ($k (+ $j 1))) (Joint $more $i $k))))
     (($next $s) $all)))
; What the group knows after a round: every state that could come out and
; shows the same as the one that did.
(= (bonds:learned $arena $members $together $own $b $plans)
   (let* (($real (index-atom $plans (size-atom $members))) ($seen ($together (bonds:next-really $arena $members $own $plans $real)))
          ($could (foldl-atom (bonds:real-acts $arena $members $b) () $all $r
                    (let $t (bonds:next-really $arena $members $own $plans $r) (if (== ($together $t) $seen) (union-atom $all (cons-atom $t ())) $all)))))
     (let (Arena $people $states $acts $next) $arena (bonds:maybe $states $could))))
; All sets that can come up.
(= (bonds:spread $arena $done $new)
   (if (== $new ()) $done
     (let* ((($b $rest) (decons-atom $new)) ($seen (union-atom $done (cons-atom $b ()))) ((Arena $people $states $acts $next) $arena)
            ($more (foldl-atom (bonds:choices $arena $b) $rest $list $a
                     (let $t (($next $b) $a) (if (if (bonds:member $t $seen) True (bonds:member $t $list)) $list (union-atom $list (cons-atom $t ())))))))
       (bonds:spread $arena $seen $more))))

; All groups of these people, small ones first.
(= (bonds:groups $people)
   (let $all (foldl-atom $people (()) $sets $p
               (union-atom $sets (map-atom $sets $set (let $one (cons-atom $p ()) (union-atom $set $one)))))
     (foldl-atom (range-atom 0 (+ (size-atom $people) 1)) () $sorted $n
       (union-atom $sorted (filter-atom $all $set (== (size-atom $set) $n))))))

; The first group, of a least size, that can lead to the goal while the
; others keep their habits, with the report that shows it; or None.
(= (bonds:least $arena $habit $goal $start)
   (let (Arena $people $states $acts $next) $arena
     (foldl-atom (bonds:groups $people) None $found $group
       (if (== $found None)
         (let $report (bonds:forces (bonds:habitual $arena $group $habit) $group $goal $start)
           (if (== (car-atom $report) Forced) (Least $group $report) None))
         $found))))
