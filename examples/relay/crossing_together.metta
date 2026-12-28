; Three travellers have promised to meet at the sea. Each keeps a bridge
; in mind that would take it there, and looks before it relies on it.
; The map belongs to somebody else, and a watcher sees who asks for what.
!(import! &self reach)
!(import! &self minds)
!(import! &self keep)

(= (bridges) (oak stone iron rope))
(= (people) (ann bo cy))
; Who vouches for which road. The map shows a road as long as somebody
; who vouches for it is here.
(= (country) (foldl-atom (bridges) () $all $b
               (union-atom $all ((By Public (Road home $b)) (By Public (Road $b sea))))))
(= (roads $ledger $here)
   (map-atom (filter-atom $ledger $r (minds:member (index-atom $r 1) $here)) (By $who $road) $road))
(= (without $ledger $place)
   (filter-atom $ledger $r
     (let (By $who (Road $a $b)) $r (not (if (== $a $place) True (== $b $place))))))

; To look is to be seen: the log says who asked about which place, and in
; which round.
(= (asks $log $round $who $map)
   (reach:asked $map (fn place (add-atom $log (Asked $round $who place)))))
(= (look $log $round $who $map $bridge)
   (reach:check (asks $log $round $who $map) home sea (Path home $bridge sea)))

; Four slots or fewer show bridges to all. The number of its own slot is
; what a traveller keeps to itself, as an order in which it would use
; them. What it asks about decides whether that stays so: only its own
; bridge (Openly), or all that the slots show (Among-all).
(= (shown $slots) (foldl-atom $slots () $all $s (case $s (((Slot $b) (union-atom $all ($b))) ($none $all)))))
(= (own $slots $order) (let (Slot $b) (minds:own $slots $order) $b))
(= (about $manner $slots $order)
   (case $manner ((Openly ((own $slots $order))) (Among-all (shown $slots)))))

; The watcher reads the log and nothing else. Whoever has asked about N
; bridges stands behind one of them, and nothing says which; so it counts
; 12/N for each and closes the bridge where it expects most.
(= (asked-about $log $round $who)
   (filter-atom (bridges) $b (> (size-atom (collapse (match $log (Asked $round $who $b) yes))) 0)))
(= (expected $log $round $bridge)
   (foldl-atom (people) 0 $sum $who
     (let $asked (asked-about $log $round $who)
       (if (minds:member $bridge $asked) (+ $sum (// 12 (size-atom $asked))) $sum))))
(= (closes $log $round $open)
   (let (Best $b $n)
        (foldl-atom $open (Best none -1) (Best $b $n) $new
          (let $e (expected $log $round $new) (if (> $e $n) (Best $new $e) (Best $b $n))))
     $b))

; One day: all look, then the watcher closes a bridge, and the slots are
; refilled by a rule that everybody knows. Who has lost its bridge moves,
; and can say why: among how many bridges it had been seen, and among how
; many it could have hidden by asking about all of them.
; (Now DAY SLOTS OPEN MOVES) is public. The orders are private notes.
(= (morning $n) (Now 0 (minds:refill (bridges) (fn b True) (minds:free $n)) (bridges) ()))
(= (day $log $manner $orders (Now $day $slots $open $moves))
   (let* (($closed (filter-atom (bridges) $b (not (minds:member $b $open))))
          ($map (roads (foldl-atom $closed (country) $left $b (without $left $b)) (Public)))
          ($seen (map-atom $orders (Order $who $order)
                   (map-atom (about $manner $slots $order) $b (look $log $day $who $map $b))))
          ($gone (closes $log $day $open))
          ($rest (filter-atom $open $b (not (== $b $gone))))
          ($next (minds:refill (bridges) (fn b (minds:member b $rest)) $slots))
          ($tomorrow (+ $day 1))
          ($all (foldl-atom $orders $moves $list (Order $who $order)
                  (if (== (own $slots $order) $gone)
                    (let* (($few (size-atom (asked-about $log $day $who))) ($many (size-atom $open))
                           ($to (own $next $order)))
                      (union-atom $list ((Moved $who $gone $to (Seen-among $few) (Could-hide-among $many)))))
                    $list))))
     (Now $tomorrow $next $rest $all)))
(= (days $log $manner $orders $now $n)
   (foldl-atom (range-atom 0 $n) $now $so-far $i (day $log $manner $orders $so-far)))
(= (looks $log)
   (map-atom (people) $who ($who (size-atom (collapse (match $log (Asked $r $who $p) yes))))))
(= (play $manner $n $orders)
   (let* (($log (new-space)) ((Now $day $slots $open $moves) (days $log $manner $orders (morning $n) 3)))
     (Result (Moves $moves) (Looks (looks $log)))))

; All keep the same bridge and ask only about it; the same three behind
; four slots, each with an order of its own; and behind two slots.
!(play Openly 4 ((Order ann (0 1 2 3)) (Order bo (0 1 2 3)) (Order cy (0 1 2 3))))
!(play Among-all 4 ((Order ann (0 1 2 3)) (Order bo (2 0 3 1)) (Order cy (3 2 1 0))))
!(play Among-all 2 ((Order ann (0 1)) (Order bo (1 0)) (Order cy (1 0))))

; A traveller can let a service keep its way. Bo's way does not touch the
; bridge that is closed: the proof survives, and one walk shows it. Ann's
; is broken: the answer stays, the proof is a new one.
(= (one-day $policy $closed)
   (let* (($map (roads (country) (Public))) ($later (roads (without (country) $closed) (Public)))
          ((Run $rounds $service $end) (keep:run $policy (keep:start $policy) $map home 100 ((Ask sea) (Edit $later) (Ask sea)))))
     (map-atom $rounds $r (index-atom $r 0))))
!(one-day (keep:retain) oak)
!(one-day (keep:retain) rope)

; Cy alone knows a ferry. When the last bridge is gone, all go by it.
(= (ferry) ((By cy (Road home ferry)) (By cy (Road ferry sea))))
(= (storm) (union-atom (ferry) ((By Public (Road home mill)))))
(= (goes $ledger $here) (reach:explore (roads $ledger $here) home sea 100))
(= (stands $ledger $here $report) (reach:check (roads $ledger $here) home sea $report))
; Whoever can show a way to the sea goes there. Whoever can show that
; there is none goes to the mill. Whoever can show neither waits.
(= (decides $report) (case (reach:kind $report) ((Path Sea) (Explored Mill) ($other Wait))))

!(goes (storm) (Public ann bo cy))
; Cy leaves and takes its word along. What ann has kept is no proof any
; more, and what is left shows that they can only count on the mill.
!(let $kept (goes (storm) (Public ann bo cy)) (stands (storm) (Public ann bo) $kept))
!(goes (storm) (Public ann bo))
!(decides (goes (storm) (Public ann bo)))
; Dov, from outside, says that there is a ford. As a mere report it is
; refused. When Dov vouches for the roads and is let in, it is a proof.
!(stands (storm) (Public ann bo) (Path home ford sea))
(= (ford) ((By dov (Road home ford)) (By dov (Road ford sea))))
!(goes (union-atom (storm) (ford)) (Public ann bo))
!(goes (union-atom (storm) (ford)) (Public ann bo dov))
!(decides (goes (union-atom (storm) (ford)) (Public ann bo dov)))
