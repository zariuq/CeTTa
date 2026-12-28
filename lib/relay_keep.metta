!(import! &self reach)

; Keeping proofs whose source may change, and paying for it.
;
; A service answers questions (Ask GOAL) about the places that can be
; reached from a start. Between rounds it may keep a search tree of the
; map, or a part of one. The map belongs to somebody else: it is given
; anew in every round, and what is kept is never more than a hint. Before
; a kept way is told, it is walked again on the present map. If it is
; broken, or none is kept, the search goes on from what the present map
; still explains, or begins.
;
; An answer is a report, and who receives it can read it with
; reach:check. If the budget of a round runs out, the report is the
; unfinished search, and never a denial.
;
; A policy (Policy MEMORY STEP) decides what to keep. STEP is a function
; from its memory to a function from the kind of an event (ask, edit or
; quiet) to (Keep PART MEMORY) or (Drop MEMORY). PART is a function from
; the search to a function from the last question, (Goal G) or None, to
; the search that is kept. A policy sees neither the map nor the goal,
; nor what will come.
;
; There is no meter in here. What the service costs is seen from outside:
; reach:asked shows each look at the map, and every round tells how many
; entries are kept until the next one, (Held N).

(= (keep:start (Policy $memory $step)) (Service $memory None None))
; The same service from now on under another policy, which begins anew
; and takes over what is kept.
(= (keep:under (Policy $memory $step) (Service $old $kept $last)) (Service $memory $kept $last))

; The entries of a search, newest first; none if nothing is kept.
(= (keep:entries $search)
   (case (reach:entries $search) (((Entries $entries) $entries) ($none ()))))
(= (keep:size $search) (size-atom (keep:entries $search)))

; What is kept can be used if its oldest entry is this start.
(= (keep:rooted $search $start)
   (let $entries (keep:entries $search)
     (if (== $entries ()) False
       (== (index-atom $entries (- (size-atom $entries) 1)) (At $start $start)))))

(= (keep:answer $map $start $budget $kept $goal)
   (let $ready (reach:tell $goal $kept)
     (if (if (== (reach:kind $ready) Path) (== (reach:check $map $start $goal $ready) Reachable) False)
       (Told $ready $kept)
       (let $search (if (keep:rooted $kept $start) (reach:search-on $map $goal $kept $budget)
                      (reach:search $map $start $goal $budget))
         (let $report (reach:tell $goal $search) (Told $report $search))))))

; One round on the present map: the reply, (Answer REPORT) or Nothing,
; how much is kept, and the service as it goes on.
(= (keep:round (Policy $first $step) $map $start $budget (Service $memory $kept $last) $event)
   (case $event
     (((Ask $goal)
        (let (Told $report $search) (keep:answer $map $start $budget $kept $goal)
          (keep:decide $step $memory $search (Goal $goal) ask (Answer $report))))
      ((Edit $new) (keep:decide $step $memory $kept $last edit Nothing))
      ($other (keep:decide $step $memory $kept $last quiet Nothing)))))
(= (keep:decide $step $memory $search $last $kind $reply)
   (case (($step $memory) $kind)
     (((Keep $part $next)
        (let $held (if (== $search None) None (($part $search) $last))
          (Round $reply (Held (keep:size $held)) (Service $next $held $last))))
      ((Drop $next) (Round $reply (Held 0) (Service $next None None))))))

; A whole run: the replies with what was kept, the service at the end,
; which can go on later or in another process, and the present map. The
; map changes with (Edit MAP).
(= (keep:run $policy $service $map $start $budget $events)
   (foldl-atom $events (Run () $service $map) (Run $rounds $now $here) $event
     (let* (($there (case $event (((Edit $new) $new) ($other $here))))
            ((Round $reply $held $next) (keep:round $policy $there $start $budget $now $event)))
       (Run (union-atom $rounds (($reply $held))) $next $there))))

; Parts of a search: all of it, or only the way to the last goal.
(= (keep:whole) (fn search (fn last search)))
(= (keep:way) (fn search (fn last
   (case last
     (((Goal $goal)
        (let $way (reach:walk (keep:entries search) $goal)
          (if (== (reach:kind $way) Path)
            (let* ((($start $places) (decons-atom (cdr-atom $way)))
                   ((Seen-to $last $entries)
                      (foldl-atom $places (Seen-to $start ((At $start $start))) (Seen-to $from $all) $to
                        (let $more (cons-atom (At $to $from) $all) (Seen-to $to $more))))
                   ($seen (cons-atom Seen $entries)) ($next (cons-atom Next ())))
              (Unfinished $seen $next))
            search)))
      ($none search))))))

; Policies. None of them is right for every stream of events.
(= (keep:retain) (Policy on (fn m (fn kind (Keep (keep:whole) on)))))
(= (keep:cold) (Policy off (fn m (fn kind (Drop off)))))
(= (keep:partly) (Policy on (fn m (fn kind (Keep (keep:way) on)))))
; Rent or buy. To hold the search through a round costs one unit, and an
; edit costs REPAIR units more. After a question keep it as long as this
; costs no more than LIMIT altogether; the memory is what may still be
; spent. If a search is worth D quiet rounds, the limit D - 1 never costs
; more than 2 - 1/D times what somebody pays who knows the future, however
; often the map is edited, and no policy without a lot does better. This
; holds for whole numbers D and REPAIR, and not for all others.
(= (keep:patience $limit) (keep:patience $limit 0))
(= (keep:patience $limit $repair)
   (Policy 0 (fn m (fn kind
     (let* (($left (if (== kind ask) $limit m)) ($cost (if (== kind edit) (+ 1 $repair) 1)))
       (if (>= $left $cost) (let $less (- $left $cost) (Keep (keep:whole) $less)) (Drop 0)))))))
; The best limit if a search can cost anything from $a to $b quiet rounds,
; whole numbers, and shows its cost only when it is made. It is the last
; $k with $k * ($k + 1) at most $a * ($b - 1), or the next one, and never
; costs more than 1 + sqrt(($b - 1) / $a) times the least cost.
(= (keep:limit-within $a $b) (keep:better-limit $a $b (keep:last-limit $a $b 0)))
(= (keep:last-limit $a $b $k)
   (if (> (* (+ $k 1) (+ $k 2)) (* $a (- $b 1))) $k (keep:last-limit $a $b (+ $k 1))))
(= (keep:better-limit $a $b $k)
   (if (> (* (+ $k $b) $a) (* (+ (+ $k 1) $a) (+ $k 1))) (+ $k 1) $k))
; The limit by lot. $draw is a number from 0 to below 1 that nobody else
; knows. The limit D - 1 - i has a chance in proportion to (1 - 1/D)^i;
; then the average cost is at most 1 / (1 - (1 - 1/D)^D) times that of
; somebody who knows the future, less than 1.59, and no lot does better.
(= (keep:limit $d $draw)
   (let* (($chances (foldl-atom (range-atom 0 $d) (Chances 1 ()) (Chances $w $all) $i
                      (let* (($next (/ (* $w (- $d 1)) $d)) ($more (union-atom $all (cons-atom $w ())))) (Chances $next $more))))
          ((Chances $w $weights) $chances) ($sum (foldl-atom $weights 0 $s $x (+ $s $x)))
          ((Drawn $found $rest)
             (foldl-atom (range-atom 0 $d) (Drawn None (* $draw $sum)) (Drawn $found $rest) $i
               (let $x (index-atom $weights $i)
                 (if (== $found None) (if (< $rest $x) (Drawn (- (- $d 1) $i) $rest) (Drawn None (- $rest $x))) (Drawn $found $rest))))))
     $found))
; A finite controller as data: (Controller (State NAME yes-or-no (ask S)
; (edit S) (quiet S)) ...), the first state first. It keeps the search
; while it is in a state with yes.
(= (keep:controlled $controller)
   (let* (($states (cdr-atom $controller)) ((State $first $holds $a $e $q) (car-atom $states)))
     (Policy $first
       (fn m (fn kind
         (let* (($next (foldl-atom $states m $to (State $name $yes (ask $x) (edit $y) (quiet $z))
                         (if (== $name m) (if (== kind ask) $x (if (== kind edit) $y $z)) $to)))
                ($keeps (foldl-atom $states no $yes (State $name $h $x $y $z) (if (== $name $next) $h $yes))))
           (if (== $keeps yes) (Keep (keep:whole) $next) (Drop $next))))))))
; Learning from what has come so far: keep the search if questions have
; been at least 1 of every $rate rounds, counted with one round of each
; kind in advance.
(= (keep:learning $rate)
   (Policy (Seen 1 2) (fn m (fn kind
     (let* (((Seen $asked $all) m) ($a (if (== kind ask) (+ $asked 1) $asked)) ($n (+ $all 1)))
       (if (>= (* $a $rate) $n) (Keep (keep:whole) (Seen $a $n)) (Drop (Seen $a $n))))))))
; The same policy with a limit: of a search with more than $most entries
; it keeps only this part, and nothing if that is still too much.
(= (keep:at-most $most $small (Policy $memory $step))
   (Policy $memory (fn m (fn kind
     (case (($step m) kind)
       (((Keep $part $next)
          (Keep (fn search (fn last
                  (let $all (($part search) last)
                    (if (> (keep:size $all) $most)
                      (let $less (($small search) last) (if (> (keep:size $less) $most) None $less))
                      $all)))) $next))
        ($drop $drop)))))))

; A policy of somebody else. Here its step is a term that the checker
; reads: a function from its memory, of a type M that it declares, and
; from an event to a choice. Such a term always decides, and it can use
; nothing but these two: no map, no goal, no space, no log. It says how
; much to keep: all, the way to the last goal, or nothing.
(: keep:Event (Inductive 0 (Sort 0)
   (Constructors (keep:ask keep:Event) (keep:edit keep:Event) (keep:quiet keep:Event))))
(: keep:Choice (Inductive 1 (Pi M (Sort 0) (Sort 0))
   (Constructors
     (keep:all (Pi M (Sort 0) (Pi next M (keep:Choice M))))
     (keep:path (Pi M (Sort 0) (Pi next M (keep:Choice M))))
     (keep:nothing (Pi M (Sort 0) (Pi next M (keep:Choice M)))))))
(= (keep:typed $M $first $step)
   (case ((type:check $first $M) (type:check $step (Pi m $M (Pi e keep:Event (keep:Choice $M)))))
     ((((Checked $N) (Checked $T))
         (Policy $first (fn m (fn kind
           (let $event (keep:event kind) (keep:chosen (type:normal (App (App (Ann $T $step) m) $event))))))))
      ($why (NotTyped $why)))))
(= (keep:event $kind) (case $kind ((ask keep:ask) (edit keep:edit) ($other keep:quiet))))
(= (keep:chosen (Normal $T $choice))
   (case $choice
     (((keep:all $M $next) (Keep (keep:whole) $next))
      ((keep:path $M $next) (Keep (keep:way) $next))
      ((keep:nothing $M $next) (Drop $next)))))
