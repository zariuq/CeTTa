; Values, finite sequences and evaluation policies for Relay.
; Arguments of ordinary functions are values. Pass (quote expr) when
; choosing a demand policy, including for a computation supplied as data.
(= (id $x) $x)
(= (compose $f $g) (fn x ($f ($g x))))
(= (map $f $xs) (map-atom $xs $x ($f $x)))
(= (filter $p $xs) (filter-atom $xs $x ($p $x)))
(= (fold $f $z $xs) (foldl-atom $xs $z $acc $x ($f $acc $x)))
(= (sum $xs) (fold + 0 $xs))
(= (length $xs) (foldl-atom $xs 0 $n $x (+ $n 1)))
(= (reverse $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))
(= (answers $program) (answers:values (reify (run $program))))
(= (evaluate eager $code $body)
   (let $v (run $code) ($body (fn ignored $v))))
(= (evaluate need $code $body)
   (delay $cell (run $code) ($body (fn ignored (force $cell)))))
(= (evaluate name $code $body)
   ($body (fn ignored (run $code))))
; A scope can pass its policy on as an ordinary function. An operand is
; quoted once. Its client receives a demand, never an implicit splice
; into the client's own quotations.
(= (with-demand $policy $scope)
   ($scope (fn code (fn client (evaluate $policy code client)))))
(= (twice $demand) (Pair ($demand ()) ($demand ())))
(= (iterate $f $seed) (amb $seed (iterate $f ($f $seed))))
; A continuation receives the committed data, never the right to publish.
; Its computation is separate: failure does not roll back the commit.
(= (after-commit $team $proposal $visit)
   (case (commit $team $proposal)
     (((Committed $receipt) (Published ($visit $receipt)))
      ($reason (Refused $reason)))))
(= (first $program $fuel)
   (let $work (search (run $program)) (take $work 1 $fuel)))

; Strategy programs inspect detached alternatives. Keeping the ticket
; separate from the code distinguishes identical pending occurrences.
(= (rank $score (Open $ticket $code)) (Rank ($score $code) $ticket))
(= (rank $score (InFlight $ticket $code)) (Rank ($score $code) $ticket))
(= (better None $candidate) $candidate)
(= (better (Rank $n $id) (Rank $m $other))
   (if (> $m $n) (Rank $m $other) (Rank $n $id)))
(= (preferred $score $choices)
   (foldl-atom $choices None $best $choice (better $best (rank $score $choice))))
(= (focus $h $score)
   (case (preferred $score (work:choices $h))
         (((Rank $weight $ticket) (work:select $h $ticket))
          (None no-work))))
(= (prefer $label) (fn code (if (== code $label) 1 0)))

; A selector may inspect successors and return a proposal. It receives
; no grant. A stalled or refused exploration is not an empty choice.
(= (choose-transition $score $report)
   (if (== (car-atom $report) Offers)
       (let (Rank $score-found $selected)
         (foldl-atom (cdr-atom $report) None $best $proposal
           (better $best (Rank ($score (preview $proposal)) $proposal)))
         $selected)
       $report))
