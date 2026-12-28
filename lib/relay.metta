; Values, finite sequences and evaluation policies for Relay.
; Arguments of ordinary functions are values. Pass (quote expr) when
; choosing a demand policy, including for a computation supplied as data.
(= (id $x) $x)
(= (compose $f $g) (fn x ($f ($g x))))
(= (map $f $xs) (map-atom $xs $x ($f $x)))
(= (filter $p $xs) (filter-atom $xs $x ($p $x)))
(= (fold $f $z $xs) (foldl-atom $xs $z $acc $x ($f $acc $x)))
(= (sum $xs) (fold + 0 $xs))
(= (max $x $y) (if (>= $x $y) $x $y))
(= (length $xs) (size-atom $xs))
(= (append $xs $ys) (union-atom $xs $ys))
(= (sort $xs) (sequence:sort $xs))
(= (reverse $xs) (foldl-atom $xs () $acc $x (cons-atom $x $acc)))
(= (answers $program) (answers:values (reify (run $program))))

; A control receives its unevaluated operands in the caller's scope.
(: relay:controls (AbtSignatures
   (AbtSignature once (Fields source) Bind0)
   (AbtSignature forall (Fields source predicate) Bind0)
   (AbtSignature relay:if (Fields guard yes) Bind0)
   (AbtSignature relay:if (Fields guard yes no) Bind0)))
(: (Strategy once) (demand))
(: (Strategy forall) (demand predicate))
(: (Strategy relay:if) (demand guard))
(= (once $source) (work:once (run $source)))
; A single True witnesses a predicate. A single False defeats the
; universal. With neither verdict, keep the question for a later reader.
(= (quantify $decisive $tests $pending)
   (if (fold-space or False (reify (let $x (reflect $tests) (== $x $decisive))))
       $decisive
       (if (fold-space and True (reify (let $x (reflect $tests) (== $x (not $decisive)))))
           (not $decisive)
           $pending)))
(= (forall $source $predicate)
   (quantify False
     (reify (let $x (run $source) (quantify True (reify ($predicate $x)) unknown)))
     (quote (forall $source $predicate))))
(= (relay:if $guard $yes) (if $guard (run $yes) (empty)))
(= (relay:if $guard $yes $no) (if $guard (run $yes) (run $no)))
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

; A detached plan can travel without the queue owner. Equal keys
; compare by ticket position, retaining every occurrence in order.
(= (stage-order $key $view)
   (if (== (get-metatype $view) Expression)
      (case $view
        ((() no-work)
         ((interrupted $why) $view)
         ($choices
           (let $ranked (map-atom $choices $item (rank $key $item))
             (Order (map-atom (sort $ranked) (Rank $k $ticket) $ticket))))))
      $view))

; A selector may inspect successors and return a proposal. It receives
; no grant. A stalled or refused exploration is not an empty choice.
(= (choose-transition $score $report)
   (if (== (car-atom $report) Offers)
       (let (Rank $score-found $selected)
         (foldl-atom (cdr-atom $report) None $best $proposal
           (better $best (Rank ($score (preview $proposal)) $proposal)))
         $selected)
       $report))
