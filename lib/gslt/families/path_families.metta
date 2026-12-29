; A vertex is an admission to stage.here. All the intermediate firings
; from one admission to the next are one edge, including the choices
; needed to establish side conditions. Equal successors can have several
; incoming edges, even several of the same rule at different occurrences.
;
; Collect the edges on the ordinary stage program with silent history.
; A final observer exposes the current closed representative. Its result
; is used only to share suffixes and cut repeated *conversion* vertices.
; The observer itself never enters a word. The unmodified stage checks
; every published word against the actual source and destination.

(= (walk:observation $body $environment $claim)
   (let* (($prefix (image:unused $body "stage."))
          ($rows (case $environment (((Providers $r $_) $r) ($plain $plain))))
          ($text (stage:program $body $environment $claim))
          ($peek (str:concat $prefix "peek"))
          ($view (gslt:format "(transform {} (take (stage.here $op $s $p $end $cuts $log) {}) (make (answer (vertex $op $s (@apply $p (lam (lam ^0)))))))"
                     (repr $peek) $rows)))
     (Observation (gslt:format "{}\n{}\n" $text $view) (stage:paths $body $environment) $peek
                  (str:concat $prefix "accept") (str:concat $prefix "exchange"))))

(= (walk:read $text $prefix $step $fuel)
   (if (<= $fuel 0) (Pending 0)
     (stage:replay $text (gslt:format "budget={}" $fuel)
                   (recorded (walk:word (LCons $step $prefix))))))

(= (walk:find $wanted LNil) none)
(= (walk:find $wanted (LCons (Choice $site $step) $more))
   (if (== $wanted $site) (some $step) (walk:find $wanted $more)))

; The graph has an initial segment, a set of already expanded points,
; accepting steps and a multimap of complete directed or equation edges.
(= (walk:arrive (Graph $start $seen $ends $edges) origin $kind $part $point)
   (Graph (Start $point $part) $seen $ends $edges))
(= (walk:arrive (Graph $start $seen $ends $edges) (At $from) $kind $part $point)
   (Graph $start $seen $ends (LCons ($from (Arc $kind $part $point)) $edges)))
(= (walk:visit (Graph $start $seen $ends $edges) $point $end)
   (let $last (case $end ((none $ends) ((some $step) (LCons ($point $step) $ends))))
     (Graph $start (LCons $point $seen) $last $edges)))

; Give the already selected finite witness the first turn. Its word
; orders the queue but never establishes an edge. Append every other
; firing in breadth order, including further occurrences of the same
; rule with the same successor.
(= (walk:add (Adding $guide $front $back) $source $kind $depth $prefix $part $step)
   (let* (($path (LCons $step $prefix))
          ($local (LCons $step $part))
          ($lead (case $guide
             (((LCons ($i $site) $tail)
               (if (and (== $i (index-atom $step 0)) (== $site (index-atom $step 1))) (some $tail) none))
              ($other none)))))
     (case $lead
       (((some $rest)
         (Adding LNil (LCons (Inspect $source $kind $depth $path $local $rest) $front) $back))
        (none (Adding $guide $front (LCons (Inspect $source $kind $depth $path $local LNil) $back)))))))

(= (walk:inside LNil $source $kind $depth $prefix $part $back) $back)
(= (walk:inside (LCons (Choice $_ $step) $more) $source $kind $depth $prefix $part $back)
   (walk:inside $more $source $kind $depth $prefix $part
     (walk:add $back $source $kind $depth $prefix $part $step)))
(= (walk:outside $observer LNil $point $depth $prefix $back) $back)
(= (walk:outside (Observation $text $paths $peek $accept $exchange) (LCons (Choice $site $step) $more)
                 $point $depth $prefix $back)
   (let* (($kind (if (== $site $exchange) equation directed))
          ($jobs (if (or (== $site $accept) (== $site $peek)) $back
                       (walk:add $back (At $point) $kind $depth $prefix LNil $step))))
     (walk:outside (Observation $text $paths $peek $accept $exchange) $more $point $depth $prefix $jobs)))

; A normalized collection can have infinitely many presentations of
; the identity exchange. If state exploration exhausts its entire
; conversion class at a singleton, no simple conversion can leave it.
; In every other case keep all of the original exchange attempts.
(= (walk:except $name LNil) LNil)
(= (walk:except $name (LCons (Choice $site $step) $more))
   (let $tail (walk:except $name $more)
     (if (== $name $site) $tail (LCons (Choice $site $step) $tail))))
(= (walk:exits $paths $exchange $s $v $choices $fuel)
   (let $allowance (floor-math (/ $fuel 8))
     (if (or (<= $allowance 0) (== (walk:find $exchange $choices) none))
         (Exits $choices $fuel)
         (let* (($query (str:concat $paths (stage:request $s $v = "every" "nil" silent)))
                ($options (gslt:format "outcomes=answer,budget={}" $allowance))
                ($result (tcalc:outcomes $query $options)))
           (case (stage:vertices (gslt:tuple-list $result))
             (((Vertices (LCons (point $sort $value) LNil) (complete (work $w)))
               (let $alone (and (== $sort $s) (gslt:alpha-eq $value $v))
                 (Exits (if $alone (walk:except $exchange $choices) $choices) (- $fuel $w))))
              ((Vertices $_ ($_1 (work $used))) (Exits $choices (- $fuel $used)))))))))

(= (walk:graph $observer $limit $fuel LNil $back $closed $graph)
   (case $back
     ((LNil (Observed $fuel $closed $graph))
      ($queue (walk:graph $observer $limit $fuel (gslt:reverse $queue) LNil $closed $graph)))))
(= (walk:graph (Observation $text $paths $peek $accept $exchange) $limit $fuel
                (LCons (Inspect $source $kind $depth $prefix $part $guide) $more) $back $closed $graph)
   (let $observer (Observation $text $paths $peek $accept $exchange)
     (if (<= $fuel 0) (Observed 0 incomplete $graph)
       (case (walk:extend $text $prefix $fuel)
         (((Next $left $entire $choices)
           (let $certain (if $entire $closed incomplete)
             (case (walk:find $peek $choices)
               ((none
                 (let (Adding $_x $next $jobs)
                      (walk:inside $choices $source $kind $depth $prefix $part (Adding $guide $more $back))
                   (walk:graph $observer $limit $left $next $jobs $certain $graph)))
                ((some $step)
                 (case (walk:read $text $prefix $step $left)
                   (((Found (vertex $op $s $v) $_ $cost)
                     (let* (($point (gslt:alpha-canon LNil (vertex $op $s $v)))
                            ($key (repr $point))
                            ($visited (walk:arrive $graph $source $kind $part $key))
                            ((Graph $_1 $known $_2 $_3) $visited)
                            ($remaining (- $left $cost)))
                       (if (gslt:member $key $known)
                           (walk:graph $observer $limit $remaining $more $back $certain $visited)
                           (if (> $depth $limit)
                               (walk:graph $observer $limit $remaining $more $back
                                 (if (== $certain incomplete) incomplete pending) $visited)
                               (let* (($seen (walk:visit $visited $key (walk:find $accept $choices)))
                                      ((Exits $outgoing $leftover)
                                        (walk:exits $paths $exchange $s $v $choices $remaining))
                                      ((Adding $_4 $front $queue)
                                        (walk:outside $observer $outgoing $key (+ $depth 1) $prefix (Adding $guide $more $back))))
                                 (walk:graph $observer $limit $leftover $front $queue $certain $seen))))))
                    ((Pending $used) (walk:graph $observer $limit (- $left $used) $more $back incomplete $graph))
                    ($fault (Interrupted $fault)))))))))
          ($stopped $stopped))))))

; A conversion uses a simple path. Rank limits the directed steps
; and each conversion segment separately. A directed step restores
; the conversion allowance. Two walks reaching a point stay distinct.
(= (walk:reverse LNil) LNil)
(= (walk:reverse (LCons ($source (Arc $_ $_1 $destination)) $more))
   (LCons ($destination $source) (walk:reverse $more)))
(= (walk:accepts LNil) LNil)
(= (walk:accepts (LCons ($point $_) $more))
   (LCons $point (walk:accepts $more)))
(= (walk:successors LNil $targets $left $seen $prefix $back $complete)
   (Queue $back $complete))
(= (walk:successors (LCons (Arc $kind $part $to) $more) $targets (Moves $steps $equations $rank)
                    $seen $prefix $back $complete)
   (let* (($left (Moves $steps $equations $rank))
          ($simple (== $kind equation)))
     (if (or (not (gslt:member $to $targets)) (and $simple (gslt:member $to $seen)))
         (walk:successors $more $targets $left $seen $prefix $back $complete)
         (if (== (if $simple $equations $steps) 0)
             (walk:successors $more $targets $left $seen $prefix $back False)
             (let* (($next (if $simple (Moves $steps (- $equations 1) $rank)
                                       (Moves (- $steps 1) $rank $rank)))
                    ($visits (LCons $to (if $simple $seen LNil)))
                    ($job (Trail $to $next $visits (gslt:append $part $prefix))))
               (walk:successors $more $targets $left $seen $prefix (LCons $job $back) $complete))))))

(= (walk:trails $network LNil $back $fuel $limit $hits $done)
   (case $back
     ((LNil (Listed $fuel $done $hits))
      ($more (walk:trails $network (gslt:reverse $more) LNil $fuel $limit $hits $done)))))
(= (walk:trails (Network $edges $ends $targets)
               (LCons (Trail $key $left $seen $prefix) $more) $back $fuel $limit $hits $done)
   (if (or (<= $fuel 0) (<= $limit 0)) (Listed $fuel False $hits)
       (let* (($network (Network $edges $ends $targets))
              ((Queue $queue $closed)
                (walk:successors (gslt:str-map-get $edges $key) $targets $left $seen $prefix $back $done)))
         (case (gslt:str-map-get $ends $key)
           ((LNil (walk:trails $network $more $queue (- $fuel 1) $limit $hits $closed))
            ((LCons $last LNil)
             (walk:trails $network $more $queue (- $fuel 1) (- $limit 1)
               (LCons (recorded (walk:word (LCons $last $prefix))) $hits) $closed)))))))

(= (walk:from $rank $limit $reserve (Observed $fuel $complete (Graph none $_ $_1 $_2)))
   (Listed (+ $fuel $reserve) False LNil))
(= (walk:from $rank $limit $reserve
             (Observed $fuel $complete (Graph (Start $first $prefix) $_ $ends $edges)))
   (let* (($targets (gslt:leads-to (gslt:str-map-build (walk:reverse $edges)) (walk:accepts $ends) LNil))
          ($network (Network (gslt:str-map-build (gslt:reverse $edges)) (gslt:str-map-build $ends) $targets))
          ($queue (LCons (Trail $first (Moves $rank $rank $rank) (LCons $first LNil) $prefix) LNil)))
     (walk:trails $network $queue LNil (+ $fuel $reserve) $limit LNil (== $complete complete))))
(= (walk:claims $claim LNil $tail) $tail)
(= (walk:claims (prove $s $a $op $b) (LCons $proof $more) $tail)
   (let $claim (prove $s $a $op $b)
     (walk:claims $claim $more (LCons (prove $s $a $op $b $proof) $tail))))
(= (walk:enumerate $code $environment $claim $rank $limit $budget $spent $guide)
   (let* (($view (walk:observation $code $environment $claim))
          ($free (- $budget $spent))
          ($reserve (floor-math (/ $free 8)))
          ($initial (LCons (Inspect origin initial 0 LNil LNil $guide) LNil))
          ; Up to rank directed moves and rank+1 conversion segments.
          ($radius (if (stage:with-laws $code) (* $rank (+ 2 $rank)) $rank))
          ($graph (walk:graph $view $radius (- $free $reserve) $initial LNil complete (Graph none LNil LNil LNil))))
     (case $graph
       (((Observed $_ $status $_2)
         (let* (((Listed $remaining $closed $hits) (walk:from $rank $limit $reserve $graph))
                ($open (if (or (== $status incomplete) (<= $remaining 0)) incomplete pending)))
           (FamilyAt $rank (if $closed complete $open) (- $budget $remaining) (walk:claims $claim $hits LNil))))
        ($other $other)))))

; A reflexive walk has no rule on which to enforce the endpoint sorts.
; Establish those sorts before opening the local search. Listed probes
; supply their own checked coordinates when their maps are followed.
(= (walk:coordinates $program (prove $types $x $op $y) $profile)
   (let (Pair $a $b) (gslt:path-sorts $types)
     (case (Pair (gslt:probe-coordinate $program $a $x $profile)
                 (gslt:probe-coordinate $program $b $y $profile))
       (((Pair (Ok $u) (Ok $v)) (Ok (prove $types $u $op $v)))
        ((Pair (Ok $_) $bad) $bad)
        ((Pair $bad $_1) $bad)))))
(= (every:walks $program $claim $rank $limit $profile)
   (if (and (price:natural $rank) (price:natural $limit))
       (case (walk:coordinates $program $claim $profile)
         (((Ok $goal) (walk:bounded $program $goal $rank $limit $profile))
          ($bad $bad)))
       (gslt:invalid "a path rank and a result bound must be natural numbers" ($rank $limit))))

; An exhausted reachable-state search proves absence even on a cyclic
; graph. If there is a path, spend the remaining allowance on its family.
; A cut never licenses an empty-family result.
(= (walk:bounded (StageActions $raw $lang $page $environment) $claim $rank $limit $profile)
   (case (stage:using $raw $lang $page $profile)
     (((Ok $text)
       (let* (($code (stage:with-operands $text $lang $page $claim))
              ($body (stage:program $code $environment $claim)))
         (case (stage:selection $body $profile)
           (((Found reached (recorded $steps) $spent)
             (walk:enumerate $code $environment $claim $rank $limit (gslt:image-rank-limit $profile)
               $spent (gslt:receipt-fields steps $steps)))
            ((Exhausted $used) (FamilyAt $rank complete $used LNil))
            ((Pending $used) (FamilyAt $rank incomplete $used LNil))
            ($issue $issue)))))
      ($other $other))))
