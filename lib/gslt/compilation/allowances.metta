; An allowance changes the order of work within a first-answer search.
; A suspended task retains its actual call, pending equations, caller
; continuation and frontier. Only a genuinely failed alternative uses
; the ordinary path restart.

(= (allowance:used LNil) False)
(= (allowance:used (LCons (JudgmentPorts $_ $_1 $_2 $_3 $mode) $rest))
   (case $mode (((First (LCons $_4 $_5)) True) ($other (allowance:used $rest)))))

; A declaration with several readings keeps its written allowance
; even when the executable addresses of the readings are qualified.
(= (allowance:labels LNil LNil) LNil)
(= (allowance:labels (LCons (GoalClause $name $_ (form (LCons (token $j) $_1)) $_2) $goals)
                    (LCons (GoalClause $origin $_3 $_4 $_5) $raw))
   (LCons ($j ($name $origin)) (allowance:labels $goals $raw)))
(= (allowance:choices $limits LNil) "stop")
(= (allowance:choices $limits (LCons ($label $origin) $rest))
   (if (== $rest LNil) (gslt:format "(last-rule {})" (repr $label))
       (let $tail (allowance:choices $limits $rest)
         (case (gslt:lookup-type $limits $origin)
           ((none (gslt:format "(next-rule {} {})" (repr $label) $tail))
            ((some $units)
             (gslt:format "(limited {} {} {})" (repr $label) (price:balance (- $units 1) "spent") $tail)))))))
(= (allowance:ways $mode $labels)
   (let $limits (case $mode (((First $ls) $ls) ($_ LNil)))
     (allowance:choices $limits $labels)))

(= (allowance:ask $name $inputs $all)
   (gslt:format "(transform {} (take (restart (meter $frames $depth (root {} $c $k)) $rp $s)) (make (run (scan (meter $frames $depth (root {} $c $k)) (z. z) $rp $s) (under {} (@ (found))))))"
     $name $inputs $inputs $all))
(= (allowance:offer $name $all $ways $guard)
   (gslt:format "(transform {} (take (run (scan (meter $frames $depth $r) $p end $s) (under {} $k))){} (make (charge $frames idle (candidate {} $depth $r $p $s (under {} $k)))))"
     $name $all $guard $ways $all))
(= (allowance:select $name $all $inputs $values)
   (gslt:format "(transform {} (take (select-first (caller $frames $c) {} $k)) (make (restart (meter $frames top (choose {} {} $c $k)) end nil)))"
     $name $all $inputs $values))
(= (allowance:read $name $all $inputs $values)
   (gslt:format "(transform {} (take (restart (meter $frames $depth (choose {} $want $c $k)) $rp $s)) (make (run (scan (meter $frames $depth (choose {} $want $c $k)) (z. z) $rp $s) (under {} (@ (found-values {}))))))"
     $name $inputs $inputs $all $values))

; The unit is entry to an inference search. All its enclosing
; allowances pay for that same entry, including calls made by children.
; A debit takes one unit from the compact block representation of prices.
; The two stacks hold the unvisited and visited parts of the path.
(= (allowance:turns)
   (gslt:tuple-list (
    ("debit" (gslt:format "(take (charge (credit (k. (@apply k $rank $tail)) $wait $older) $seen $q)) (make (charge $older (credit {} $wait $seen) $q))"
                (price:pop "$rank" "$tail")))
    ("expire" "(take (charge (credit spent (saved $rest $next) $older) $seen $q)) (make (charge $older (turn (saved $seen $q) $rest) $next))")
    ; Visit each live leaf once in a round. A first turn keeps the
    ; enclosing position, a second turn advances that position. A
    ; newly opened alternative joins the next pass through this site.
    ("first-turn" "(take (charge (turn (saved $rest $next) $older) $seen $q)) (make (retain $older (last-turn (saved $seen $q) $rest) $next))")
    ("last-turn" "(take (charge (last-turn (saved $rest $next) $older) $seen $q)) (make (charge $older (turn (saved $seen $q) $rest) $next))")
    ("alone" "(take (charge (alone $older) $seen $q)) (make (charge $older (alone $seen) $q))")
    ("charged" "(take (charge idle $seen $q)) (make (resume $seen idle $q))")
    ("kept" "(take (retain idle $seen $q)) (make (resume $seen idle $q))")
    ("keep-first" "(take (retain (turn $other $older) $seen $q)) (make (retain $older (turn $other $seen) $q))")
    ("keep-last" "(take (retain (last-turn $other $older) $seen $q)) (make (retain $older (last-turn $other $seen) $q))")
    ("keep-alone" "(take (retain (alone $older) $seen $q)) (make (retain $older (alone $seen) $q))")
    ("keep-debit" (gslt:format "(take (retain (credit (k. (@apply k $rank $tail)) $wait $older) $seen $q)) (make (retain $older (credit {} $wait $seen) $q))"
                (price:pop "$rank" "$tail")))
    ("keep-expiry" "(take (retain (credit spent (saved $rest $next) $older) $seen $q)) (make (charge $older (turn (saved $seen $q) $rest) $next))")
    ("return-credit" "(take (resume (credit $left $other $rest) $older $q)) (make (resume $rest (credit $left $other $older) $q))")
    ("return-turn" "(take (resume (turn $other $rest) $older $q)) (make (resume $rest (turn $other $older) $q))")
    ("return-last" "(take (resume (last-turn $other $rest) $older $q)) (make (resume $rest (last-turn $other $older) $q))")
    ("return-alone" "(take (resume (alone $rest) $older $q)) (make (resume $rest (alone $older) $q))")
    ("dispatch" "(take (resume idle $frames (candidate $ts $depth $r $p $s $q))) (make (pick $ts (meter $frames $depth $r) $p $s $q))")
    ("sibling" "(take (resume idle $frames (sibling $depth $r (frame $trail $ts) $s))) (make (rewind (meter $frames $depth $r) $trail (others $ts) $s))")
   )))

; The last alternative has nobody to yield to at this site. It still
; shares work with any alternatives suspended at enclosing sites.
(= (allowance:pick $guard)
   (gslt:tuple-list (
    ("last" "(take (pick (last-rule $t) $r $p $s $q)) (make (try $t (scan $r (decision (x. (chosen $t x)) $p) end $s) (jump (q. (failed (scan $r $p end $s)))) $q))")
    ("more" "(take (pick (next-rule $t $more) $r $p $s $q)) (make (try $t (scan $r (decision (x. (chosen $t x)) $p) end (push (frame $p $more) $s)) (jump (q. (pick $more $r $p $s q))) $q))")
    ("limited" (gslt:format "(take (pick (limited $t $fuel $more) (meter $frames $depth $r) $p $s $q)){} (make (try $t (scan (meter (credit $fuel (saved idle (sibling (mark $depth) $r (frame $p $more) $s)) $frames) (mark $depth) $r) (decision (x. (chosen $t x)) $p) end nil) (jump (q. (pick $more (meter $frames $depth $r) $p $s q))) $q))" $guard))
    ("unspent" "(take (failed (scan (meter (credit $left (saved $seen $q) $older) (mark $depth) $r) $p end nil))) (make (resume $seen (alone $older) $q))")
    ("remaining" "(take (failed (scan (meter (turn (saved $seen $q) $older) (mark $depth) $r) $p end nil))) (make (resume $seen (alone $older) $q))")
    ("returning" "(take (failed (scan (meter (last-turn (saved $seen $q) $older) (mark $depth) $r) $p end nil))) (make (resume $seen (alone $older) $q))")
    ("both" "(take (failed (scan (meter (alone $older) (mark $depth) $r) $p end nil))) (make (failed (scan (meter $older $depth $r) $p end nil)))")
   )))

; Choosing an answer discards just the alternatives of that call.
; A nested absence gets its own search. It succeeds only when every
; branch is exhausted, including branches laid aside on earlier turns.
(= (allowance:entry)
   (gslt:tuple-list (
    ("choose" "(take (run normal (first-call $a $k))) (make (select-first (caller idle normal) $a $k))")
    ("nested" "(take (run (scan (meter $f $d (choose $g $want $c $k)) $p $rp $s) (first-call $a $next))) (make (select-first (caller $f (prior $d (choose $g $want $c $k) $p $rp $s)) $a $next))")
    ("selected" "(take (run (scan (meter $f $d (choose $g $want $c $k)) $p end $s) (found-values $got))) (make (commit $f $d $c (return-values $want $got $k)))")
    ("drop-credit" "(take (commit (credit $left $wait $f) (mark $d) $c $q)) (make (commit $f $d $c $q))")
    ("drop-turn" "(take (commit (turn $wait $f) (mark $d) $c $q)) (make (commit $f $d $c $q))")
    ("drop-last" "(take (commit (last-turn $wait $f) (mark $d) $c $q)) (make (commit $f $d $c $q))")
    ("drop-alone" "(take (commit (alone $f) (mark $d) $c $q)) (make (commit $f $d $c $q))")
    ("result" "(take (commit idle top normal $q)) (make (run normal $q))")
    ("child" "(take (commit $f top (prior $d $r $p $rp $s) $q)) (make (run (scan (meter $f $d $r) $p $rp $s) $q))")
    ("exhausted" "(take (failed (scan (meter idle top (choose $g $want normal $k)) $p end nil))) (make (failed normal))")
    ("child-failed" "(take (failed (scan (meter $f top (choose $g $want (prior $d $r $p $rp $s) $k)) $x end nil))) (make (failed (scan (meter $f $d $r) $p $rp $s)))")
    ("independent" "(take (restart (root $g $c $k) end nil)) (make (restart (meter idle top (root $g $c $k)) end nil))")
    ("all-for-absence" "(take (run (scan (meter $f $d (root $g $c $k)) $p $rp $s) (first-call $a $next))) (make (run (scan (meter $f $d (root $g $c $k)) $p $rp $s) (under $a $next)))")
    ("empty" "(take (failed (scan (meter idle top (root $g $c $k)) $p end nil))) (make (run $c (* $k)))")
    ("found" "(take (run (scan (meter $f $d (root $g $c $k)) $p end $s) (found))) (make (failed $c))")
   )))

(= (allowance:steps $prefix $tail $session)
   ; Only typed sessions supply this local registry entry. An ordered
   ; request uses the same continuation and backtracking as an ordinary
   ; choice, without yielding this rule's turn to a later alternative.
   (let* (($guard (if $session " (absent (registry order in-order))" ""))
          ($turns (if $session
            (LCons ("ordered" "(take (pick (limited $t $fuel $more) $r $p $s $q)) (read (registry order in-order)) (make (pick (next-rule $t $more) $r $p $s $q))") (allowance:turns))
            (allowance:turns)))
          ($rules (gslt:append (allowance:entry) (gslt:append (allowance:pick $guard) $turns))))
     (gslt:step-lines $prefix (gslt:append (gslt:shared-search) $rules) $tail)))
