; ---- the order of the operators of a notation ----
; A priorities line holds groups of constructors, the tightest first. The
; lines of a theory and of all its parts count together. Constructors of one
; group stand at one level, and groups that share a constructor are one level.
; A level is tighter than another if the lines say so, directly or in steps.
;
;   group     (note:group SIDE MEMBERS), SIDE left | right | none
;   level     (note:level SIDE MEMBERS LOOSER), LOOSER the numbers of all looser levels
;   order     (note:order LEVELS), or (gslt:bad REASON MEMBERS) if the lines contradict each other
(= (order:side $a $b)
   (if (== $a none) $b (if (== $b none) $a (if (== $a $b) $a both))))
(= (order:add-group (note:group $side $members) LNil) (LCons (note:group $side $members) LNil))
(= (order:add-group (note:group $side $members) (LCons (note:group $s $ms) $rest))
   (if (gslt:any-member $members $ms)
       (order:add-group (note:group (order:side $side $s) (gslt:dedup (gslt:append $ms $members))) $rest)
       (LCons (note:group $s $ms) (order:add-group (note:group $side $members) $rest))))
(= (order:add-line LNil $levels) $levels)
(= (order:add-line (LCons $group $groups) $levels)
   (order:add-line $groups (order:add-group $group $levels)))
(= (order:add-lines LNil $levels) $levels)
(= (order:add-lines (LCons $line $lines) $levels)
   (order:add-lines $lines (order:add-line $line $levels)))

(= (order:number LNil $x $i) none)
(= (order:number (LCons (note:group $s $members) $levels) $x $i)
   (if (gslt:member $x $members) (some $i) (order:number $levels $x (+ $i 1))))
(= (order:number-of $levels (note:group $_ (LCons $x $_2))) (gslt:get-or (order:number $levels $x 0) -1))
(= (order:line-edges $levels $line)
   (case $line
     (((LCons $a (LCons $b $rest))
       (LCons ((order:number-of $levels $a) (order:number-of $levels $b))
              (order:line-edges $levels (LCons $b $rest))))
      ($_ LNil))))
(= (order:edges $levels LNil) LNil)
(= (order:edges $levels (LCons $line $lines))
   (gslt:append (order:line-edges $levels $line) (order:edges $levels $lines)))
(= (order:targets $n LNil) LNil)
(= (order:targets $n (LCons ($a $b) $edges))
   (if (== $a $n) (LCons $b (order:targets $n $edges)) (order:targets $n $edges)))
(= (order:reached $edges LNil $seen) $seen)
(= (order:reached $edges (LCons $n $todo) $seen)
   (if (gslt:member $n $seen) (order:reached $edges $todo $seen)
       (order:reached $edges (gslt:append (order:targets $n $edges) $todo) (LCons $n $seen))))
(= (order:number-levels $edges LNil $i) LNil)
(= (order:number-levels $edges (LCons (note:group $side $members) $rest) $i)
   (LCons (note:level $side $members (order:reached $edges (order:targets $i $edges) LNil))
          (order:number-levels $edges $rest (+ $i 1))))

; A cycle is reported with every constructor that stands on it.
(= (order:on-cycle LNil $i) LNil)
(= (order:on-cycle (LCons (note:level $side $members $looser) $rest) $i)
   (if (gslt:member $i $looser) (gslt:append $members (order:on-cycle $rest (+ $i 1)))
       (order:on-cycle $rest (+ $i 1))))
(= (order:both-sides LNil) LNil)
(= (order:both-sides (LCons (note:level $side $members $looser) $rest))
   (if (== $side both) $members (order:both-sides $rest)))
(= (order:levels $lines)
   (let* (($groups (order:add-lines $lines LNil))
          ($levels (order:number-levels (order:edges $groups $lines) $groups 0))
          ($cycle (order:on-cycle $levels 0)) ($both (order:both-sides $levels)))
     (if (not (== $cycle LNil)) (gslt:bad "the priorities contradict each other" $cycle)
         (if (not (== $both LNil)) (gslt:bad "operators of one level repeat from the left and from the right" $both)
             (note:order $levels)))))

; How A stands to B: tighter, looser, left or right for one level that
; repeats from this side, apart for one level that does not repeat, or none if
; the lines leave it open.
(= (order:level-of LNil $x $i) none)
(= (order:level-of (LCons (note:level $side $members $looser) $rest) $x $i)
   (if (gslt:member $x $members) (some (note:at-level $i $side $looser)) (order:level-of $rest $x (+ $i 1))))
(= (order:compare $levels $a $b)
   (case (note:pair (order:level-of $levels $a 0) (order:level-of $levels $b 0))
     (((note:pair (some (note:at-level $i $side $under)) (some (note:at-level $j $_ $below)))
       (if (== $i $j) (if (== $side none) apart $side)
           (if (gslt:member $j $under) tighter
               (if (gslt:member $i $below) looser none))))
      ($_2 none))))
