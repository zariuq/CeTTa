; Paths and equal behaviour in theories whose moves the outer constructors of
; the rules do not show. A question never gets the opposite answer. The words
; yes and no ask for a decision, never-yes and never-no leave it open, because
; the search does not come to an end.
!(import! &self "../../lib/tcalc_gslt_family.metta")
!(import! &self "../../lib/tcalc_gslt_behavior.metta")

(= (moves:page) "tests/tcalc/hidden_moves.module")
; Ask the declaration reader about hidden moves. For example, the
; equation Hold(p) = p has infinitely many written representatives.
(= (moves:theory $theory) (receipts (stage (moves:page) $theory)))
(= (moves:alone $theory) (probe (moves:theory $theory) (via) (via)))
(= (moves:every $theory 0) (some (moves:alone $theory)))
(= (moves:into $map) (probe (moves:theory "Target") (via (to (moves:theory "Target") $map)) (via)))

; A path that is found and an invariant that excludes it contradict each other.
(= (moves:path $start $goal $probe)
   (case ((gslt:probe-transform-stage $start $goal $probe LNil 60000)
          (gslt:separate-transform-stage $start $goal $probe LNil 60000))
     ((((Ok $_way) none) yes)
      (((Ok $_way) $closed) (contradiction $closed))
      (((stage-path absent) $_closed) no)
      (((stage-path pending) (closed $_keys)) no)
      (((stage-path pending) none) open)
      ($other $other))))
(= (moves:verdict $theory (path $left $right))
   (moves:path (at (moves:theory $theory) "Proc" $left) (at (moves:theory $theory) "Proc" $right) (moves:alone $theory)))
(= (moves:verdict $theory (path $left $right $map))
   (moves:path (at (moves:theory $theory) "Proc" $left) (at (moves:theory "Target") "Proc" $right) (moves:into $map)))
(= (moves:verdict $theory (alike $left $right))
   (case (gslt:compare-transform-stages (with-argument moves:every $theory)
           (at (moves:theory $theory) "Proc" $left) (at (moves:theory $theory) "Proc" $right) LNil (rounds 0 0 8000))
     (((found $probe $what $where $why) yes) ((not-yet $_) open) ($other $other))))
(= (moves:verdict $theory (holds $judgment))
   (case (gslt:compile-inferences (moves:page) $theory LNil)
     (((Compiled $rules $frames $text)
       (moves:queried (gslt:tuple-list (gslt:run-stage-goal $text (derive ($judgment)) "budget=32000"))))
      ($other $other))))
(= (moves:queried LNil) open)
(= (moves:queried (LCons $answer $rest))
   (case $answer
     (((queried $_ answered) yes) ((queried $_2 refused) no) ((queried $_3 incomplete) open) ($_4 (moves:queried $rest)))))

(= (moves:meets $expected $verdict)
   (case $expected
     ((never-yes (gslt:member $verdict (LCons no (LCons open LNil))))
      (never-no (gslt:member $verdict (LCons yes (LCons open LNil))))
      ($_ (== $expected $verdict)))))
(= (moves:wrong $theory LNil) LNil)
(= (moves:wrong $theory (LCons ($expected $question) $rest))
   (let* (($verdict (moves:verdict $theory $question)) ($more (moves:wrong $theory $rest)))
     (if (moves:meets $expected $verdict) $more (LCons (unexpected $theory $question $verdict) $more))))
(= (moves:ask $theory $questions)
   (case (moves:wrong $theory (gslt:tuple-list $questions))
     ((LNil (as-expected $theory)) ($found $found))))

!(println! (moves:ask "Left" ((yes (path ("Zero") ("One"))) (never-yes (path ("Hold" ("Zero")) ("One"))) (never-yes (alike ("Zero") ("One"))))))
!(println! (moves:ask "Plain"
  ((yes (path ("Hold" ("Zero")) ("One"))) (yes (path ("Zero") ("One"))) (never-yes (path ("One") ("Zero")))
   (yes (alike ("Hold" ("Two")) ("One"))) (never-yes (alike ("Hold" ("Zero")) ("One"))))))
!(println! (moves:ask "Any" ((yes (path ("Hold" ("Zero")) ("One"))) (no (path ("One") ("Zero"))) (yes (alike ("Zero") ("One"))))))
!(println! (moves:ask "AnyApplied" ((never-no (path ("Zero") ("One"))) (never-yes (path ("One") ("Zero"))))))
!(println! (moves:ask "Chain" ((yes (path ("Zero") ("One"))) (never-yes (path ("One") ("Zero"))) (never-yes (alike ("Zero") ("One"))))))
!(println! (moves:ask "Guarded" ((yes (path ("Hold" ("Run" ("One"))) ("One"))) (never-yes (path ("Hold" ("Zero")) ("One"))))))
!(println! (moves:ask "Inside"
  ((yes (path ("Hold" ("Zero")) ("Two"))) (no (path ("Zero") ("Two"))) (no (path ("Hold" ("Two")) ("Two")))
   (yes (alike ("Hold" ("Two")) ("One"))) (never-yes (alike ("Hold" ("Zero")) ("Hold" ("Two")))))))
!(println! (moves:ask "Below"
  ((yes (path ("Hold" ("Two")) ("One"))) (no (path ("Hold" ("One")) ("One"))) (no (path ("Two") ("One")))
   (yes (alike ("Hold" ("Two")) ("Hold" ("Zero")))) (yes (alike ("Hold" ("One")) ("One")))
   (never-yes (alike ("Hold" ("Two")) ("One"))))))
!(println! (moves:ask "Judged"
  ((yes (path ("Hold" ("Zero")) ("One"))) (no (path ("Hold" ("One")) ("One")))
   (yes (alike ("Hold" ("One")) ("One"))) (never-yes (alike ("Hold" ("Zero")) ("Hold" ("One")))))))
!(println! (moves:ask "Opens"
  ((yes (path ("Open" (y. ("Zero")) ("N")) ("Zero"))) (no (path ("Open" (y. ("Zero")) ("N")) ("One")))
   (yes (alike ("Open" (y. ("Zero")) ("N")) ("Open" (y. ("One")) ("N"))))
   (never-yes (alike ("Open" (y. ("Zero")) ("N")) ("One"))))))
!(println! (moves:ask "ExchangedNow"
  ((yes (path ("Shut" ("N") (y. ("Zero"))) ("Zero"))) (no (path ("Shut" ("N") (y. ("Zero"))) ("One"))))))
!(println! (moves:ask "Swapped"
  ((never-no (path ("Send" ("N")) ("One"))) (never-yes (path ("Send" ("N")) ("Two"))) (never-yes (alike ("Send" ("N")) ("Two"))))))
!(println! (moves:ask "Loops"
  ((yes (path ("Hold" ("Zero")) ("Hold" ("One")))) (no (path ("Hold" ("Zero")) ("Zero")))
   (yes (alike ("Hold" ("Zero")) ("Hold" ("Two")))) (never-yes (alike ("Hold" ("Zero")) ("One"))))))
!(println! (moves:ask "Named"
  ((yes (path ("Send" ("N")) ("One"))) (no (path ("Send" ("M")) ("One"))) (never-yes (alike ("Send" ("N")) ("Send" ("M")))))))
!(println! (moves:ask "Twice"
  ((no (path ("Hold" ("Zero")) ("One"))) (yes (path ("Hold" ("Hold" ("Zero"))) ("One")))
   (yes (alike ("Hold" ("Hold" ("Zero"))) ("Run" ("Zero")))) (never-yes (alike ("Hold" ("Zero")) ("Hold" ("Hold" ("Zero"))))))))
!(println! (moves:ask "Same"
  ((no (path ("Both" ("Zero") ("One")) ("One"))) (yes (path ("Both" ("Zero") ("Zero")) ("One")))
   (yes (alike ("Both" ("Zero") ("Zero")) ("Run" ("Zero")))) (never-yes (alike ("Both" ("Zero") ("One")) ("Run" ("Zero")))))))
!(println! (moves:ask "SameByEquation"
  ((yes (path ("Both" ("Hold" ("Zero")) ("Hold" ("Two"))) ("One"))) (no (path ("Both" ("Zero") ("Two")) ("One"))))))
!(println! (moves:ask "Erasing"
  ((yes (path ("Zero") ("One"))) (yes (path ("Both" ("One") ("Zero")) ("One"))) (no (path ("One") ("Zero")))
   (never-yes (alike ("Zero") ("One"))))))
!(println! (moves:ask "ErasingStep" ((yes (path ("Zero") ("One"))) (yes (path ("Zero") ("Two"))) (no (path ("One") ("Two"))))))
!(println! (moves:ask "Filled"
  ((yes (path ("Hold" ("Zero")) ("One"))) (no (path ("One") ("Zero"))) (yes (alike ("Hold" ("Zero")) ("Run" ("Zero")))))))
!(println! (moves:ask "FilledFunction" ((yes (path ("Hold" ("Zero")) ("One"))) (yes (alike ("Hold" ("Zero")) ("Run" ("Zero")))))))
!(println! (moves:ask "Chosen"
  ((yes (path ("Hold" ("Zero")) ("Send" ("N")))) (never-yes (path ("Hold" ("Zero")) ("Send" ("M"))))
   (never-yes (path ("Hold" ("Zero")) ("One"))))))
!(println! (moves:ask "Outputs"
  ((yes (path ("Hold" ("Zero")) ("One"))) (yes (path ("Both" ("Zero") ("Two")) ("One"))) (no (path ("Both" ("Zero") ("One")) ("One"))))))
!(println! (moves:ask "Asked"
  ((yes (holds "toM")) (yes (holds "toN")) (yes (holds "pathToM")) (yes (holds "runs")) (no (holds "runsToM"))
   (never-yes (holds "never")) (yes (holds "given")) (yes (holds "givenPath")) (yes (holds "toNew")))))
; A map brings the source into Target, where Zero moves to One.
(= (moves:image $name $text) (interpret (sorts) (operators ($name $text)) (judgments)))
!(println! (moves:ask "Words"
  ((yes (path ("Open" (y. ("Zero")) ("N")) ("One") (moves:image "Open" "?p[n]")))
   (no (path ("Open" (y. ("Two")) ("N")) ("One") (moves:image "Open" "?p[n]")))
   (no (path ("Open" (y. ("Zero")) ("N")) ("One") (moves:image "Open" "\"Hold\"(?p[n])")))
   (yes (path ("Hold" ("Zero")) ("One") (moves:image "Hold" "p")))
   (no (path ("Hold" ("Two")) ("One") (moves:image "Hold" "p"))))))
!(println! (moves:ask "Through"
  ((yes (path ("Open" (y. ("Zero")) ("N")) ("One"))) (never-yes (path ("Open" (y. ("Two")) ("N")) ("One"))))))
