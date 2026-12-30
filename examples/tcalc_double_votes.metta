; Run from the repository root with ./cetta --lang petta examples/tcalc_double_votes.metta
; Double-vote detection by value (x /= y): the same block written in two ways
; must not count as two votes.
; - ValueDoubleVote refuses Slash (and proves Clear + modal safety) on reordered
;   bags, duplicated sets, unit-padded sums, and alpha-renamed scripts, while
;   catching genuinely distinct blocks.
; - Wrong variants: UnguardedSlash fails modal safety, ordered VecBlock falsely
;   slashes reordered transactions, and a non-injective map merging PayBob into
;   PayAlice is refused by the theory-map checker.
!(import! &self "../lib/tcalc_gslt_modal.metta")
!(import! &self (library lang))
!(lang:use dv "examples/DoubleVotes.module" "ValueDoubleVote")

(= (dv:mod) "examples/DoubleVotes.module")

(= (dv:step $prog $from $to)
   (case (gslt:run-stage-goal $prog (prove "Audit" $from ~> $to) "budget=30000")
     ((($witness (proof proved $_))
       (case (gslt:run-stage-goal $prog (check-proof (prove "Audit" $from ~> $to $witness)) "budget=30000")
         ((((proof $verdict $_2)) (proved $verdict))
          ($other $other))))
      (((proof $verdict $_)) $verdict)
      ($other $other))))

(= (dv:no-slash-modal $theory $state $slash)
   (let* (($pt (at (stage (dv:mod) $theory) "Audit" $state))
          ($obs (gslt:observe-transform-modal declared $pt (box (not (is (point "Audit" $slash)))) LNil 30000)))
     (gslt:check-transform-modal declared $pt (box (not (is (point "Audit" $slash)))) $obs LNil 30000)))

!(let* (((Compiled $r1 $f1 $good) (gslt:compile-inferences (dv:mod) "ValueDoubleVote" LNil))
        ((Compiled $r2 $f2 $bad)  (gslt:compile-inferences (dv:mod) "UnguardedSlash" LNil))
        ($slash (lang:parse dv "slash alice"))
        ($clear (lang:parse dv "clear alice"))
        ($same-bag (lang:parse dv "audit alice votes block{ pay-alice, pay-bob } and block{ pay-bob, pay-alice }"))
        ($diff-bag (lang:parse dv "audit alice votes block{ pay-alice, pay-bob } and block{ pay-alice, pay-carol }"))
        ($same-set (lang:parse dv "audit alice votes setblock{ pay-alice, pay-alice } and setblock{ pay-alice }"))
        ($same-unit (lang:parse dv "audit alice votes single((pay-alice + noop)) and single(pay-alice)"))
        ($same-alpha (lang:parse dv "audit alice votes script x . single(x) and script y . single(y)"))
        ($wrong-vec (lang:parse dv "audit alice votes listblock[pay-alice, pay-bob] and listblock[pay-bob, pay-alice]"))
        ($s0 (stage-at 0 (stage (dv:mod) "ValueDoubleVote")))
        ($s1 (stage-at 1 (stage (dv:mod) "ValueDoubleVote")))
        ($bad-cone (diagram (stages $s0 $s1)
                     (arrows (arrow $s0 (to $s1 (interpret (sorts) (operators ("PayBob" "\"PayAlice\"()")) (judgments)))))
                     (cone $s1 (routes (word 0) (word)))))
        ($bad-map (gslt:check-transform-cone $bad-cone LNil 30000)))
   (double-votes
     (same-bag   (slash (dv:step $good $same-bag $slash))   (clear (dv:step $good $same-bag $clear)))
     (diff-bag   (slash (dv:step $good $diff-bag $slash))   (clear (dv:step $good $diff-bag $clear)))
     (same-set   (slash (dv:step $good $same-set $slash))   (clear (dv:step $good $same-set $clear)))
     (same-unit  (slash (dv:step $good $same-unit $slash))  (clear (dv:step $good $same-unit $clear)))
     (same-alpha (slash (dv:step $good $same-alpha $slash)) (clear (dv:step $good $same-alpha $clear)))
     (modal-no-slash-good (dv:no-slash-modal "ValueDoubleVote" $same-bag $slash))
     (wrong-unguarded-slash (dv:step $bad $same-bag $slash))
     (wrong-modal-no-slash-bad (dv:no-slash-modal "UnguardedSlash" $same-bag $slash))
     (wrong-ordered-vec-slash (dv:step $good $wrong-vec $slash))
     (wrong-merging-map $bad-map)))
