; Run from the repository root with ./cetta --lang petta examples/tcalc_voting.metta
; Concurrent voting over a bag of messages: can two honest voters ever accept
; conflicting blocks?
; - HonestVoting (2-of-3 quorum): liveness succeeds, conflict is exhaustively
;   unreachable, and post-quorum modal safety holds.
; - WeakQuorum (wrong variant, 1-of-3 quorum): conflict is reachable, and its
;   proof witness is refused when replayed against HonestVoting.
!(import! &self "../lib/tcalc_gslt_modal.metta")
!(import! &self (library lang))
!(lang:use vote "examples/Voting.module" "HonestVoting")

(= (v:mod) "examples/Voting.module")
(= (v:start) (lang:parse vote "{ ballot alice, ballot bob, ballot carol, pending alice, pending bob }"))
(= (v:agreed) (lang:parse vote "{ alice accepts red, bob accepts red, vote alice for red, vote bob for red, ballot carol }"))
(= (v:after-quorum) (lang:parse vote "{ alice accepts red, vote alice for red, vote bob for red, ballot carol, pending bob }"))
(= (v:conflict) (lang:parse vote "{ conflict }"))

(= (v:check-path $prog $from $to $witness)
   (case (gslt:run-stage-goal $prog (check-proof (prove "Net" $from ~>* $to $witness)) "budget=100000")
     ((((proof $verdict $_)) $verdict)
      ($other $other))))

(= (v:prove-path $prog $from $to $budget)
   (case (gslt:run-stage-goal $prog (prove "Net" $from ~>* $to) $budget)
     ((($witness (proof proved $_)) (proved (v:check-path $prog $from $to $witness) $witness))
      (((proof $verdict $_)) $verdict)
      ($other $other))))

(= (v:has-conflict $rows)
   (case $rows
     ((LNil False)
      ((LCons (reached (prove "Net" $_ ~>* ("Pool" ("Conflict")) $_2)) $rest) True)
      ((LCons $_ $rest) (v:has-conflict $rest)))))

!(let* (((Compiled $r1 $f1 $honest) (gslt:compile-inferences (v:mod) "HonestVoting" LNil))
        ((Compiled $r2 $f2 $weak) (gslt:compile-inferences (v:mod) "WeakQuorum" LNil))
        ((proved $agree-check $_aw) (v:prove-path $honest (v:start) (v:agreed) "budget=200000"))
        ($honest-conflict (v:prove-path $honest (v:start) (v:conflict) "budget=300000"))
        ($reach-rev (gslt:reverse (gslt:tuple-list (gslt:run-stage-goal $honest (reachable "Net" (v:start)) "budget=300000"))))
        ($reach-status (case $reach-rev (((LCons (reachable $st $_) $_2) $st) ($o $o))))
        ($reach-conflict (case $reach-rev (((LCons $_ $rows) (v:has-conflict $rows)) ($o $o))))
        ($h-stage (stage (v:mod) "HonestVoting"))
        ($conflict-pt (v:conflict))
        ($modal-obs (gslt:observe-transform-modal declared (at $h-stage "Net" (v:after-quorum))
                      (box (not (is (point "Net" $conflict-pt)))) LNil 40000))
        ($modal-check (gslt:check-transform-modal declared (at $h-stage "Net" (v:after-quorum))
                        (box (not (is (point "Net" $conflict-pt)))) $modal-obs LNil 40000))
        ((proved $weak-check $weak-witness) (v:prove-path $weak (v:start) (v:conflict) "budget=200000"))
        ($replay-in-honest (v:check-path $honest (v:start) (v:conflict) $weak-witness)))
   (voting
     (start (lang:repr vote (v:start)))
     (honest-liveness (proved $agree-check))
     (honest-conflict $honest-conflict)
     (honest-reachable ($reach-status (has-conflict $reach-conflict)))
     (honest-post-quorum-modal $modal-check)
     (wrong-weak-quorum-conflict (proved $weak-check))
     (wrong-witness-in-honest $replay-in-honest)))
