; Run from the repository root with ./cetta --lang petta examples/tcalc_secrets.metta
; Secret key protection: can an attacker ever learn the key?
; - SafeProtocol: honest decryption + freshness-guarded scope closure succeeds,
;   freshness blocks closing a scope while k still occurs, and neither the key
;   (compromised) nor the encrypted payload ({ exposed secret }) is reachable.
; - LeakyProtocol (wrong variant): BuggyRelay leaks the key to the message bag,
;   letting the attacker learn k and decrypt secret; replaying the attack witness
;   against SafeProtocol is refused.
!(import! &self "../lib/tcalc_gslt_modal.metta")
!(import! &self (library lang))
!(lang:use sec "examples/Secrets.module" "SafeProtocol")

(= (s:mod) "examples/Secrets.module")
(= (s:start) (lang:parse sec "new k . { recv-with k, enc secret under k, attacker-knows pub }"))
(= (s:locked) (lang:parse sec "new k . { enc secret under k }"))
(= (s:delivered) (lang:parse sec "{ delivered secret, attacker-knows pub }"))
(= (s:stolen) (lang:parse sec "{ exposed secret }"))
(= (s:compromised) (lang:parse sec "compromised"))

(= (s:check-path $prog $from $to $witness)
   (case (gslt:run-stage-goal $prog (check-proof (prove "Net" $from ~>* $to $witness)) "budget=100000")
     ((((proof $verdict $_)) $verdict)
      ($other $other))))

(= (s:prove-path $prog $from $to $budget)
   (case (gslt:run-stage-goal $prog (prove "Net" $from ~>* $to) $budget)
     ((($witness (proof proved $_)) (proved (s:check-path $prog $from $to $witness) $witness))
      (((proof $verdict $_)) $verdict)
      ($other $other))))

(= (s:has-compromised $rows)
   (case $rows
     ((LNil False)
      ((LCons (reached (prove "Net" $_ ~>* ("Compromised") $_2)) $rest) True)
      ((LCons $_ $rest) (s:has-compromised $rest)))))

!(let* (((Compiled $r1 $f1 $safe) (gslt:compile-inferences (s:mod) "SafeProtocol" LNil))
        ((Compiled $r2 $f2 $leaky) (gslt:compile-inferences (s:mod) "LeakyProtocol" LNil))
        ((proved $deliver-check $_dw) (s:prove-path $safe (s:start) (s:delivered) "budget=200000"))
        ($safe-stage (stage (s:mod) "SafeProtocol"))
        ($locked-obs (gslt:observe-transform-modal declared (at $safe-stage "Net" (s:locked)) (box bot) LNil 30000))
        ($locked-check (gslt:check-transform-modal declared (at $safe-stage "Net" (s:locked)) (box bot) $locked-obs LNil 30000))
        ($safe-key-leak (s:prove-path $safe (s:start) (s:compromised) "budget=200000"))
        ($safe-payload-leak (s:prove-path $safe (s:start) (s:stolen) "budget=200000"))
        ($reach-rev (gslt:reverse (gslt:tuple-list (gslt:run-stage-goal $safe (reachable "Net" (s:start)) "budget=200000"))))
        ($reach-status (case $reach-rev (((LCons (reachable $st $_) $_2) $st) ($o $o))))
        ($reach-leak (case $reach-rev (((LCons $_ $rows) (s:has-compromised $rows)) ($o $o))))
        ((proved $leaky-key-check $leak-witness) (s:prove-path $leaky (s:start) (s:compromised) "budget=200000"))
        ((proved $leaky-payload-check $_pw) (s:prove-path $leaky (s:start) (s:stolen) "budget=200000"))
        ($replay-in-safe (s:check-path $safe (s:start) (s:compromised) $leak-witness)))
   (secrets
     (start (lang:repr sec (s:start)))
     (safe-deliver (proved $deliver-check))
     (safe-freshness-blocks-close $locked-check)
     (safe-key-leak $safe-key-leak)
     (safe-payload-leak $safe-payload-leak)
     (safe-reachable ($reach-status (has-compromised $reach-leak)))
     (wrong-leaky-key-compromise (proved $leaky-key-check))
     (wrong-leaky-payload-stolen (proved $leaky-payload-check))
     (wrong-attack-in-safe $replay-in-safe)))
