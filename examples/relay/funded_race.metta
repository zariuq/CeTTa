; A funded race: unlock costs 1, burn costs 5, purse starts at 2, and a
; neighbour can lend 3. What may happen and what must not happen depend on
; the allowed environment, and every claim is backed by an independently
; replayable certificate.
!(import! &self funded)

(= (start) (funded:race-start 2))
(= (solo) (funded:race-solo 1 5))
(= (lending) (funded:race-with-lender 1 5 3 1))
; A cautious neighbour lends 3 only after unlock has already happened.
(= (after-unlock)
   (funded:race-guarded-lender 1 5 3 1
     (fn s (fn act (fn next (if (== act lend) ((funded:is-unlocked) s) True))))))

; 1. Solo environment (purse 2; unlock 1, burn 5):
;    unlock is reachable (Trace), burn is impossible (Closed region).
!(bind! &solo-unlock (funded:observe (solo) (start) (funded:is-unlocked) 20))
!(funded:check (solo) (start) (funded:is-unlocked) &solo-unlock)
!(bind! &solo-safe (funded:observe (solo) (start) (funded:is-burned) 20))
!(funded:kind &solo-safe)
!(funded:check (solo) (start) (funded:is-burned) &solo-safe)
!(funded:check-within (solo) (start) (funded:is-burned) 4 &solo-safe)

; 2. Lending environment (neighbour can lend 3 once):
;    burn cannot happen in 1 step (Within 1), but CAN happen in 2 steps
;    (lend -> burn). Spending 1 on unlock first leaves 1 + 3 = 4 < 5.
!(bind! &lend-depth1 (funded:observe-within (lending) (start) (funded:is-burned) 1 20))
!(funded:check-within (lending) (start) (funded:is-burned) 1 &lend-depth1)
!(bind! &lend-burn (funded:observe (lending) (start) (funded:is-burned) 20))
!(funded:check (lending) (start) (funded:is-burned) &lend-burn)
!(funded:check-within (lending) (start) (funded:is-burned) 2 &lend-burn)
; If the neighbour only lends after unlock, burn is impossible again.
!(bind! &guarded-safe (funded:observe (after-unlock) (start) (funded:is-burned) 20))
!(funded:check (after-unlock) (start) (funded:is-burned) &guarded-safe)

; 3. Growth (solo -> lending):
;    - The positive unlock witness is REUSABLE unchanged in the larger env.
;    - The old solo absence certificate becomes STALE (lend escapes the region).
!(funded:check (lending) (start) (funded:is-unlocked) &solo-unlock)
!(funded:check (lending) (start) (funded:is-burned) &solo-safe)

; 4. Withdrawal (lending -> solo via funded:without-act):
;    - The lending burn witness is REFUTED when lend is withdrawn.
;    - The guarded-lender absence certificate SURVIVES withdrawal to solo.
(= (withdrawn) (funded:without-act (lending) lend))
!(funded:check (withdrawn) (start) (funded:is-burned) &lend-burn)
!(funded:check (withdrawn) (start) (funded:is-burned) &guarded-safe)

; 5. Budget pause is NEVER mistaken for absence (Undecided), and resumes cleanly.
!(bind! &paused (funded:observe (lending) (start) (funded:is-burned) 1))
!(funded:kind &paused)
!(funded:check (lending) (start) (funded:is-burned) &paused)
!(bind! &resumed (funded:resume (lending) (start) (funded:is-burned) &paused 10))
!(funded:check (lending) (start) (funded:is-burned) &resumed)
