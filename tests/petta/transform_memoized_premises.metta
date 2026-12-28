; A memoized or tabled function keeps the answer it has given, whatever a
; space, a location or a named state holds by now. So a premise that asks it
; has the same answer again, and a rule that rests on it fires again.
!(import! &self (library lib_transform))
!(import! &self (library lib_memo))
!(import! &self (library lib_tabling))
(= (sorted $s) (msort (collapse (get-atoms $s))))

; A space that the first firing fills
!(bind! &filled (new-space))
!(bind! &jobs1 (new-space))
!(add-atoms &jobs1 ((job 1) (job 2)))
(= (count-filled $k) (+ $k (length (collapse (match &filled (a $y) $y)))))
!(memoize count-filled)
!(println! (space-first (count-filled 0)))
!(println! (space (msort (collapse (transform &jobs1 (, (let $k (count-filled 0)) (take (job $j)))
  (progn (add-atom &filled (a 1)) (was $k $j (length (collapse (match &filled (a $y) $y)))))))) (sorted &jobs1)))

; A name that the first firing gives a space
!(bind! &jobs2 (new-space))
!(add-atoms &jobs2 ((job 1) (job 2)))
(= (count-named $k) (+ $k (length (collapse (match &unnamed_yet (a $y) $y)))))
!(memoize count-named)
!(println! (location-first (count-named 0)))
!(println! (location (msort (collapse (transform &jobs2 (, (let $k (count-named 0)) (take (job $j)))
  (progn (add-atom &unnamed_yet (a 1)) (was $k $j (length (collapse (match &unnamed_yet (a $y) $y)))))))) (sorted &jobs2)))

; A named state, changed by the first firing or before the rule
!(change-state! level 10)
!(bind! &jobs3 (new-space))
!(add-atoms &jobs3 ((job 1) (job 2)))
(= (level-and $k) (+ $k (get-state level)))
!(memoize level-and)
!(println! (state-first (level-and 0)))
!(println! (state (msort (collapse (transform &jobs3 (, (let $k (level-and 0)) (take (job $j)))
  (progn (change-state! level 99) (was $k $j (get-state level)))))) (sorted &jobs3)))
!(println! (state-later (level-and 0) (get-state level)))

; A tabled function
!(bind! &tabled_space (new-space))
!(bind! &jobs4 (new-space))
!(add-atoms &jobs4 ((job 1) (job 2)))
(= (count-tabled $k) (+ $k (length (collapse (match &tabled_space (a $y) $y)))))
!(tabled (count-tabled $k))
!(println! (table-first (count-tabled 0)))
!(println! (table (msort (collapse (transform &jobs4 (, (let $k (count-tabled 0)) (take (job $j)))
  (progn (add-atom &tabled_space (a 1)) (was $k $j (length (collapse (match &tabled_space (a $y) $y)))))))) (sorted &jobs4)))

; The same function without a memory: the first firing changes its answer
!(bind! &jobs5 (new-space))
!(add-atoms &jobs5 ((job 1) (job 2)))
!(bind! &plain (new-space))
(= (count-plain $k) (+ $k (length (collapse (match &plain (a $y) $y)))))
!(println! (plain (msort (collapse (transform &jobs5 (, (let $k (count-plain 0)) (take (job $j)))
  (progn (add-atom &plain (a 1)) (was $k $j))))) (sorted &jobs5)))

; Own rewrite before a memoized call on the same path: publishing the step's
; own rewrite must not invalidate a later firing sharing that premise, and the
; rewrite and memo body must each happen once.
!(bind! &own_eq1 (new-space))
!(bind! &own_t1 (new-space))
!(add-atoms &own_t1 ((item 1) (item 2)))
!(bind! &own_r1 (new-space))
!(change-state! own_base1 10)
!(change-state! own_ticks1 0)
(= (own-memo1 $k)
   (let $_ (change-state! own_ticks1 (+ (get-state own_ticks1) 1))
     (+ $k (get-state own_base1))))
!(memoize own-memo1)
!(println! (own-before
  (msort (collapse (transform &own_r1
    (, (let $v0 (let $_ (add-atom &own_eq1 (= (own-added1) 1)) (own-memo1 2)))
       (let $v1 (match &own_t1 (item $x) $x)))
    (own1 $v0 $v1))))
  (length (collapse (get-atoms &own_eq1)))
  (get-state own_ticks1)))

; Pre-warmed memoized call before an own rewrite on the same path: both firings
; stand across step publication, with no double rewrite or recomputation.
!(bind! &own_eq2 (new-space))
!(bind! &own_t2 (new-space))
!(add-atoms &own_t2 ((item 1) (item 2)))
!(bind! &own_r2 (new-space))
!(change-state! own_base2 20)
!(change-state! own_ticks2 0)
(= (own-memo2 $k)
   (let $_ (change-state! own_ticks2 (+ (get-state own_ticks2) 1))
     (+ $k (get-state own_base2))))
!(memoize own-memo2)
!(println! (own-after-warm (own-memo2 3)))
!(println! (own-after
  (msort (collapse (transform &own_r2
    (, (let $v0 (let $m (own-memo2 3)
                  (let $_ (add-atom &own_eq2 (= (own-added2) 1)) $m)))
       (let $v1 (match &own_t2 (item $x) $x)))
    (own2 $v0 $v1))))
  (length (collapse (get-atoms &own_eq2)))
  (get-state own_ticks2)))

; Negative control: an unrelated sibling branch writes a rewrite after a shared
; memoized premise that already acted. Firing the first sibling publishes that
; rewrite and must invalidate the second sibling, with no double effects.
!(bind! &sib_eq1 (new-space))
!(bind! &sib_r1 (new-space))
!(change-state! sib_base1 30)
!(change-state! sib_ticks1 0)
!(change-state! sib_act1 0)
(= (sib-memo1 $k)
   (let $_ (change-state! sib_ticks1 (+ (get-state sib_ticks1) 1))
     (+ $k (get-state sib_base1))))
!(memoize sib-memo1)
!(println! (sib-acted-warm (sib-memo1 1)))
!(println! (sib-acted
  (msort (collapse (transform &sib_r1
    (, (let $v0 (let $_ (change-state! sib_act1 (+ (get-state sib_act1) 1))
                  (sib-memo1 1)))
       (let $v1 (superpose (
                  (let $_2 (add-atom &sib_eq1 (= (sib-added1) 1)) first)
                  second))))
    (sib1 $v0 $v1))))
  (length (collapse (get-atoms &sib_eq1)))
  (get-state sib_act1)
  (get-state sib_ticks1)))

; Negative control: a first firing's template writes a rewrite; a second firing
; sharing an acted memoized premise must not fire, leaving its job untouched.
!(bind! &sib_eq2 (new-space))
!(bind! &sib_jobs2 (new-space))
!(add-atoms &sib_jobs2 ((job 1) (job 2)))
!(change-state! sib_base2 40)
!(change-state! sib_ticks2 0)
!(change-state! sib_act2 0)
(= (sib-memo2 $k)
   (let $_ (change-state! sib_ticks2 (+ (get-state sib_ticks2) 1))
     (+ $k (get-state sib_base2))))
!(memoize sib-memo2)
!(println! (sib-body-warm (sib-memo2 1)))
!(println! (sib-body
  (msort (collapse (transform &sib_jobs2
    (, (let $v0 (let $_ (change-state! sib_act2 (+ (get-state sib_act2) 1))
                  (sib-memo2 1)))
       (take (job $j)))
    (progn (add-atom &sib_eq2 (= (sib-body-added) 1)) (sib2 $v0 $j)))))
  (sorted &sib_jobs2)
  (length (collapse (get-atoms &sib_eq2)))
  (get-state sib_act2)
  (get-state sib_ticks2)))

; Negative control: an unrelated sibling writes a rewrite after a pure
; pre-warmed memoized premise whose underlying state changed; the published
; rewrite invalidates the shared cache (later calls see 100) and stops the
; second sibling from firing on the stale 51.
!(bind! &sib_eq3 (new-space))
!(bind! &sib_r3 (new-space))
!(change-state! sib_base3 50)
(= (sib-memo3 $k) (+ $k (get-state sib_base3)))
!(memoize sib-memo3)
!(println! (sib-pure-warm (sib-memo3 1)))
!(change-state! sib_base3 99)
!(println! (sib-pure
  (msort (collapse (transform &sib_r3
    (, (let $v0 (sib-memo3 1))
       (let $v1 (superpose (
                  (let $_ (add-atom &sib_eq3 (= (sib-added3) 1)) first)
                  second))))
    (sib3 $v0 $v1))))
  (length (collapse (get-atoms &sib_eq3)))
  (sib-memo3 1)))

; Negative control: an unrelated later sibling writes a rewrite after an
; earlier sibling shared the same acted memoized premise, and before a third
; sibling. Only the writing sibling may fire; both non-writing siblings must
; stay invalidated across publication, with no double effects.
!(bind! &sib_eq4 (new-space))
!(bind! &sib_r4 (new-space))
!(change-state! sib_base4 60)
!(change-state! sib_ticks4 0)
!(change-state! sib_act4 0)
(= (sib-memo4 $k)
   (let $_ (change-state! sib_ticks4 (+ (get-state sib_ticks4) 1))
     (+ $k (get-state sib_base4))))
!(memoize sib-memo4)
!(println! (sib-later-warm (sib-memo4 1)))
!(println! (sib-later
  (msort (collapse (transform &sib_r4
    (, (let $v0 (let $_ (change-state! sib_act4 (+ (get-state sib_act4) 1))
                  (sib-memo4 1)))
       (let $v1 (superpose (
                  first
                  (let $_2 (add-atom &sib_eq4 (= (sib-late-added) 1)) second)
                  third))))
    (sib4 $v0 $v1))))
  (length (collapse (get-atoms &sib_eq4)))
  (get-state sib_act4)
  (get-state sib_ticks4)))

; Negative control: an earlier sibling writes its own rewrite and calls a
; memoized function, then an unrelated later sibling writes another rewrite and
; calls a second memoized function. The later sibling's rewrite must invalidate
; the earlier sibling's memoized premise across publication; only the later
; sibling may fire, with each rewrite and memo body executed once.
!(bind! &sib_eq5 (new-space))
!(bind! &sib_r5 (new-space))
!(change-state! sib_ticks5a 0)
!(change-state! sib_ticks5b 0)
(= (sib-memo5a $k)
   (let $_ (change-state! sib_ticks5a (+ (get-state sib_ticks5a) 1))
     (+ $k 70)))
(= (sib-memo5b $k)
   (let $_ (change-state! sib_ticks5b (+ (get-state sib_ticks5b) 1))
     (+ $k 80)))
!(memoize sib-memo5a)
!(memoize sib-memo5b)
!(println! (sib-rewrite-order
  (msort (collapse (transform &sib_r5
    (let $v (superpose (
              (let $_1 (add-atom &sib_eq5 (= (sib-ord1) 1)) (pair first (sib-memo5a 1)))
              (let $_2 (add-atom &sib_eq5 (= (sib-ord2) 2)) (pair second (sib-memo5b 2))))))
    (sib5 $v))))
  (length (collapse (get-atoms &sib_eq5)))
  (get-state sib_ticks5a)
  (get-state sib_ticks5b)))

; Retry with &self rewrite (state-backed pre-warmed memo): copying &self on
; retry must keep the still-valid pre-warmed answer without double effects or
; recomputation; after real publication, the memo invalidates and returns 100.
!(bind! &retry_r1 (new-space))
!(change-state! retry_base1 10)
!(change-state! retry_ticks1 0)
!(change-state! retry_act1 0)
(= (retry-memo1 $k)
   (let $_ (change-state! retry_ticks1 (+ (get-state retry_ticks1) 1))
     (+ $k (get-state retry_base1))))
!(memoize retry-memo1)
!(println! (retry-self-state-warm (retry-memo1 1)))
!(change-state! retry_base1 99)
!(println! (retry-self-state
  (msort (collapse (transform &retry_r1
    (let $v (let $_a (change-state! retry_act1 (+ (get-state retry_act1) 1))
              (let $m (retry-memo1 1)
                (let $_w (add-atom &self (= (retry-self-added1) 1)) $m))))
    (got $v))))
  (collapse (retry-self-added1))
  (get-state retry_act1)
  (get-state retry_ticks1)))
!(println! (retry-self-state-after (retry-memo1 1) (get-state retry_ticks1)))

; Retry with &self rewrite (space-backed pre-warmed memo): copying &self on
; retry must keep the still-valid pre-warmed answer (1) with no double effects
; or recomputation; after real publication, the memo invalidates and returns 2.
!(bind! &retry_d2 (new-space))
!(add-atom &retry_d2 (v 10))
!(bind! &retry_r2 (new-space))
!(change-state! retry_ticks2 0)
!(change-state! retry_act2 0)
(= (retry-memo2 $k)
   (let $_ (change-state! retry_ticks2 (+ (get-state retry_ticks2) 1))
     (+ $k (length (collapse (match &retry_d2 (v $y) $y))))))
!(memoize retry-memo2)
!(println! (retry-self-space-warm (retry-memo2 0)))
!(add-atom &retry_d2 (v 20))
!(println! (retry-self-space
  (msort (collapse (transform &retry_r2
    (let $v (let $_a (change-state! retry_act2 (+ (get-state retry_act2) 1))
              (let $m (retry-memo2 0)
                (let $_w (add-atom &self (= (retry-self-added2) 1)) $m))))
    (got $v))))
  (collapse (retry-self-added2))
  (get-state retry_act2)
  (get-state retry_ticks2)))
!(println! (retry-self-space-after (retry-memo2 0) (get-state retry_ticks2)))

; Aborted-step retry without &self writes: two mutually invalidating siblings
; write rewrites to a separate space; an aborted attempt must not wipe the
; shared memo cache before retry (premise still sees 71 with 1 act and 1 tick),
; while after real publication the memo invalidates and returns 1000.
!(bind! &retry_eq3 (new-space))
!(bind! &retry_r3 (new-space))
!(change-state! retry_base3 70)
!(change-state! retry_ticks3 0)
!(change-state! retry_act3 0)
!(change-state! retry_seen3 0)
(= (retry-memo3 $k)
   (let $_ (change-state! retry_ticks3 (+ (get-state retry_ticks3) 1))
     (+ $k (get-state retry_base3))))
!(memoize retry-memo3)
!(println! (retry-aborted-warm (retry-memo3 1)))
!(change-state! retry_base3 999)
!(println! (retry-aborted
  (msort (collapse (transform &retry_r3
    (, (let $v0 (let $_a (change-state! retry_act3 (+ (get-state retry_act3) 1))
                  (let $m (retry-memo3 1)
                    (let $_s (change-state! retry_seen3 $m) $m))))
       (let $v1 (superpose (
                  (let $_1 (add-atom &retry_eq3 (= (retry-ab1) 1)) first)
                  (let $_2 (add-atom &retry_eq3 (= (retry-ab2) 2)) second)))))
    (ab $v0 $v1))))
  (length (collapse (get-atoms &retry_eq3)))
  (get-state retry_act3)
  (get-state retry_ticks3)
  (get-state retry_seen3)))
!(println! (retry-aborted-after (retry-memo3 1) (get-state retry_ticks3)))
