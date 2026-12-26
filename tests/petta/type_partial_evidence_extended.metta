; Needs --profile extended: space-set-match-backend!, with-space-snapshot and add-atoms of a collapsed get-atoms are offered there only, and plain PeTTa reads them as data.
; Every copy of a typed partial value that a space holds keeps the type
; evidence it was given across a change of the space's match backend, a
; snapshot of the space and a transfer of the space's atoms into another
; (P-TYPE-8).
;
; Positive: made while (: part-mark A) stands, which is removed before the
; completion, the copy completes with part-witness: 9.  Negative: made
; before (: part-late A) exists, which is added before the completion, the
; copy's completion is refused.
(: part-mark A)
(: part-witness A)
(: part-evidence-three (-> $t $t Number Number))
(= (part-evidence-three $x $y $n) 9)
(= (part-erase) (remove-atom &self (: part-mark A)))
(= (part-restore) (add-atom &self (: part-mark A)))
(= (part-add-late) (add-atom &self (: part-late A)))
(= (part-retire-late) (remove-atom &self (: part-late A)))
(= (part-store $s)
   (let $p (part-evidence-three part-mark)
     (let $q (part-evidence-three part-late)
       (let $_ (add-atom $s (held-mark $p)) (add-atom $s (held-late $q))))))

; Stored, then the backend changes; changed there and back; changed, then
; stored.
!(bind! &switched (new-space))
!(part-store &switched)
!(space-set-match-backend! &switched native-candidate-exact)
!(bind! &returned (new-space))
!(part-store &returned)
!(space-set-match-backend! &returned native-candidate-exact)
!(space-set-match-backend! &returned native)
!(bind! &switched-first (new-space))
!(space-set-match-backend! &switched-first native-candidate-exact)
!(part-store &switched-first)

; Another space's atoms added in one transfer, and snapshots.
!(bind! &source (new-space))
!(part-store &source)
!(bind! &transferred (new-space))
!(add-atoms &transferred (collapse (get-atoms &source)))

; A set with thousands of facts of the same head holds a fact once, with the
; evidence it came with first.
(= (part-fill $s $i $n)
   (if (== $i $n) done (let $_ (add-atom $s (held $i (some $i))) (part-fill $s (+ $i 1) $n))))
!(bind! &once (new-space set))
!(part-fill &once 0 5000)
!(let $p (part-evidence-three part-mark) (add-atom &once (held mark (some $p))))
!(let $p (part-evidence-three part-mark) (add-atom &once (held mark (some $p))))
!(let $p (part-evidence-three part-late) (add-atom &once (held late (some $p))))

!(part-erase)
!(part-add-late)
!(Once (collapse (match &once (held mark (some $p)) ($p part-witness 0))) (collapse (match &once (held late (some $p)) ($p part-witness 0))) (size-atom (collapse (get-atoms &once))))
!(Switched (collapse (match &switched (held-mark $p) ($p part-witness 0))) (collapse (match &switched (held-late $p) ($p part-witness 0))))
!(Returned (collapse (match &returned (held-mark $p) ($p part-witness 0))) (collapse (match &returned (held-late $p) ($p part-witness 0))))
!(Switched-first (collapse (match &switched-first (held-mark $p) ($p part-witness 0))) (collapse (match &switched-first (held-late $p) ($p part-witness 0))))
!(Transferred (collapse (match &transferred (held-mark $p) ($p part-witness 0))) (collapse (match &transferred (held-late $p) ($p part-witness 0))))
!(Snapshot (with-space-snapshot $v &source ((collapse (match $v (held-mark $p) ($p part-witness 0))) (collapse (match $v (held-late $p) ($p part-witness 0))))))
; No observation sees the evidence.
!(Printed (collapse (match &transferred (held-mark $p) $p)) (with-space-snapshot $v &source (collapse (match $v (held-mark $p) $p))))
!(Equal (let $a (match &switched (held-mark $p) $p) (let $b (part-evidence-three part-mark) (== $a $b))))
!(part-restore)
!(part-retire-late)
