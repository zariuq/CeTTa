; Needs --profile extended and a bridge build: space-set-match-backend! is offered under the extended profile only, and its pathmap backend in a build with the bridge only.
; Every copy of a typed partial value that a space holds keeps the type
; evidence it was given when the space's atoms live in the pathmap backend:
; stored before the backend changes, stored after, stored in one batch, and
; read back after the backend changes again (P-TYPE-8).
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

!(bind! &before (new-space))
!(part-store &before)
!(space-set-match-backend! &before pathmap)
!(bind! &after (new-space))
!(space-set-match-backend! &after pathmap)
!(part-store &after)
!(bind! &batch (new-space))
!(space-set-match-backend! &batch pathmap)
!(let $p (part-evidence-three part-mark) (add-atoms &batch ((held-mark $p) (held-other 1))))
!(let $p (part-evidence-three part-late) (add-atoms &batch ((held-late $p) (held-other 2))))
!(bind! &back (new-space))
!(space-set-match-backend! &back pathmap)
!(part-store &back)
!(space-set-match-backend! &back native)

!(part-erase)
!(part-add-late)
!(Before (collapse (match &before (held-mark $p) ($p part-witness 0))) (collapse (match &before (held-late $p) ($p part-witness 0))))
!(After (collapse (match &after (held-mark $p) ($p part-witness 0))) (collapse (match &after (held-late $p) ($p part-witness 0))))
!(Batch (collapse (match &batch (held-mark $p) ($p part-witness 0))) (collapse (match &batch (held-late $p) ($p part-witness 0))))
!(Back (collapse (match &back (held-mark $p) ($p part-witness 0))) (collapse (match &back (held-late $p) ($p part-witness 0))))
!(Listed (collapse (let $all (collapse (get-atoms &after)) (let $q (car-atom $all) (let (held-mark $p) $q ($p part-witness 0))))))
!(Collected (collapse (let $ps (collapse (match &batch (held-mark $p) $p)) (let $q (car-atom $ps) ($q part-witness 0)))))
; No observation sees the evidence.
!(Printed (collapse (match &after (held-mark $p) $p)))
!(Equal (let $a (match &batch (held-mark $p) $p) (let $b (part-evidence-three part-mark) (== $a $b))))
!(part-restore)
!(part-retire-late)
