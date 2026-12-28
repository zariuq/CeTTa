; Every copy of a typed partial value that a space holds keeps the type
; evidence it was given, however the copy came there: atoms added in one
; batch (add-atoms of a written list, of a list bound by let, of map-atom's
; results), a space copied whole (the import that writes &self, a
; transaction), and a module's own atoms, copied by import! or read through
; import-as!.  A completion of a copy read back answers as the partial's
; written call does (P-TYPE-8).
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

; One batch: a written list, a list bound by let, map-atom's results.
!(bind! &batch (new-space))
!(let $p (part-evidence-three part-mark) (add-atoms &batch ((batch-mark $p) (batch-other 1))))
!(let $p (part-evidence-three part-late) (add-atoms &batch ((batch-late $p) (batch-other 2))))
!(bind! &bound (new-space))
!(let $all (collapse (get-atoms &batch)) (add-atoms &bound $all))
!(bind! &mapped (new-space))
!(let $c (map-atom (part-mark part-late) $m (mapped $m (part-evidence-three $m))) (add-atoms &mapped $c))

; Among thousands of facts of the same head: stored before they come, after
; them, and in one batch with them.
(= (part-fill $s $i $n)
   (if (== $i $n) done (let $_ (add-atom $s (held $i (some $i))) (part-fill $s (+ $i 1) $n))))
(= (part-facts $i $n) (if (== $i $n) () (cons (held $i (some $i)) (part-facts (+ $i 1) $n))))
!(bind! &before (new-space))
!(let $p (part-evidence-three part-mark) (add-atom &before (held mark (some $p))))
!(let $p (part-evidence-three part-late) (add-atom &before (held late (some $p))))
!(part-fill &before 0 5000)
!(bind! &after (new-space))
!(part-fill &after 0 5000)
!(let $p (part-evidence-three part-mark) (add-atom &after (held mark (some $p))))
!(let $p (part-evidence-three part-late) (add-atom &after (held late (some $p))))
!(bind! &among (new-space))
!(let* (($p (part-evidence-three part-mark)) ($q (part-evidence-three part-late)) ($facts (part-facts 0 5000))
        ($more (append $facts ((held late (some $q))))) ($all (cons (held mark (some $p)) $more)))
   (add-atoms &among $all))

; &self copied whole: by a transaction and by the import that writes it.
; The same term is stored twice, once with evidence and once without.
!(let $p (part-evidence-three part-mark) (add-atom &self (self-mark $p)))
!(let $p (part-evidence-three part-late) (add-atom &self (self-late $p)))
!(let $p (part-evidence-three part-mark) (add-atom &self (self-both $p)))
!(part-erase)
!(let $p (part-evidence-three part-mark) (add-atom &self (self-both $p)))
!(part-restore)
!(transaction (add-atom &self (in-transaction 1)))

; A module's own partials: imported into &self, into another space, and
; under a prefix, whose view and data the importer reads through.
!(import! &self type_partial_evidence_module)
!(bind! &kb (new-space))
!(import! &kb type_partial_evidence_module)
!(import-as! &self type_partial_evidence_module_as m)

!(part-erase)
!(part-add-late)
!(Batch (collapse (match &batch (batch-mark $p) ($p part-witness 0))) (collapse (match &batch (batch-late $p) ($p part-witness 0))))
!(Bound (collapse (match &bound (batch-mark $p) ($p part-witness 0))) (collapse (match &bound (batch-late $p) ($p part-witness 0))))
!(Mapped (collapse (match &mapped (mapped part-mark $p) ($p part-witness 0))) (collapse (match &mapped (mapped part-late $p) ($p part-witness 0))))
!(Before (collapse (match &before (held mark (some $p)) ($p part-witness 0))) (collapse (match &before (held late (some $p)) ($p part-witness 0))))
!(After (collapse (match &after (held mark (some $p)) ($p part-witness 0))) (collapse (match &after (held late (some $p)) ($p part-witness 0))))
!(Among (collapse (match &among (held mark (some $p)) ($p part-witness 0))) (collapse (match &among (held late (some $p)) ($p part-witness 0))))
!(Facts (size-atom (collapse (get-atoms &before))) (size-atom (collapse (match &after (held $k (some $p)) $k))) (size-atom (collapse (get-atoms &among))) (collapse (match &among (held 77 (some $n)) $n)))
!(Self (collapse (match &self (self-mark $p) ($p part-witness 0))) (collapse (match &self (self-late $p) ($p part-witness 0))))
!(Both (collapse (match &self (self-both $p) ($p part-witness 0))))
!(Module (collapse (match &self (mod-held-mark $p) ($p mod-witness 0))) (collapse (match &self (mod-held-late $p) ($p mod-witness 0))))
!(Module-space (collapse (match &kb (mod-held-mark $p) ($p mod-witness 0))) (collapse (match &kb (mod-held-late $p) ($p mod-witness 0))))
!(Prefixed (collapse (match &self (as-held-mark $p) ($p m:as-witness 0))) (collapse (match &self (as-held-late $p) ($p m:as-witness 0))))

; No observation sees the evidence: the copies print as the partial does,
; equal a partial made without it, and a pattern holding one finds them.
!(Printed (collapse (match &batch (batch-mark $p) $p)) (collapse (match &mapped (mapped part-mark $p) $p)))
!(Equal (let $a (match &bound (batch-mark $p) $p) (let $b (part-evidence-three part-mark) (== $a $b))))
!(Pattern (let $q (part-evidence-three part-mark) (collapse (match &mapped (mapped part-mark $q) found))))
!(Counted (size-atom (collapse (get-atoms &mapped))) (size-atom (collapse (match &self (self-both $p) $p))))
!(part-restore)
!(part-retire-late)
