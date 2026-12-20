; A partial value carries, invisibly, the type evidence of the arguments it
; has taken: the declaration instances its typed call left standing.  A
; completion reached by a dispatch decided at run time continues that call:
; the taken arguments are not checked again, and the later ones are checked
; against the evidence, as a written partial head is (P-TYPE-8).  So the
; completion does not change when a taken argument's declaration changes
; after the partial was made.
;
; Positive: (part-evidence-three part-mark) is made while (: part-mark A)
; stands, which binds $t to A; part-mark's declaration is removed before the
; completion, which part-witness (also A) completes: 9.
; Negative: (part-evidence-three part-late) is made before (: part-late A)
; exists, so its evidence never established A; the declaration is added
; before the completion, which is refused, as the written call
; (((part-evidence-three part-late) (part-add-late-evidence)) 0) is.
(: part-mark A)
(: part-witness A)
(: part-other B)
(: part-evidence-three (-> $t $t Number Number))
(= (part-evidence-three $x $y $n) 9)
(= (part-erase) (remove-atom &self (: part-mark A)))
(= (part-erase-evidence) (let $_ (part-erase) part-witness))
(= (part-restore) (add-atom &self (: part-mark A)))
(= (part-add-late) (add-atom &self (: part-late A)))
(= (part-add-late-evidence) (let $_ (part-add-late) part-witness))
(= (part-retire-late) (remove-atom &self (: part-late A)))
(= (part-make-mark) (part-evidence-three part-mark))
(= (part-make-late) (part-evidence-three part-late))
(= (part-apply $f $y) ($f $y 0))
!(bind! &partials (new-space))

; The written calls the routes stand for.
!(collapse (((part-evidence-three part-mark) (part-erase-evidence)) 0))
!(part-restore)
!(collapse (((part-evidence-three part-late) (part-add-late-evidence)) 0))
!(part-retire-late)

; A variable bound by let and by let*.
!(collapse (let $p (part-evidence-three part-mark) (let $_ (part-erase) ($p part-witness 0))))
!(part-restore)
!(collapse (let $p (part-evidence-three part-late) (let $_ (part-add-late) ($p part-witness 0))))
!(part-retire-late)
!(collapse (let* (($p (part-evidence-three part-mark)) ($_ (part-erase))) ($p part-witness 0)))
!(part-restore)
!(collapse (let* (($p (part-evidence-three part-late)) ($_ (part-add-late))) ($p part-witness 0)))
!(part-retire-late)

; A function's result, and if, case and superpose, as a head computed by a
; call: the head runs, then its arguments, then the completion.
!(collapse ((part-make-mark) (part-erase-evidence) 0))
!(part-restore)
!(collapse ((part-make-late) (part-add-late-evidence) 0))
!(part-retire-late)
!(collapse ((if True (part-evidence-three part-mark) none) (part-erase-evidence) 0))
!(part-restore)
!(collapse ((if True (part-evidence-three part-late) none) (part-add-late-evidence) 0))
!(part-retire-late)
!(collapse ((case 1 ((1 (part-evidence-three part-mark)))) (part-erase-evidence) 0))
!(part-restore)
!(collapse ((case 1 ((1 (part-evidence-three part-late)))) (part-add-late-evidence) 0))
!(part-retire-late)
!(collapse ((superpose ((part-evidence-three part-mark))) (part-erase-evidence) 0))
!(part-restore)
!(collapse ((superpose ((part-evidence-three part-late))) (part-add-late-evidence) 0))
!(part-retire-late)

; eval of constructed data.
!(collapse (let $p (part-evidence-three part-mark) (let $_ (part-erase) (eval ($p part-witness 0)))))
!(part-restore)
!(collapse (let $p (part-evidence-three part-late) (let $_ (part-add-late) (eval ($p part-witness 0)))))
!(part-retire-late)

; A partial stored in a space and read back: by match, by get-atoms, and as
; the body of an equation added at run time.
!(let $p (part-evidence-three part-mark) (add-atom &partials (held-mark $p)))
!(let $p (part-evidence-three part-late) (add-atom &partials (held-late $p)))
!(let $p (part-evidence-three part-mark) (add-atom &self (= (part-stored-mark) $p)))
!(let $p (part-evidence-three part-late) (add-atom &self (= (part-stored-late) $p)))
!(part-erase)
!(part-add-late)
!(collapse (match &partials (held-mark $p) ($p part-witness 0)))
!(collapse (match &partials (held-late $p) ($p part-witness 0)))
!(collapse (let $all (collapse (get-atoms &partials))
             (let (held-mark $p) (car-atom $all) ($p part-witness 0))))
!(collapse (let $p (part-stored-mark) ($p part-witness 0)))
!(collapse (let $p (part-stored-late) ($p part-witness 0)))
!(part-restore)
!(part-retire-late)

; A lambda's parameter, a closure's captured variable and an equation's
; parameter.
!(collapse ((|-> ($g) (let $_ (part-erase) ($g part-witness 0))) (part-evidence-three part-mark)))
!(part-restore)
!(collapse ((|-> ($g) (let $_ (part-add-late) ($g part-witness 0))) (part-evidence-three part-late)))
!(part-retire-late)
!(collapse (let $p (part-evidence-three part-mark) (let $g (|-> ($y) ($p $y 0)) (let $_ (part-erase) ($g part-witness)))))
!(part-restore)
!(collapse (let $p (part-evidence-three part-late) (let $g (|-> ($y) ($p $y 0)) (let $_ (part-add-late) ($g part-witness)))))
!(part-retire-late)
!(collapse (part-apply (part-evidence-three part-mark) (part-erase-evidence)))
!(part-restore)
!(collapse (part-apply (part-evidence-three part-late) (part-add-late-evidence)))
!(part-retire-late)

; foldall's and foldl-atom's steps and map-atom's template: the evidence
; binds $t to the type of the values the step meets.  foldall applies its
; step to a value and the accumulator, in that order.
(: part-fold (-> $t $t Number Number))
(= (part-fold $m $v $acc) (+ $acc 1))
(part-item part-witness)
(part-item part-witness)
!(collapse (let $s (part-fold part-mark) (let $_ (part-erase) (foldall $s (match &self (part-item $w) $w) 0))))
!(part-restore)
!(collapse (let $s (part-fold part-late) (let $_ (part-add-late) (foldall $s (match &self (part-item $w) $w) 0))))
!(part-retire-late)
!(collapse (let $s (part-fold part-mark) (let $_ (part-erase) (foldl-atom (part-witness part-witness) 0 $acc $x ($s $x $acc)))))
!(part-restore)
!(collapse (let $s (part-fold part-late) (let $_ (part-add-late) (foldl-atom (part-witness part-witness) 0 $acc $x ($s $x $acc)))))
!(part-retire-late)
!(collapse (let $s (part-fold part-mark) (let $_ (part-erase) (map-atom (part-witness) $x ($s $x 10)))))
!(part-restore)
!(collapse (let $s (part-fold part-late) (let $_ (part-add-late) (map-atom (part-witness) $x ($s $x 10)))))
!(part-retire-late)

; Negative: the evidence still checks a later argument: part-other is B.
!(collapse (let $p (part-evidence-three part-mark) ($p part-other 0)))
!(collapse ((if True (part-evidence-three part-mark) none) part-other 0))
!(collapse (let $p (part-evidence-three part-mark) (eval ($p part-witness "bad"))))

; A completion is a call of its own: completing one value twice keeps each
; completion's bindings of the declaration's variables apart.
(: part-same (-> $t $t Bool))
(= (part-same $x $y) True)
!(collapse (let $p (part-same $open) (let $a ($p 1) (let $b ($p "s") ($a $b)))))
