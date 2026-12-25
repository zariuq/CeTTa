; The verdicts of plans.metta as proofs that Relay's own type checker reads.
; A Proved answer is a function on ALL plans; a Refuted one is a plan paired
; with proofs that it is an exception.
!(import-as! &self observed-evidence obs-proof)
!(import! &self observed-evidence (check-evidence prove-lawful prove-subtype
                                   prove-typed))
!(import-as! &self observed-types obs)
!(import! &self observed-types (lawful?))
!(include "plan_world.metta")

; Two plans with a proof that the laws make them equal look the same.
!(prove-lawful (plans))
; => (Checked Lawful (Declarations 33))
!(prove-subtype (plans) (And Consented (Not Asks)) (Not (Or Asks (Not Consented))))
; => (Checked Proved (Declarations 13))
!(prove-subtype (plans) Consented Asks)
; => (Checked (Refuted done) (Declarations 12))
!(prove-typed (plans) hurry (And Consented (Not Asks)) Consented)
; => (Checked Proved (Declarations 24))
!(prove-typed (plans) hurry Consented Consented)
; => (Checked (Refuted (then ask act) gives (both ask act)) (Declarations 13))
!(prove-typed (plans) careful Consented Consented)
; => (Checked Proved (Declarations 27))

; Controls. The evidence is only a proposal: claim the false typing of hurry
; anyway, or leave out or add a reachable pair of rows for careful.
(= (forge $f $answer $S $T $edit)
   (let* (((World (Signature $fs $ps) $see $laws) (plans))
          ((Rows $rows) (obs:rows (plans) Base)) ($n (size-atom $rows))
          ((Model $size $fn $pred) (obs:model (plans) Base $rows))
          ((Rows $both) (obs:rows (plans) (obs:via (plans) $f Base)))
          ($pairs (map-atom $both (At (Thru $x ($y)) $t $s)
                    ((obs:index $rows $x) (obs:index $rows $y)))))
     (check-evidence (Maps (plans) $f $S $T) (obs-proof:typed $answer (plans) $f $fs $n $fn $rows
       (obs-proof:in-rows (plans) $rows $S) (obs-proof:in-rows (plans) $rows $T) (App $edit $pairs)))))
!(forge hurry (Always 5) Consented Consented (fn ps ps))
; => (NotChecked Proved)
!(forge careful (Always 4) Consented Consented (fn ps (cdr-atom ps)))
; => (NotChecked Proved)
!(forge careful (Always 4) Consented Consented (fn ps (cons-atom (0 3) ps)))
; => (NotChecked Proved)
!(forge careful (Always 4) Consented Consented (fn ps ps))
; => (Checked Proved (Declarations 27))
!(forge hurry (Except ask gives ask) Consented Consented (fn ps ps))
; => (NotChecked (Refuted ask gives ask))
; An observer that looks only at the left branch breaks the laws; claiming
; otherwise fails.
(= (left done) (see done))
(= (left ask) (see ask))
(= (left act) (see act))
(= (left (then $x $y)) $x)
(= (left (both $x $y)) $x)
(= (lefts) (let (World $sig $see $laws) (plans) (World $sig left $laws)))
!(lawful? (lefts))
; => (Breaks (then done ask) ask)
!(check-evidence (Laws (lefts)) (obs-proof:lawful (Always 3) (lefts)))
; => (NotChecked Lawful)
