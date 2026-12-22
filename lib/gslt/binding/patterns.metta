; ---- names: the fvars and rests of a pattern, in order ----
(= (gslt:names $p) (ast:names $p))
(= (gslt:names-list $ps) (gslt:collect-fields gslt:names $ps))

; the rests of a pattern's vectors, and of its bags and sets with their kinds
(= (gslt:vector-rests $p) (ast:vector-rests $p))
(= (gslt:vector-rests-list $ps) (gslt:collect-fields gslt:vector-rests $ps))
; The compiler uses pairs and groups vectors first. Within each group
; the argument order and every repeated tail are significant.
(= (gslt:rest-pairs LNil) LNil)
(= (gslt:rest-pairs (LCons (AST:KindedRest $r $kind) $rs))
   (LCons ($r $kind) (gslt:rest-pairs $rs)))
(= (gslt:bag-rests $p) (gslt:rest-pairs (ast:bag-rests $p)))
(= (gslt:bag-rests-list $ps) (gslt:collect-fields gslt:bag-rests $ps))
(= (gslt:pair-vec LNil) LNil)
(= (gslt:pair-vec (LCons $r $rs)) (LCons ($r vec) (gslt:pair-vec $rs)))
(= (gslt:kinded-rests $p) (gslt:append (gslt:pair-vec (gslt:vector-rests $p)) (gslt:bag-rests $p)))
(= (gslt:kinded-rests-list $ps) (gslt:append (gslt:pair-vec (gslt:vector-rests-list $ps)) (gslt:bag-rests-list $ps)))

; ---- capture depths ----
(= (gslt:capture-depth $name $d $p) (ast:capture-depth $name $d $p))
(= (gslt:capture-depth-list $name $d LNil) none)
(= (gslt:capture-depth-list $name $d (LCons $p $ps))
   (case (gslt:capture-depth $name $d $p) (((some $k) (some $k)) (none (gslt:capture-depth-list $name $d $ps)))))

; ---- canonical binder metadata, explicit substitutions ----
; A base sort can also be a string, a rigid index or a dependent product.
; Erase hints with the scoped editor that knows these extensions. Two
; different sort names must remain distinct under comparison.
(= (gslt:erase $p) (gslt:edit-pattern EraseHints 0 $p))
(= (gslt:erase-list $ps) (gslt:edit-patterns EraseHints 0 $ps))
(= (gslt:canonical $p) (ast:canonical? $p))
(= (gslt:canonical-list $ps) (gslt:all-fields gslt:canonical $ps))
(= (gslt:no-subst $p) (ast:no-subst? $p))
(= (gslt:no-subst-list $ps) (gslt:all-fields gslt:no-subst $ps))
(= (gslt:binder-free $p) (ast:binder-free? $p))
(= (gslt:binder-free-list $ps) (gslt:all-fields gslt:binder-free $ps))
(= (gslt:rest-names $p) (ast:rests $p))
(= (gslt:rest-names-list $ps) (gslt:collect-fields gslt:rest-names $ps))

(= (gslt:has-binder $p) (not (gslt:binder-free $p)))
(= (gslt:any-binder $ps) (not (gslt:binder-free-list $ps)))
