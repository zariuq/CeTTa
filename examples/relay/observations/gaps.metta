; A finite memory that says where it is silent.
!(import! &self memory)

; A grant can be withdrawn. Before any grant there is nothing to withdraw.
(= (consent) (quote ((= (withdraw (grant $x)) $x)
                     (= (withdraw (never)) (never)))))

; Keep the situation after two grants, and those on the way to it.
!(bind! &m (memory:keep (consent) (quote ((grant (grant (never))))) s 40))
!(memory:states &m)
!(memory:gaps &m)
!(memory:check (consent) &m)

; The memory is a program: a table for its states, then the general rules. A
; call at a gap stays as it is written, and what is known about it still counts.
!(bind! &record (new-space))
!(foldl-atom (memory:program &m) () $done $equation (add-atom &record $equation))
!(in &record (withdraw (grant (grant (never)))))
!(in &record (grant (grant (grant (never)))))
!(in &record (withdraw (grant (grant (grant (never))))))

; Why is the gap there? Whatever state is put in its place, two of the three
; become equal. The derivations are checked against the rules.
!(bind! &why (memory:forced &m 40))
!(map-atom &why $gap (let (memory:Forced $call $merges) $gap
    (Because $call (map-atom $merges $m (let (memory:Merges $s $t $proof) $m (= $s $t))))))
!(memory:check-forced (consent) &m &why)

; No other finite record does better: a grant can be undone, so different
; situations have different grants, and "never" is not the result of one.
!(bind! &few (memory:least &m 40))
!(let (memory:AtLeast $k $parts) &few (AtLeast $k))
!(memory:check-least (consent) &m &few)

; A finite record without gaps cannot tell "never" from "granted".
!(bind! &total (memory:apart? (consent) (quote (never)) (quote (grant (never))) s 40))
!(let (memory:Impossible $proof $best) &total (Impossible (Lines (size-atom $proof)) (Gaps (memory:gaps $best))))
!(memory:check-apart (consent) (quote (never)) (quote (grant (never))) &total)

; A switch needs no gap.
(= (switch) (quote ((= (press (press $x)) $x))))
!(bind! &light (memory:apart? (switch) (quote (off)) (quote (press (off))) s 40))
!(let (memory:Total $all) &light (Total (memory:states $all) (memory:gaps $all)))
!(memory:check-apart (switch) (quote (off)) (quote (press (off))) &light)

; Pairs with both components fill a table quickly: three states have nine
; pairs, and only three of them can be states again.
(= (pairs) (quote ((= (first (pair $x $y)) $x) (= (second (pair $x $y)) $y))))
!(bind! &p (memory:close (memory:keep (pairs) (quote ((pair (c) (d)))) s 40) 40))
!(memory:gaps &p)
!(let (memory:AtLeast $k $parts) (memory:least &p 40) (AtLeast $k))
