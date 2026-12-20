; Higher-order operations on expression sequences.
; A function is a head atom. A sequence is held data. Mapping preserves
; the alternatives of every application and the order of the elements.
(: seq:map (-> Atom Atom Atom))
(= (seq:map $f $xs) (map-atom $xs $item ($f $item)))

(: seq:filter (-> Atom Atom Atom))
(= (seq:filter $keep $xs) (filter-atom $xs $item ($keep $item)))

(: seq:foldl (-> Atom Atom Atom Atom))
(= (seq:foldl $combine $initial $xs)
   (foldl-atom $xs $initial $acc $item ($combine $acc $item)))

; Request a concrete sequence only for a closed bag, choosing its order.
(: answers:sorted (-> Atom Atom))
(= (answers:sorted $query)
   (tuple:from (serialize canonical (reify (run $query)))))

; A read-only view of the atoms visible at entry. Interpret only equations,
; at the root. A body with no applicable equation stays syntax.
; Each use opens the entire equation together, including its private names.
(: equations:snapshot (-> Atom Atom))
(= (equations:snapshot $space)
   (reify (get-atoms $space)))

(: equations:lookup (-> Atom Atom Atom))
(= (equations:lookup $world $call)
   (let $item (reflect $world)
       (let (= $lhs $rhs) (copy_term $item)
            (unify $lhs $call $rhs (empty)))))

(: equations:reduce (-> Atom Atom Atom))
(= (equations:reduce $world $call)
   (case (let $body (equations:lookup $world $call) (hold (step $body)))
       ((Empty $call) ((step $next) (equations:reduce $world $next)))))
