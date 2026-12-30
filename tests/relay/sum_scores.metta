; Both arguments and the direction matter. Nothing free is a bound slot.
(= (valid-request $claim)
   (count (reify (plan:request $claim))))
!(valid-request &goal)
!(valid-request (quote (theorem wrong (l r : Numbers)
    (== (total (join-lists r l)) (total (join-lists r l))))))
!(valid-request (quote (theorem wrong (l r : Numbers)
    (== (total (join-lists r l)) (total (join-lists l l))))))
!(valid-request (quote (theorem wrong (l r : Numbers)
    (== (total (join-lists r l)) (other (join-lists l r))))))
!(valid-request (quote (theorem wrong (l r : Numbers)
    (== (total (join-lists r l)) (total (other l r))))))
!(valid-request (quote (theorem wrong (l r : Numbers)
    (== (total (join-lists r Nil)) (total (join-lists l r))))))

; A paused request or an unavailable receiver keeps the ordinary route.
!(live:ask (live:prepare &measure &goal &second &pass &ticket) (Query Results 2))
!(live:ask (live:prepare none &goal &answer &pass &ticket) (Query Results 2))
!(live:ask &ready (quote (Query Results (Items ()))))
!(live:ask &ready (quote (Query Results (Items (1 2 3)))))
!(live:ask &ready (quote (Query Results (Items (3 2 1)))))
!(live:ask &ready (quote (Query Results (Items (0 0 0)))))
!(live:ask &ready (quote (Query Results (Items (1 1 1)))))
!(live:ask &ready (quote (Query Results (Items (2 2 2)))))
!(let $p (live:ask &ready (quote (Project Results (Items (1 2)))))
   (Stream (live:mode $p) (live:take $p (Take 4 2000000))))
!(bind! &open (live:ask &ready (Open Results 2)))
!(live:mode &open)
!(live:take &open (Take 1 1))

; The two rotations of a list can now expose different first values.
!(remove-atom &self (= (total (Cons $x $xs)) (+ $x (total $xs))))
!(add-atom &self (= (total (Cons $x $xs)) $x))
!(live:take &open (Take 2 300000))
!(live:ask &ready (quote (Query Results (Items (1 2 3)))))
!(remove-atom &self (= (total (Cons $x $xs)) $x))
!(add-atom &self (= (total (Cons $head $tail)) (+ $head (total $tail))))
!(live:ask &ready Current)

; A proof about a different combiner cannot replace the append operation.
!(remove-atom &self (= (join-lists Nil $ys) $ys))
!(add-atom &self (= (join-lists Nil $ys) Nil))
!(live:ask &ready Current)
!(live:ask &ready (Query Results 2))
!(remove-atom &self (= (join-lists Nil $ys) Nil))
!(add-atom &self (= (join-lists Nil $ys) $ys))
!(live:ask &ready Current)
!(live:ask &ready (Query Results 2))

; Preserve the status of the earlier theorem, but never execute a
; proposed effect in the course of checking a function for reuse.
!(add-atom &self (= (total (Cons $x $xs)) (let $t (add-atom &self touched) $x)))
!(live:ask &ready (Query Results 2))
!(count (reify (match &self touched yes)))
