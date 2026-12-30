; The same guard on two different lists of the same length.
; A repeated zero gives two answers. A repeated key changes no answer.
(= (draw card) 63)
(= (draw card) 0)
(= (draw card) 0)
(= (draw card) -1)
(= (draw card) 64)
(= (seen end $q) False)
(= (seen (link $x $xs) $q) (if (== $x $q) True (seen $xs $q)))
(= (ask $items) (let $q (draw card) (answer $q (seen $items $q))))
!(ask (link 63 (link 0 end)))
!(ask (link 0 (link 0 end)))
!(ask (link -1 (link 0 end)))
; The distance between the two keys is 64. No 64 positions contain both.
!(ask (link 64 (link 0 end)))
!(ask (link 0 (link 64 end)))
; Restoring the first list after an unrelated edit still permits indexing.
!(add-atom &self (other 1))
!(ask (link 63 (link 0 end)))
; A second answer on a hit is observable. A set of hits alone cannot encode it.
!(add-atom &self (= (seen (link 0 end) 0) extra))
!(ask (link 0 end))
!(remove-atom &self (= (seen (link 0 end) 0) extra))
!(ask (link 0 end))
