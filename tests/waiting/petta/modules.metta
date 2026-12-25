; A module that import-as! names has one space of its own, which its functions read and
; write by a view of it.  A step that has read it and writes it holds it once, for both.
!(import-as! &self ../parts/counter c)
!(let* (($all (collapse (hyperpose ((transaction (c:count)) (transaction (c:count)) (transaction (c:count))))))
        ($counts (sort-atom $all)))
   (println! (counts $counts)))
!(println! (total (c:total)))
!(let $_ (collapse (hyperpose ((transaction (progn (c:count) (add-atom &self (counted once)))) 2)))
   (let $all (collapse (match &self (counted $x) $x)) (println! (counted $all (c:total)))))
!(let $_ (collapse (hyperpose ((transaction (progn (c:count) (empty))) 2)))
   (println! (undone (c:total))))
