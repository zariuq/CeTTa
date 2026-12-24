; A rule that catches errors, in its question and in what follows, serves on: a letter
; it can do nothing with stays unread and stands in nobody's way.
!(import! &self waiting)
!(bind! &desk (new-space))
!(bind! &back (new-space))
!(whenever (transform &desk (, (take (tenth $n $back)) (let true (catch (> $n 0))))
                     (let $answer (catch (/ $n 10)) (add-atom $back $answer))))
!(whenever (transform &desk (take (share $n $back))
                     (case (catch (/ 10 $n)) (((Error $what $where) (add-atom $back (no-share $n))) ($share (add-atom $back $share))))))
!(superpose ((add-atom &desk (tenth foo &back)) (add-atom &desk (tenth 50 &back)) (add-atom &desk (share 0 &back))
             (add-atom &desk (tenth -1 &back)) (add-atom &desk (tenth 70 &back)) (add-atom &desk (share 5 &back))))
!(println! (answers (msort (collapse (get-atoms &back)))))
!(println! (unread (msort (collapse (match &desk (tenth $n $b) $n)))))
