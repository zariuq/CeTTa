; Every job name is first read at run time. A second reading of its
; spelling must find the stored job after the index has warmed up.
!(import! &self (library str))
!(bind! &rows (new-space))
(= (key $i) (sread (str:join "" ("late-key-" (repr $i)))))
(= (fill $i)
   (if (== $i 0) done
     (let* (($k (key $i))
            ($_ (add-atom &rows (job $k)))
            ($_ (add-atom &rows (cost $i $k))))
       (fill (- $i 1)))))
!(fill 300)
!(let $k (key 50) (println! (exact (collapse (match &rows (job $k) yes)))))
!(let $k (key 51) (println! (exact (collapse (match &rows (cost 51 $k) yes)))))
!(let $k (key 52) (println! (join (collapse (match &rows (, (job $k) (cost $n $k)) $n)))))
!(let $k (key 50) (println! (remove (remove-atom &rows (job $k)))))
!(let $k (key 50) (println! (again (remove-atom &rows (job $k)))))
!(println! (left (length (collapse (match &rows (job $k) $k)))))
; A mark can remove a row before the storage is compacted. The aggregate
; count and an enumeration must still agree.
!(println! (before (length (collapse (match &rows (cost $n $k) $k)))))
!(let $k (key 60) (println! (remove-column (remove-atom &rows (cost $n $k)))))
!(println! (after-one (length (collapse (match &rows (cost $n $k) $k)))))
!(let $k (key 61) (println! (remove-row (remove-atom &rows (cost 61 $k)))))
!(println! (after-two (length (collapse (match &rows (cost $n $k) $k)))))
!(println! (total (length (collapse (get-atoms &rows)))))
; A new function declaration gives the earlier spelling a symbol ID.
(= (run $text) (let $form (sread $text) (eval $form)))
!(run "(add-atom &rows (saved (late-head item)))")
!(run "(add-atom &self (= (late-head $x) ok))")
!(println! (earlier (run "(remove-atom &rows (saved (late-head item)))")))
!(println! (remaining (collapse (match &rows (saved $x) $x))))
