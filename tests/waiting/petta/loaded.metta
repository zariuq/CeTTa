; A file that a transaction loads is loaded for the others once the transaction stands, and
; not at all where it fails: its rows, what its forms have written, and that it is loaded.
!(bind! &shelf (new-space))
!(bind! &a (new-space))
!(bind! &b (new-space))
!(bind! &c (new-space))
!(bind! &d (new-space))
!(bind! &e (new-space))
!(bind! &f (new-space))
!(bind! &g (new-space))
(= (show $label $space)
   (let* (($all (collapse (match $space (row $x) $x))) ($rows (msort $all))
          ($shelf (collapse (match &shelf (another) once))))
     (println! ($label $rows loaded (length $shelf)))))

!(let $_ (collapse (hyperpose ((transaction (progn (import! &a ../parts/rows) (empty))) 1))) (show failed &a))
!(let $_ (import! &a ../parts/rows) (show then &a))
!(let $_ (collapse (transaction (progn (import! &b ../parts/rows) (empty)))) (show failed-alone &b))
!(let $_ (transaction (import! &b ../parts/rows)) (show alone &b))

; however many load it at once
!(let $_ (collapse (hyperpose ((transaction (import! &c ../parts/rows)) (import! &c ../parts/rows)
                               (transaction (import! &c ../parts/rows)) (transaction (import! &c ../parts/both)))))
   (show at-once &c))
!(let $_ (import! &c ../parts/rows) (show again &c))

; in a transaction within one that fails, and within one that stands
!(let $_ (collapse (hyperpose ((transaction (progn (collapse (transaction (progn (import! &d ../parts/rows) (empty))))
                                                   (show inside-failed &d) (import! &d ../parts/rows))) 1)))
   (show inside &d))
!(let $_ (collapse (hyperpose ((transaction (progn (transaction (import! &e ../parts/rows)) (import! &e ../parts/rows)
                                                   (show inside-loaded &e))) 1)))
   (show outside &e))
!(let $_ (collapse (hyperpose ((transaction (progn (add-atom &f (row 0)) (catch (import! &f ../parts/faulty))
                                                   (add-atom &f (row 8)))) 1)))
   (show caught &f))

; the names it gives
!(let $_ (collapse (hyperpose ((transaction (progn (import! &self ../parts/rows) (println! (at-once (priced 7))) (empty))) 1)))
   (println! (not-given (priced 8))))
!(let $_ (collapse (hyperpose ((transaction (progn (import! &g ../parts/rows) (import! &self ../parts/rows))) 1)))
   (println! (given (priced 9))))
