; A space opened from a file, a snapshot of it and an editable copy have the
; types of the space that was written: each prints the same line.
!(import! &self (library act))

; What a space says of types: declarations of a symbol, of an expression and
; of tuples without a head symbol, a call of a declared function, and one that the
; declaration refuses.
(= (act-test:types $space)
  (println! ((bar (collapse (get-type-space $space bar)))
             (expression (collapse (get-type-space $space (foo 1))))
             (pair (collapse (get-type-space $space (1 2))))
             (curried (collapse (get-type-space $space ((f 1) 2))))
             (applied (collapse (get-type-space $space (g 1))))
             (refused (collapse (get-type-space $space (g "s")))
                      (collapse (metta (g "s") %Undefined% $space))))))

(= (act-test:declared $path)
  (let* (($source (new-space))
         ($a (add-atom $source (: bar Bar)))
         ($b (add-atom $source (:< Bar Top)))
         ($c (add-atom $source (: (foo 1) Foo)))
         ($d (add-atom $source (: (1 2) Pair)))
         ($e (add-atom $source (: ((f 1) 2) Curried)))
         ($f (add-atom $source (: g (-> Number Bar))))
         ($written (act-test:types $source))
         ($dumped (act:dump! $source $path))
         ($opened (act:open $path))
         ($read (act-test:types $opened))
         ($snapshot (act:snapshot $opened))
         ($captured (act-test:types $snapshot))
         ($editable (act:workspace $opened))
         ($copied (act-test:types $editable))
         ($added (add-atom $editable (: later Later)))
         ($known (println! (added (collapse (get-type-space $editable later)))))
         ($removed (remove-atom $editable (: later Later))))
    (println! (removed (collapse (get-type-space $editable later))))))
