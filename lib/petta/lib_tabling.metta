; Equal text reloads the same source, whether supplied as a string or an atom.
(= (injectPrologCode $code)
   (let $option (Predicate (quote (stream $S)))
     (progn (translatePredicate (text_to_string $code $text))
            (translatePredicate (variant_sha1 $text $id))
            (translatePredicate (atom_concat petta_inject_ $id $source))
            (translatePredicate
              (setup_call_cleanup
                (Predicate (quote (open_string $text $S)))
                (Predicate (quote (load_files $source ($option))))
                (Predicate (quote (close $S)))))
            True)))

; The result slot adds one to the number of inputs, so use the full call length.
(: tabled (-> Atom %Undefined%))
(= (tabled $call)
   (let* (($name (car-atom $call))
          ($arity (length $call)))
      (progn (translatePredicate (table (Predicate (quote (/ $name $arity)))))
             True)))

; (tabled-lattice (p $x ...) JOIN): p tabled with the results for each
; instance of its call joined inside the fixpoint, JOIN min, max or a function
; of two arguments (SWI's mode-directed tabling, the result the predicate's
; last argument, a function's join its predicate with three).
(: tabled-lattice (-> Atom Atom %Undefined%))
(= (tabled-lattice $call $join)
   (progn (translatePredicate (atomics_to_string (":- table '" (car-atom $call) "'(" (tabled-lattice-holes (length (cdr-atom $call))) (tabled-lattice-mode $join) ").") $code))
          (injectPrologCode $code)))
(= (tabled-lattice-mode $join)
   (if (== $join min) min
     (if (== $join max) max
       (progn (translatePredicate (atomics_to_string ("lattice('" $join "'/3)") $text)) $text))))
(= (tabled-lattice-holes $n)
   (if (== $n 0) ""
     (let $rest (tabled-lattice-holes (- $n 1))
       (progn (translatePredicate (atomics_to_string ("_," $rest) $text)) $text))))
