; --lang he --no-results tests/tcalc/guest_operations_he.metta MODE IMAGE
; The image is the output of the corresponding guest_operations.metta trial.
!(import! &self "../../langdef/definitions/ho/MeTTa.backend_he.metta")
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self work)

(: probe:check (-> Atom Bool %Undefined%))
(= (probe:check $name $test)
   (if $test (println! (PASS $name))
       (let $_ (println! (FAIL $name)) (system:exit 1))))

(= (probe:expect original) (GuestTerm ((5) (5) (5) (5) (5))))
(= (probe:expect sum) (GuestTerm ((11) (11) (11) (11) (11))))
(= (probe:expect reverse) (GuestTerm ((-5) (-5) (-5) (-5) (-5))))
(= (probe:expect omitted)
   (GuestTerm (((- 8 3)) ((- 8 3)) ((- 8 3)) ((- 8 3)) ((- 8 3)))))

; A first-answer request consumes a single caller result. Choosing a
; head before the tail has seen its bindings loses the association.
(= (probe:first $image)
   (let* (((GuestSession $s $ops $ticket) (guest:open $image))
          ((GuestTerm $defs) (guest:read "(= (f 1) one) (= (f 2) two)"))
          ((GuestTerm ()) (guest:forms $s $ops $ticket $defs))
          ((GuestTerm ($source)) (guest:read "((f $x) $x)"))
          ((GuestTerm $q) (guest:tree $ops $ticket in $source))
          ($work (work-new (metta $q %Undefined% $s)))
          ((taken $first $_rest) (work-take $work 1))
          ($_ (work-cancel $work)))
     (or (=alpha $first ((one 1))) (=alpha $first ((two 2))))))

!(let* ((($mode $path) (system:args))
        ($image (parse (fs:read-text (str:symbol->string $path))))
        ($calls "(= (difference $x $y) (- $x $y)) !(- 8 3) !(let $op - ($op 8 3)) !(- (* 2 4) 3) !(difference 8 3) !(eval (- 8 3))")
        ($expected (probe:expect $mode))
        ($result (guest:source $image $calls))
        ($_0 (probe:check calls (=alpha $result $expected)))
        ($held (guest:source $image "!(quote (- 8 3)) !(quote (+ 8 3))"))
        ($_1 (probe:check held (=alpha $held (GuestTerm (((quote (- 8 3))) ((quote (+ 8 3))))))))
        ($pair (guest:source $image "!(chain (cons-atom a ()) $x (pair $x (@ $x)))"))
        ($_2 (probe:check data-head (=alpha $pair (GuestTerm (((pair (a) (@ (a)))))))))
        ($tokens (guest:source $image "!(bind! &trial-local 7) ! &trial-local"))
        ($_3 (probe:check tokens (=alpha $tokens (GuestTerm ((()) (7))))))
        ($lookup (guest:source $image "; (edge hidden)\n(edge \"ok;still-data\") !(match &self (edge $x) $x)"))
        ($_4 (probe:check document (=alpha $lookup (GuestTerm (("ok;still-data"))))))
        ($both (guest:source $image "(= (f 1) one) (= (f 2) two) !((f $x) $x)"))
        ($_5 (probe:check callers
             (or (=alpha $both (GuestTerm (((one 1) (two 2)))))
                 (=alpha $both (GuestTerm (((two 2) (one 1))))))))
        ($_6 (probe:check first-caller (probe:first $image)))
        ($demand (guest:source $image
          "(: hold (-> Atom Atom)) (= (hold $x) (out $x)) (: force (-> %Undefined% Atom)) (= (force $x) (out $x)) !(hold (+ 1 2)) !(force (+ 1 2))"))
        ($_7 (probe:check demand (=alpha $demand (GuestTerm (((out (+ 1 2))) ((out 3)))))))
        ($live (guest:source $image
          "(edge 1) (edge 1) !(match &self (edge $x) $x) !(remove-atom &self (edge 1)) !(match &self (edge $x) $x) !(add-atom &self (edge 2)) !(match &self (edge $x) $x)"))
        ($_8 (probe:check multiplicity
             (or (=alpha $live (GuestTerm ((1 1) (()) (1) (()) (1 2))))
                 (=alpha $live (GuestTerm ((1 1) (()) (1) (()) (2 1))))))))
   (println! (PASS typed $mode $result)))
!(probe:check ambient (== (- 8 3) 5))
!(probe:check private-reader (== (get-metatype &trial-local) Symbol))
