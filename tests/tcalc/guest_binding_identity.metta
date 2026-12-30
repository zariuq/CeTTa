; --lang petta --no-results tests/tcalc/guest_binding_identity.metta
; Installing a document through a call can freshen its variable names.
; A live let slot must survive even if it is printed as an underscore.
!(import! &self syntax)
!(import! &self system)

(= (binding:forms)
   (syntax:read-in "sexpr"
     "(= (gen $c) (if $c 1))
      (= (mut $x $y) (pair $x $y))
      (= (part $p) (if (== $p 1) (gen $p) (let $o (+ 1 2) (mut ($o)))))"))
(= (binding:install $s ($h $k $l))
   (let* (($_1 (add-atom $s $h))
          ($_2 (add-atom $s $k))
          ($_3 (add-atom $s $l))) ()))
(= (binding:through-call $s) (binding:install $s (binding:forms)))
(= (binding:check $name $actual $expected)
   (if (== $actual $expected) (println! (PASS $name))
       (let $_ (println! (FAIL $name $actual $expected)) (system:exit 1))))

!(bind! &direct (new-space))
!(bind! &through-call (new-space))
!(binding:install &direct (binding:forms))
!(binding:through-call &through-call)
!(binding:check same-input
    (=alpha (collapse (get-atoms &direct)) (collapse (get-atoms &through-call))) true)
!(binding:check direct (collapse (eval ((part 2) 9) &direct)) ((pair (3) 9)))
!(binding:check nested (collapse (eval ((part 2) 9) &through-call)) ((pair (3) 9)))
!(binding:check branch-empty (collapse (eval (part 1) &through-call)) ())

; A genuine unused binder still keeps multiplicity and failure.
(= (binding:keep) (let $_ (superpose (a b b)) kept))
(= (binding:lose) (let $_ (empty) unreachable))
!(binding:check unused (collapse (binding:keep)) (kept kept kept))
!(binding:check no-producer (collapse (binding:lose)) ())
