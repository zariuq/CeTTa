; --lang petta --no-results tests/tcalc/guest_demand.metta
!(import! &self "../../langdef/definitions/ho/MeTTa.backend.metta")
!(import! &self system)

(= (demand:equal $label $result $expected)
   (if (== $result $expected)
       (println! (PASS $label $result))
       (let $_ (println! (FAIL $label $result expected $expected)) (system:exit 1))))

(= (demand:he $g)
   (let* (($text "(= (f 1) one) (= (f 2) two) !((f $x) $x) !((once (f $x)) $x)")
          (($all $one) (guest:source $g $text))
          ($_a (demand:equal callers (msort $all) (msort ((one 1) (two 2)))))
          ($_b (demand:equal caller-once (or (== $one ((one 1))) (== $one ((two 2)))) true))
          ($held "(: hold (-> Atom Atom)) (= (hold $x) (out $x)) !(hold (+ 1 2))")
          ($strict "(: force (-> %Undefined% Atom)) (= (force $x) (out $x)) !(force (+ 1 2))")
          ($_c (demand:equal held (guest:source $g $held) (parse "(((out (+ 1 2))))")))
          ($_d (demand:equal strict (guest:source $g $strict) (parse "(((out 3)))")))
          ($_e (demand:equal object-head
                (guest:source $g "!(chain (cons-atom a ()) $x (pair $x (@ $x)))")
                (parse "(((pair (a) (@ (a)))))")))
          ($_g (demand:equal he-alternatives
                (guest:source $g "(= (win) (Error x y)) (= (win) Empty) (= (win) 1) !(win) !(collapse (win))")
                (parse "((1) ((1)))")))
          ($_h (demand:equal he-error
                (guest:source $g "(= (only-error) (Error x y)) !(only-error) !(+ 1 1)")
                (parse "(((Error x y)))")))
          ($_f (demand:equal he-entry
                (guest:source $g "(= (g) (+ 1 2)) !(eval (g)) !(quote (+ 1 2)) !(cons-atom (+ 1 2) ())")
                (parse "(((+ 1 2)) ((quote (+ 1 2))) (((+ 1 2))))"))))
     he-ok))
(= (demand:petta $g)
   (let* (($_a (demand:equal eager
                 (guest:source $g "(= (force $x) (out $x)) !(force (+ 1 2)) !(let $x 1 (let $x 2 $x))")
                 (parse "(((out 3)) ())")))
          ($_b (demand:equal petta-entry
                 (guest:source $g "(= (g) (+ 1 2)) !(eval (g)) !(quote (+ 1 2)) !(cons-atom (+ 1 2) ())")
                 (parse "((3) ((+ 1 2)) ((3)))")))
          ($_quote (demand:equal held-versus-bound
                 (guest:source $g "!(eval (quote (+ 1 2))) !(let $code (quote (+ 1 2)) (eval $code))")
                 (parse "(((+ 1 2)) (3))")))
          ($_c (demand:equal comments
                 (guest:source $g "; (edge hidden)\n(edge \"ok;still-data\") !(match &self (edge $x) $x)")
                 (parse "((\"ok;still-data\"))")))
          ($_d (demand:equal reduced
                 (guest:source $g "!(reduce (quote (+ 1 2))) !(reduce (quote (quote (g))))")
                 (parse "(((quote 3)) ((quote (g))))")))
          ($_e (demand:equal registered
                 (guest:source $g "(= (class $x) (get-metatype $x)) !(class live) (= (live) 0) !(class live) !(remove-atom &self (= (live) 0)) !(class live)")
                 (parse "((Symbol) (Grounded) (true) (Symbol))"))))
     petta-ok))

!(demand:equal he-route (collapse (demand:he (guest:load "langdef/definitions/ho/HE.module"))) (he-ok))
!(demand:equal petta-route (collapse (demand:petta (guest:load "langdef/definitions/ho/PeTTa.module"))) (petta-ok))
