; Reading a state cell in HE evaluates an unmarked stored expression under
; the cell's and caller's type demand, while keeping already-evaluated values
; untouched.

; Unmarked arithmetic expression stored via change-state!
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (get-state $s)))

; Unmarked expression with side effects runs on each get-state.
!(bind! &eff (new-state 0))
(= (bump) (let $_ (change-state! &eff (+ 1 (get-state &eff))) (get-state &eff)))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom bump ()))
     ((get-state $s) (get-state $s))))
!(get-state &eff)

; Unmarked expression with multiplicity delivers every answer.
!(collapse (let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom superpose ((10 20))))
     (get-state $s))))

; Unmarked empty, Error, and runtime failure expressions.
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom empty ()))
     (collapse (get-state $s))))
!(collapse (let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom Error (x y)))
     (get-state $s))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom / (1 0)))
     (collapse (get-state $s))))

; Unmarked expression evaluated under a typed caller and under a cell's type.
(: inc (-> Number Number))
(= (inc $x) (+ $x 1))
(= (str) "hi")
(= (mknum) 99)
(= (mkstr) "hello")
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (inc (get-state $s))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom str ()))
     (collapse (inc (get-state $s)))))
!(let $s (new-state "a")
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (collapse (get-state $s))))
!(let $s (new-state "a")
   (let $_ (change-state! $s (cons-atom mknum ()))
     (collapse (get-state $s))))
!(let $s (new-state "a")
   (let $_ (change-state! $s (cons-atom mkstr ()))
     (get-state $s)))

; Unevaluated Atom and Expression caller demands vs Expression return body.
(: hold (-> Atom Atom))
(= (hold $x) $x)
(: id-expr (-> Expression Expression))
(= (id-expr $x) $x)
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (hold (get-state $s))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (id-expr (get-state $s))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (collapse (metta (get-state $s) Atom &self))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (collapse (metta (get-state $s) Expression &self))))
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (collapse (metta (get-state $s) String &self))))

; Variable type demand refines from cell type or from unmarked evaluation.
!(let $s (new-state 1)
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (let $r (metta (get-state $s) $t &self) ($r $t))))
!(let $s (new-state (untyped-seed 1))
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (collapse (metta (get-state $s) String &self))))
!(let $s (new-state (untyped-seed 1))
   (let $_ (change-state! $s (cons-atom + (2 3)))
     (let $r (metta (get-state $s) $t &self) ($r $t))))

; Self-modifying unmarked stored expression.
!(bind! &box (new-state 1))
(= (swap) (let $_ (change-state! &box 99) 42))
!(let $_ (change-state! &box (cons-atom swap ())) ok)
!(get-state &box)
!(get-state &box)

; Computed state references inherit concrete caller demand.
!(bind! &snum (new-state 1))
!(bind! &sstr (new-state "hi"))
!(change-state! &snum (cons-atom + (2 3)))
(= (ref-num) &snum)
!(collapse (metta (get-state (ref-num)) String &self))
!(collapse (metta (get-state (ref-num)) Number &self))
!(collapse (metta (get-state (superpose (&snum &sstr))) String &self))
!(collapse (metta (get-state (superpose (&snum &sstr))) Number &self))

; Double cons-atom leaves an unmarked expression in the cell for get-state.
!(collapse (let $s (new-state (cons-atom cons-atom (+ (2 3))))
   (get-state $s)))

; Already-evaluated marked expressions stay values even after equations appear.
!(let $s (new-state (late-foo 1))
   (let $_ (add-atom &self (= (late-foo 1) 42))
     ((get-state $s) (let $r (get-state $s) (pair $r ok)))))
!(let $s (new-state (wrap (late-bar 1)))
   (let $_ (add-atom &self (= (late-bar 1) 99))
     (get-state $s)))

; A captured free variable stays marked while unbound in HE-fixed profiles.
!(let $s (new-state (late-fv $x))
   (let $_ (add-atom &self (= (late-fv 1) 42))
     (get-state $s)))
