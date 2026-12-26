; An isolated payload evaluates in a space of its own that lies over the
; program's: it reads the program's declarations and what it adds and removes
; itself.  Each query is asked in a payload; the answers are those of
; hyperon-experimental to the same query in a program of its own.
!(import! &self rhometta)
(: a A)
(: b B)
(: (mk 1) Special)
(: mk (-> Number Made))
(: box (-> $t (Box $t)))
(: tag (-> A Tag))
(: Nil (List $t))
(: Cons (-> $t (List $t) (List $t)))
(: takes (-> Special Yes))
(= (takes $x) taken)
(: takesA (-> (Box A) Yes))
(= (takesA $x) taken)
(: types (-> Atom %Undefined%))
(= (types $x) (collapse (get-type $x)))
(: answers (-> Atom %Undefined%))
(= (answers $query)
   (rhometta:run (rho:par (rho:send (rho:quote rho:nil) (rhometta:eval $query))
                          (rho:recv (rho:quote rho:nil) $answer (rho:drop $answer)))))

; What the program declares holds in the payload, also of an expression.
!(answers (types (box a)))
!(answers ((types (box a)) (types (box a))))
!(answers (types (mk 1)))
!(answers (types (mk 2)))
!(answers (collapse (takes (mk 1))))
!(answers (collapse (takes (mk 2))))
!(answers (collapse (takesA (box a))))
!(answers (collapse (takesA (box b))))

; What the payload adds or removes holds from then on, in the payload.
!(answers (let* (($x (types (box b))) ($u (add-atom &self (: b B2))) ($y (types (box b)))) ($x $y)))
!(answers (let* (($x (types (tag b))) ($u (add-atom &self (: tag (-> B Tag2)))) ($y (types (tag b)))) ($x $y)))
!(answers (let* (($x (types (mk 2))) ($u (add-atom &self (: (mk 2) Two))) ($y (types (mk 2)))) ($x $y)))
!(answers (let* (($x (types (mk 1))) ($u (remove-atom &self (: (mk 1) Special))) ($y (types (mk 1)))) ($x $y)))
!(answers (let* (($x (types (box (mk 1)))) ($u (remove-atom &self (: (mk 1) Special))) ($y (types (box (mk 1))))) ($x $y)))
!(answers (let* (($x (types (Cons a Nil))) ($u (remove-atom &self (: a A))) ($v (add-atom &self (: a B)))
                 ($y (types (Cons a Nil)))) ($x $y)))
!(answers (let* (($x (collapse (takesA (box b)))) ($u (add-atom &self (: b A))) ($y (collapse (takesA (box b)))))
                (quote ($x $y))))
!(answers (let* (($x (collapse (takesA (box a)))) ($u (remove-atom &self (: a A))) ($v (add-atom &self (: a B)))
                 ($y (collapse (takesA (box a)))))
                (quote ($x $y))))

; The program is as it was.
!(types (Cons a Nil))
!(types (box (mk 1)))
!(collapse (takesA (box b)))
