; The families and the quotient that the kernel's own steps rely on. Before they
; are used, each of their declarations must say what the library says.

; The parameters of a declaration stand for u and v in the statement.
(= (lean:says $keys $type $arity $statement)
   (let* ((true (== $arity (size-atom $keys))) (false (lean:marked Let $type))
          ($u (lean:param 0)) ($q (if (lean:features) (lean:max (lean:succ (lean:zero)) $u) $u))
          ($env ((Is u $u) (Is v (lean:param 1)) (Is QuotLevel $q))))
     (lean:identical (lean:pending (Parameters $keys) () $type) (lean:statement $env $statement))))

; The declaration NAME has the type that the library gives to STANDARD.
(= (lean:means $name $standard)
   (let* (((Declared $keys $type $_role) (lean:get &lean:constants $name))
          (($arity $statement) (library:statement $standard)))
     (lean:says $keys $type $arity $statement)))

(= (lean:all-standard $names) (lean:every (|-> ($name) (lean:means $name $name)) $names))

; The number literals need the type of numbers as the library has it.
(= (lean:naturals)
   (case (collapse (lean:get &lean:structures Naturals))
     (((true) true)
      (() (let* (($names (("Nat" "zero") ("Nat" "succ")))
                 (true (lean:all-standard (cons-atom ("Nat") $names)))
                 ((Declared () $_t (FamilyOf $ctors)) (lean:get &lean:constants ("Nat")))
                 (true (== $ctors $names)))
            (lean:put &lean:structures Naturals true))))))

; The quotient requires Eq and a unique constructor, whatever its name is.
(= (lean:eq-family)
   (let* (((Declared $_k $_t (FamilyOf $ctors)) (lean:get &lean:constants ("Eq")))
          (($refl) $ctors) (true (lean:means ("Eq") ("Eq"))))
     (lean:means $refl ("Eq" "refl"))))

(= (lean:quot-signatures)
   (lean:all-standard (("Quot") ("Quot" "mk") ("Quot" "lift") ("Quot" "ind"))))

; An axiom with the name of a standard one must say the same, about the
; same families.
(= (lean:as-standard $name $keys $type)
   (case (collapse (axiom:statement $name))
     ((() true)
      (((Axiom $arity $statement $needed))
       (case (collapse (let true (lean:says $keys $type $arity $statement)
                         (lean:every (|-> ($what) (lean:installed $what)) $needed)))
         (((true) true)
          ($_ (lean:refuse "nonstandard-axiom"))))))))

(= (lean:installed $what)
   (case $what
     ((Equality (lean:eq-family))
      (Quotient (lean:quot-signatures))
      ((Inductive $name)
       (let* (((Inductive $_np $_ni $_rec $names) (library:inductive $name))
              ((Declared $_keys $_type (FamilyOf $ctors)) (lean:get &lean:constants $name))
              (true (== $ctors $names)))
         (lean:all-standard (cons-atom $name $names)))))))

; The right side of a computation rule, as a function. The file does not write the
; one of the quotient.
(= (lean:right-side $recursor $keys $ls $rhs)
   (if (== $rhs Written)
       (lean:statement (lean:meanings (u v) $ls) (lean:written-rule $recursor))
       (lean:pending (proof:environment $keys $ls) () $rhs)))

; The right side of the rule of Quot.lift as a function, which the file does not write.
(= (lean:written-rule ("Quot" "lift"))
   (quote (fun A (Sort u) (fun r (all x A (all y A Prop))
            (fun B (Sort v) (fun f (all a A B)
              (fun h (all a A (all b A (all e (r a b) ((at Eq (v)) B (f a) (f b)))))
                (fun a A (f a)))))))))
