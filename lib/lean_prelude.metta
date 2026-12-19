; The families and the quotient that the kernel's own steps rely on. Before they
; are used, each of their declarations must say what the library says.

; The parameters of a declaration stand for u and v in the statement.
(= (lean:says $keys $type $arity $statement)
   (let* ((true (== $arity (size-atom $keys))) (false (lean:marked Let $type))
          ($env ((Is u (lean:param 0)) (Is v (lean:param 1)))))
     (lean:identical (lean:pending (Parameters $keys) () $type) (lean:statement $env $statement))))

; The declaration NAME has the type that the library gives to STANDARD.
(= (lean:means $name $standard)
   (let* (((Declared $_slot $keys $type $_role) (lean:get &lean:constants $name))
          (($arity $statement) (library:statement $standard)))
     (lean:says $keys $type $arity $statement)))

(= (lean:all-standard $names) (lean:every (|-> ($name) (lean:means $name $name)) $names))

; The number literals need the type of numbers as the library has it.
(= (lean:naturals)
   (case (collapse (lean:get &lean:structures Naturals))
     (((true) true)
      (() (let* (($names (("Nat" "zero") ("Nat" "succ")))
                 (true (lean:all-standard (cons-atom ("Nat") $names)))
                 ((Declared 0 () $_t (FamilyOf $ctors)) (lean:get &lean:constants ("Nat")))
                 (true (== $ctors $names)))
            (lean:put &lean:structures Naturals true))))))

; The quotient requires Eq and a unique constructor, whatever its name is.
(= (lean:eq-family)
   (let* (((Declared 0 $_k $_t (FamilyOf $ctors)) (lean:get &lean:constants ("Eq")))
          (($refl) $ctors) (true (lean:means ("Eq") ("Eq"))))
     (lean:means $refl ("Eq" "refl"))))

(= (lean:quot-signatures)
   (lean:all-standard (("Quot") ("Quot" "mk") ("Quot" "lift") ("Quot" "ind"))))

; An axiom with the name of a standard one must say the same, about the
; same families.
(= (lean:as-standard $name $keys $type)
   (case (collapse (axiom:statement $name))
     ((() true)
      (((Axiom $arity $statement $constructors))
       (case (collapse (let true (lean:says $keys $type $arity $statement)
                         (lean:every (|-> ($c) (lean:only-constructor $c)) $constructors)))
         (((true) true)
          ($_ (lean:refuse "nonstandard-axiom"))))))))

(= (lean:only-constructor $name)
   (let* (((Declared $_0 $_1 $_2 $role) (lean:get &lean:constants $name))
          ((ConstructorOf $family $_np $_nf) $role)
          ((Declared $_3 $_4 $_5 (FamilyOf $ctors)) (lean:get &lean:constants $family))
          (true (== $ctors (cons-atom $name ()))))
     (lean:means $name $name)))

; The right side of a computation rule, as a function. The file does not write the
; one of the quotient.
(= (lean:right-side $recursor $keys $ls $rhs)
   (if (== $rhs Written)
       (lean:statement (lean:meanings (u v) $ls) (library:right-side $recursor))
       (lean:pending (proof:environment $keys $ls) () $rhs)))
