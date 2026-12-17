; The two interfaces that depend on the shape of an installed family.
; Compare each signature as a scoped term, before using any equations
; about its inhabitants. A binder name is only a display label.
(= (lean:arrow $a $b) (Pi () $a (|-> ($_x) $b)))
(= (lean:relation $a)
   (lean:arrow $a (lean:arrow $a (Sort (lean:zero)))))

(= (lean:signature-is $db $type $params $expected)
   (let false (lean:annotated $db $type)
     (lean:same (Job $db ()) 0 (lean:pending (Parameters $params) () $type) $expected)))

; Nat : Type, with constructors zero : Nat and succ : Nat → Nat.
(= (lean:nat-family $db)
   (let* (((Declared 0 () $t (FamilyOf (("Nat" "zero") ("Nat" "succ"))))
           (lean:get $db Earlier ("Nat")))
          ((Declared 0 () $z (ConstructorOf ("Nat"))) (lean:get $db Earlier ("Nat" "zero")))
          ((Declared 0 () $s (ConstructorOf ("Nat"))) (lean:get $db Earlier ("Nat" "succ")))
          ($nat (lean:instance $db ("Nat") ()))
          (true (lean:signature-is $db $t () (Sort (lean:succ (lean:zero)))))
          (true (lean:signature-is $db $z () $nat)))
     (lean:signature-is $db $s () (lean:arrow $nat $nat))))

(= (lean:naturals $db)
   (case (collapse (lean:get $db Ready Naturals))
     (((true) true)
      (() (let true (lean:nat-family $db) (lean:put $db Ready Naturals true))))))

; The quotient requires Eq and a unique reflexivity constructor.
; The constructor's type determines its role, including its arguments.
(= (lean:eq-family $db)
   (let* (((Declared 0 ($key) $type (FamilyOf ($name))) (lean:get $db Earlier ("Eq")))
          ((Declared 0 $keys $refl (ConstructorOf ("Eq"))) (lean:get $db Earlier $name))
          (true (> (size-atom $keys) 0))
          ($u (lean:param 0))
          ($eq (lean:instance $db ("Eq") ($u)))
          ($relation (Pi ("α") (Sort $u) lean:relation))
          ($diagonal (Pi ("α") (Sort $u) (|-> ($a)
                       (Pi ("x") $a (|-> ($x) (App (App (App $eq $a) $x) $x))))))
          (true (lean:signature-is $db $type ($key) $relation)))
     (lean:signature-is $db $refl $keys $diagonal)))

; All four declarations take a type and a binary relation on it.
(= (lean:quot-prefix $u $rest)
   (Pi ("α") (Sort $u) (|-> ($a)
     (Pi ("r") (lean:relation $a) (|-> ($r) ($rest $a $r))))))

(= (lean:respects $eq $a $r $b $f)
   (Pi ("x") $a (|-> ($x)
     (Pi ("y") $a (|-> ($y)
       (lean:arrow (App (App $r $x) $y)
                   (App (App (App $eq $b) (App $f $x)) (App $f $y))))))))

(= (lean:lift-type $u $v $eq $quot)
   (lean:quot-prefix $u (|-> ($a $r)
     (Pi ("β") (Sort $v) (|-> ($b)
       (Pi ("f") (lean:arrow $a $b) (|-> ($f)
         (lean:arrow (lean:respects $eq $a $r $b $f)
                     (lean:arrow (App (App $quot $a) $r) $b)))))))))

(= (lean:ind-type $u $quot $mk)
   (lean:quot-prefix $u (|-> ($a $r)
     (let $q (App (App $quot $a) $r)
       (Pi ("p") (lean:arrow $q (Sort (lean:zero))) (|-> ($p)
         (lean:arrow
           (Pi ("x") $a (|-> ($x) (App $p (App (App (App $mk $a) $r) $x))))
           (Pi ("q") $q (|-> ($y) (App $p $y))))))))))

(= (lean:quot-signature $db $name $expected)
   (let (Declared 0 $keys $type $_role) (lean:get $db Earlier $name)
     (lean:signature-is $db $type $keys $expected)))

(= (lean:quot-signatures $db)
   (let* (($u (lean:param 0)) ($v (lean:param 1))
          ($eq (lean:instance $db ("Eq") ($v)))
          ($quot (lean:instance $db ("Quot") ($u)))
          ($mk (lean:instance $db ("Quot" "mk") ($u)))
          (true (lean:quot-signature $db ("Quot")
                  (lean:quot-prefix $u (|-> ($_a $_r) (Sort $u)))))
          (true (lean:quot-signature $db ("Quot" "mk")
                  (lean:quot-prefix $u (|-> ($a $r) (lean:arrow $a (App (App $quot $a) $r))))))
          (true (lean:quot-signature $db ("Quot" "lift") (lean:lift-type $u $v $eq $quot))))
     (lean:quot-signature $db ("Quot" "ind") (lean:ind-type $u $quot $mk))))
