; State the goal once. By names a constructor. Its arguments are
; only the choices that are missing from the result type.
!(import! &self sketch)
!(import! &self vectors (Cons Nil Vec))
!(import! &self lists (cons nil))
!(import! &self occurs (first-at Occurs past-one))
!(import-as! &self mathematics math)

(: Sample (Inductive 0 (Pi f (Pi n Nat Nat) (Sort 0))
   (Constructors (constant-at (Pi k Nat (Sample (fn n Nat k)))))))
!(bind! &m (math:freeze))
!(bind! &target (quote (Occurs Nat zero (cons Nat zero (cons Nat zero (nil Nat))))))
!(sketch:show &m &target (quote (By first-at)))
!(sketch:show &m &target (quote (By past-one)))
!(sketch:show &m &target (quote (By past-one (By first-at))))

; From an existing checked path back to a recipe.
!(let (Described $sig $recipe)
    (sketch:describe &m &target (quote (past-one Nat zero zero (cons Nat zero (nil Nat))
                                      (first-at Nat zero (nil Nat)))))
    $recipe)

; The length index determines how many entries we need, not their values.
!(bind! &one (quote (Vec (Pi n Nat Nat) (succ zero))))
!(sketch:show &m &one (quote (By Cons)))
!(sketch:show &m &one (quote (By Cons (Use (fn n Nat n)) (By Nil))))

; A literal under a binder can be recovered. The bound n cannot escape.
!(sketch:show &m (quote (Sample (fn n Nat zero))) (quote (By constant-at)))
!(sketch:show &m (quote (Sample (fn n Nat n))) (quote (By constant-at)))

; The last question asks for the explicit named judgment and a
; separately replayable proof, not another call to the pretty printer.
!(bind! &packet (sketch:packet &m &target (quote (By past-one (By first-at))) 60000))
!(let (Packet $req (FamilyRead $ids (Readings $t $proof (Judged $sig $query $verdict)))) &packet
     (Read $ids (car-atom $verdict) (car-atom $proof)))
