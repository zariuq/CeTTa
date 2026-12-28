; Everyday monoid development in Relay: noncommuting words, additive naturals,
; conservative extension transport, opposite-monoid duality, and false-law refutation.
!(import! &self algebra)
!(import! &self develop (develop))

; 1. Author and parse the monoid fragment directly as a GSLT module.
!(bind! &monoid-mod
   (algebra:parse-module "MonoidWords"
     "Module MonoidWords {
        Theory EmptySet() { Empty Exports { Elem; } }
        Theory Monoid(s: EmptySet) {
          s
          Terms { One . Elem ::= \"1\"; Mult . Elem ::= \"(\" Elem \"*\" Elem \")\"; }
          Equations {
            \"Assoc\" . x:Elem, y:Elem, z:Elem |- \"Mult\"(\"Mult\"(x, y), z) = \"Mult\"(x, \"Mult\"(y, z));
            \"LeftUnit\" . x:Elem |- \"Mult\"(\"One\"(), x) = x;
            \"RightUnit\" . x:Elem |- \"Mult\"(x, \"One\"()) = x;
          }
        }
        Theory DerivedMonoid(m: Monoid) {
          m Equations { \"UnitSandwich\" . x:Elem |- \"Mult\"(\"Mult\"(\"One\"(), x), \"One\"()) = x; }
        }
        Theory CollapsingMonoid(m: Monoid) {
          m Equations { \"Collapse\" . x:Elem, y:Elem |- x = y; }
        }
        Theory CommutativeMonoid(m: Monoid) {
          m
          Replacements {
            [] One . Elem => Zero . Elem ::= \"0\";
            [0, 1] Mult . Elem => Plus . Elem ::= \"(\" Elem \"+\" Elem \")\";
          }
          Equations { \"Comm\" . x:Elem, y:Elem |- \"Plus\"(x, y) = \"Plus\"(y, x); }
        }
        Theory StdMonoid() { Monoid(EmptySet()) }
        Theory StdDerivedMonoid() { DerivedMonoid(Monoid(EmptySet())) }
        Theory StdCollapsingMonoid() { CollapsingMonoid(Monoid(EmptySet())) }
        Theory StdCommutativeMonoid() { CommutativeMonoid(Monoid(EmptySet())) }
      }"))

!(bind! &M (algebra:theory &monoid-mod "StdMonoid"))
!(bind! &DM (algebra:theory &monoid-mod "StdDerivedMonoid"))
!(bind! &COL (algebra:theory &monoid-mod "StdCollapsingMonoid"))
!(bind! &CM (algebra:theory &monoid-mod "StdCommutativeMonoid"))

; 2. Checked theory maps: conservative retraction, additive renaming, self-duality, composition.
!(bind! &retract
   (algebra:check-map &DM &M
     (algebra:rename-map "derived->monoid" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "UnitSandwich"
           (Trans (Axiom "RightUnit" (("x" (App "Mult" ((App "One" ()) (Var "x"))))))
                  (Axiom "LeftUnit" (("x" (Var "x")))))))))))

!(bind! &to-add
   (algebra:check-map &M &CM
     (algebra:rename-map "monoid->comm-monoid" (quote (("Elem" "Elem")))
       (quote (("One" "Zero" ()) ("Mult" "Plus" ("x" "y"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x"))))))))))

!(bind! &opposite
   (algebra:check-map &M &M
     (algebra:rename-map "monoid->opposite" (quote (("Elem" "Elem")))
       (quote (("One" "One" ()) ("Mult" "Mult" ("x" "y") ("y" "x"))))
       (quote (
         (Obligation "Assoc" (Sym (Axiom "Assoc" (("x" (Var "z")) ("y" (Var "y")) ("z" (Var "x"))))))
         (Obligation "LeftUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "LeftUnit" (("x" (Var "x"))))))))))

!(bind! &retract-to-add (algebra:compose-maps "derived->comm-monoid" &retract &to-add))

; 3. Transport the 1-node UnitSandwich axiom into Monoid (3 nodes) and CommutativeMonoid (3 nodes).
!(bind! &sandwich-ax
   (algebra:prove &DM "unit-sandwich" (quote (("x" "Elem")))
     (quote (App "Mult" ((App "Mult" ((App "One" ()) (Var "x"))) (App "One" ()))))
     (quote (Var "x"))
     (quote (Axiom "UnitSandwich" (("x" (Var "x")))))))
!(bind! &sandwich-in-M (algebra:transport &retract &sandwich-ax))
!(bind! &sandwich-in-CM (algebra:transport &retract-to-add &sandwich-ax))
!(bind! &sandwich-in-opp (algebra:transport &opposite &sandwich-in-M))

; 4. Concrete infinite carrier 1: noncommuting words via develop + Relay type:check.
!(new $word-sp
  (let* (($log (develop $word-sp (quote (
           (given (A : Type))
           (data (List (T : Type)) nil (cons T (List T)))
           (append : List A -> List A -> List A)
           (= (append nil $ys) $ys)
           (= (append (cons $x $xs) $ys) (cons $x (append $xs $ys)))
           (theorem append-left (xs : List A) (== (append nil xs) xs))
           (theorem append-right (xs : List A) (== (append xs nil) xs) (induction xs))
           (theorem append-assoc (xs ys zs : List A)
             (== (append (append xs ys) zs) (append xs (append ys zs))) (induction xs))
           (turn : List A -> List A)
           (= (turn nil) nil)
           (= (turn (cons $x $xs)) (append (turn $xs) (cons $x nil)))
           (theorem turn-append (xs ys : List A)
             (== (turn (append xs ys)) (append (turn ys) (turn xs)))
             (induction xs) (using append-right append-assoc))))))
         ($words (Carrier "Words" $word-sp (quote (("One" nil) ("Mult" append)))))
         ($words-add (Carrier "WordsAdd" $word-sp (quote (("Zero" nil) ("Plus" append)))))
         ($model (algebra:check-laws &M $words
                   (quote ((A (Sort 0)))) (quote (List A))
                   (quote (("Assoc" (Ref append-assoc))
                           ("LeftUnit" (Ref append-left))
                           ("RightUnit" (Ref append-right))))))
         ($xy (quote (App "Mult" ((Var "x") (Var "y")))))
         ($env (quote (("x" (cons a nil)) ("y" (cons b nil)))))
         ($ab (algebra:eval $words $env $xy))
         ($ba (algebra:eval-through &opposite $words $env $xy))
         ($ver-sand (algebra:verify-theorem-on-carrier &sandwich-in-M $words
                      (quote (nil (cons a nil) (cons a (cons b nil))))))
         ($no-comm (algebra:refute-model &CM $words-add (quote (nil (cons a nil) (cons b nil)))))
         ($no-collapse (algebra:refute-model &COL $words (quote (nil (cons a nil))))))
    (WordsResult (car-atom $model) (algebra:model-stats $model)
                 $ab $ba (not (== $ab $ba))
                 (algebra:transport-cost &sandwich-in-M)
                 (algebra:theorem-lhs &sandwich-in-opp)
                 $ver-sand $no-comm $no-collapse)))

; 5. Concrete infinite carrier 2: additive naturals via develop + Relay type:check.
!(new $nat-sp
  (let* (($log (develop $nat-sp (quote (
           (known Nat zero (succ Nat))
           (plus : Nat -> Nat -> Nat)
           (= (plus zero $n) $n)
           (= (plus (succ $m) $n) (succ (plus $m $n)))
           (theorem plus-left (n : Nat) (== (plus zero n) n))
           (theorem plus-zero (m : Nat) (== (plus m zero) m) (induction m))
           (theorem plus-succ (m n : Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
           (theorem plus-comm (m n : Nat) (== (plus m n) (plus n m))
             (induction m) (using plus-zero plus-succ))
           (theorem plus-assoc (k m n : Nat)
             (== (plus (plus k m) n) (plus k (plus m n))) (induction k))))))
         ($nats (Carrier "NatAdd" $nat-sp (quote (("Zero" zero) ("Plus" plus)))))
         ($model (algebra:check-laws &CM $nats
                   (quote ()) Nat
                   (quote (("Assoc" (Ref plus-assoc)) ("LeftUnit" (Ref plus-left))
                           ("RightUnit" (Ref plus-zero)) ("Comm" (Ref plus-comm))))))
         ($sum (algebra:eval-through &to-add $nats
                 (quote (("x" (succ (succ zero))) ("y" (succ (succ (succ zero))))))
                 (quote (App "Mult" ((Var "x") (Var "y"))))))
         ($ver-sand (algebra:verify-theorem-on-carrier &sandwich-in-CM $nats
                      (quote (zero (succ zero) (succ (succ zero)))))))
    (NatResult (car-atom $model) (algebra:model-stats $model)
               $sum (algebra:transport-cost &sandwich-in-CM) $ver-sand)))
