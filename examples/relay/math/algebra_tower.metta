; Full GSLT-first algebraic tower in Relay:
; Monoid -> CommutativeMonoid / Group -> AbelianGroup, pushout sharing refusal,
; real group theorems proved from five axioms and transported across checked maps,
; dual-certified Abelian Z3, and non-abelian S3 refuting commutativity.
!(import! &self algebra)
!(import! &self develop (develop))

!(bind! &alg-mod
   (algebra:parse-module "Algebra"
     "Module Algebra {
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
        Theory MonoidWithUnit(m: Monoid) {
          m Terms { AltOne . Elem ::= \"e\"; }
          Equations {
            \"AltLeftUnit\" . x:Elem |- \"Mult\"(\"AltOne\"(), x) = x;
            \"AltRightUnit\" . x:Elem |- \"Mult\"(x, \"AltOne\"()) = x;
          }
        }
        Theory CommutativeMonoid(m: Monoid) {
          m
          Replacements {
            [] One . Elem => Zero . Elem ::= \"0\";
            [0, 1] Mult . Elem => Plus . Elem ::= \"(\" Elem \"+\" Elem \")\";
          }
          Equations { \"Comm\" . x:Elem, y:Elem |- \"Plus\"(x, y) = \"Plus\"(y, x); }
        }
        Theory CommutativeMonoidWithUnit(c: CommutativeMonoid) {
          c Terms { AltZero . Elem ::= \"z\"; }
          Equations {
            \"AltLeftUnit\" . x:Elem |- \"Plus\"(\"AltZero\"(), x) = x;
            \"AltRightUnit\" . x:Elem |- \"Plus\"(x, \"AltZero\"()) = x;
          }
        }
        Theory Group(m: Monoid) {
          m Terms { Inv . Elem ::= \"inv(\" Elem \")\"; }
          Equations {
            \"LeftInv\" . x:Elem |- \"Mult\"(\"Inv\"(x), x) = \"One\"();
            \"RightInv\" . x:Elem |- \"Mult\"(x, \"Inv\"(x)) = \"One\"();
          }
        }
        Theory AbelianGroup(g: Group, c: CommutativeMonoid) {
          g
          Replacements {
            [] One . Elem => Zero . Elem ::= \"0\";
            [0, 1] Mult . Elem => Plus . Elem ::= \"(\" Elem \"+\" Elem \")\";
            [0] Inv . Elem => Neg . Elem ::= \"(\" \"-\" Elem \")\";
          }
          \\/ c
        }
        Theory Rig(add: CommutativeMonoid, mult: Monoid) {
          { add \\/ mult }
          Equations {
            \"DistribL\" . x:Elem, y:Elem, z:Elem |- \"Mult\"(x, \"Plus\"(y, z)) = \"Plus\"(\"Mult\"(x, y), \"Mult\"(x, z));
          }
        }
        Theory StdMonoid() { Monoid(EmptySet()) }
        Theory StdMonoidWithUnit() { MonoidWithUnit(Monoid(EmptySet())) }
        Theory StdCommutativeMonoidWithUnit() { CommutativeMonoidWithUnit(CommutativeMonoid(Monoid(EmptySet()))) }
        Theory StdGroup() { Group(Monoid(EmptySet())) }
        Theory StdAbelianGroup() {
          let s = EmptySet() in (let m = Monoid(s) in (AbelianGroup(Group(m), CommutativeMonoid(m))))
        }
        Theory BadSharedRing() {
          let s = EmptySet() in (let m = Monoid(s) in (Rig(CommutativeMonoid(m), m)))
        }
      }"))

!(bind! &M (algebra:theory &alg-mod "StdMonoid"))
!(bind! &MWU (algebra:theory &alg-mod "StdMonoidWithUnit"))
!(bind! &CMWU (algebra:theory &alg-mod "StdCommutativeMonoidWithUnit"))
!(bind! &G (algebra:theory &alg-mod "StdGroup"))
!(bind! &AG (algebra:theory &alg-mod "StdAbelianGroup"))
!(bind! &BAD (algebra:theory &alg-mod "BadSharedRing"))

; 1. Prove theorems once in the base theories.
!(bind! &unit-unique
   (algebra:prove &MWU "unit-unique" (quote ())
     (quote (App "AltOne" ())) (quote (App "One" ()))
     (quote (Trans (Sym (Axiom "LeftUnit" (("x" (App "AltOne" ())))))
                   (Axiom "AltRightUnit" (("x" (App "One" ()))))))))

!(bind! &inv-one
   (algebra:prove &G "inv-one" (quote ())
     (quote (App "Inv" ((App "One" ())))) (quote (App "One" ()))
     (quote (Trans (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "One" ())))))))
                   (Axiom "LeftInv" (("x" (App "One" ()))))))))

!(bind! &inv-inv
   (algebra:prove &G "inv-inv" (quote (("x" "Elem")))
     (quote (App "Inv" ((App "Inv" ((Var "x")))))) (quote (Var "x"))
     (algebra:chain (quote (
       (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "Inv" ((Var "x")))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Inv" ((Var "x"))))))
                     (Sym (Axiom "LeftInv" (("x" (Var "x")))))))
       (Sym (Axiom "Assoc" (("x" (App "Inv" ((App "Inv" ((Var "x"))))))
                            ("y" (App "Inv" ((Var "x")))) ("z" (Var "x")))))
       (Cong "Mult" ((Axiom "LeftInv" (("x" (App "Inv" ((Var "x")))))) (Refl (Var "x"))))
       (Axiom "LeftUnit" (("x" (Var "x")))))))))

!(bind! &inv-mul
   (algebra:prove &G "inv-mul" (quote (("x" "Elem") ("y" "Elem")))
     (quote (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
     (quote (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x"))))))
     (algebra:chain (quote (
       (Sym (Axiom "RightUnit" (("x" (App "Inv" ((App "Mult" ((Var "x") (Var "y")))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Sym (Axiom "RightInv" (("x" (Var "x")))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Sym (Axiom "RightUnit" (("x" (Var "x")))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Cong "Mult" ((Refl (Var "x")) (Sym (Axiom "RightInv" (("x" (Var "y")))))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Cong "Mult" ((Sym (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (App "Inv" ((Var "y")))))))
                                   (Refl (App "Inv" ((Var "x"))))))))
       (Cong "Mult" ((Refl (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                     (Axiom "Assoc" (("x" (App "Mult" ((Var "x") (Var "y"))))
                                     ("y" (App "Inv" ((Var "y")))) ("z" (App "Inv" ((Var "x"))))))))
       (Sym (Axiom "Assoc" (("x" (App "Inv" ((App "Mult" ((Var "x") (Var "y"))))))
                            ("y" (App "Mult" ((Var "x") (Var "y"))))
                            ("z" (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x")))))))))
       (Cong "Mult" ((Axiom "LeftInv" (("x" (App "Mult" ((Var "x") (Var "y"))))))
                     (Refl (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x"))))))))
       (Axiom "LeftUnit" (("x" (App "Mult" ((App "Inv" ((Var "y"))) (App "Inv" ((Var "x")))))))))))))

; 2. Checked theory maps and theorem transport.
!(bind! &mwu->cmwu
   (algebra:check-map &MWU &CMWU
     (algebra:rename-map "unit-monoid->comm-unit-monoid" (quote (("Elem" "Elem")))
       (quote (("One" "Zero" ()) ("Mult" "Plus" ("x" "y")) ("AltOne" "AltZero" ())))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "AltLeftUnit" (Axiom "AltLeftUnit" (("x" (Var "x")))))
         (Obligation "AltRightUnit" (Axiom "AltRightUnit" (("x" (Var "x"))))))))))

!(bind! &g->ag
   (algebra:check-map &G &AG
     (algebra:rename-map "group->abelian-group" (quote (("Elem" "Elem")))
       (quote (("One" "Zero" ()) ("Mult" "Plus" ("x" "y")) ("Inv" "Neg" ("x"))))
       (quote (
         (Obligation "Assoc" (Axiom "Assoc" (("x" (Var "x")) ("y" (Var "y")) ("z" (Var "z")))))
         (Obligation "LeftUnit" (Axiom "LeftUnit" (("x" (Var "x")))))
         (Obligation "RightUnit" (Axiom "RightUnit" (("x" (Var "x")))))
         (Obligation "LeftInv" (Axiom "LeftInv" (("x" (Var "x")))))
         (Obligation "RightInv" (Axiom "RightInv" (("x" (Var "x"))))))))))

!(bind! &zero-unique (algebra:transport &mwu->cmwu &unit-unique))
!(bind! &neg-inv-ag (algebra:transport &g->ag &inv-inv))
!(bind! &neg-add-rev-ag (algebra:transport &g->ag &inv-mul))

; Combine the transported proof of -(x + y) = (-y) + (-x) with Comm in AbelianGroup
; to get -(x + y) = (-x) + (-y).
!(bind! &neg-add-comm-ag
   (algebra:prove &AG "neg-add-comm" (quote (("x" "Elem") ("y" "Elem")))
     (quote (App "Neg" ((App "Plus" ((Var "x") (Var "y"))))))
     (quote (App "Plus" ((App "Neg" ((Var "x"))) (App "Neg" ((Var "y"))))))
     (Trans (algebra:theorem-proof &neg-add-rev-ag)
            (quote (Axiom "Comm" (("x" (App "Neg" ((Var "y"))))
                                  ("y" (App "Neg" ((Var "x"))))))))))

!(TowerTransport
   (car-atom &BAD)
   (algebra:theorem-lhs &zero-unique) (algebra:theorem-rhs &zero-unique)
   (algebra:transport-cost &neg-inv-ag)
   (algebra:transport-cost &neg-add-rev-ag)
   (car-atom &neg-add-comm-ag) (algebra:theorem-nodes &neg-add-comm-ag))

; 3. Non-abelian concrete Group S3 = C3 |> C2 (exhaustive closure + laws; refutes AbelianGroup).
!(new $s3-sp
  (let* (($_ (add-atom $s3-sp (quote (= (rot-add r0 $b) $b))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r0) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r1) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r1 r2) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r0) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r1) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-add r2 r2) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r0) r0))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r1) r2))))
         ($_ (add-atom $s3-sp (quote (= (rot-neg r2) r1))))
         ($_ (add-atom $s3-sp (quote (= (rot-sub $a $b) (rot-add $a (rot-neg $b))))))
         ($_ (add-atom $s3-sp (quote (= (flip-not keep) swap))))
         ($_ (add-atom $s3-sp (quote (= (flip-not swap) keep))))
         ($_ (add-atom $s3-sp (quote (= (s3-mul (perm $a keep) (perm $b $f)) (perm (rot-add $a $b) $f)))))
         ($_ (add-atom $s3-sp (quote (= (s3-mul (perm $a swap) (perm $b $f)) (perm (rot-sub $a $b) (flip-not $f))))))
         ($_ (add-atom $s3-sp (quote (= (s3-inv (perm $a keep)) (perm (rot-neg $a) keep)))))
         ($_ (add-atom $s3-sp (quote (= (s3-inv (perm $a swap)) (perm $a swap)))))
         ($dom (quote ((perm r0 keep) (perm r1 keep) (perm r2 keep)
                       (perm r0 swap) (perm r1 swap) (perm r2 swap))))
         ($s3 (Carrier "S3" $s3-sp (quote (("One" (perm r0 keep)) ("Mult" s3-mul) ("Inv" s3-inv)))))
         ($s3-add (Carrier "S3Add" $s3-sp (quote (("Zero" (perm r0 keep)) ("Plus" s3-mul) ("Neg" s3-inv)))))
         ($chk-g (algebra:check-finite-model &G $s3 $dom))
         ($chk-ag (algebra:check-finite-model &AG $s3-add $dom))
         ($ver-inv-mul (algebra:verify-theorem-on-carrier &inv-mul $s3 $dom)))
    (S3Result (car-atom $chk-g) (algebra:model-stats $chk-g) $ver-inv-mul $chk-ag)))

; 4. Dual-certified AbelianGroup Z3 (BOTH develop+type:check AND exhaustive finite model check).
!(new $z3-sp
  (let* (($log (develop $z3-sp (quote (
           (data Z3 z0 z1 z2)
           (step3 : Z3 -> Z3)
           (= (step3 z0) z1) (= (step3 z1) z2) (= (step3 z2) z0)
           (add3 : Z3 -> Z3 -> Z3)
           (= (add3 z0 $y) $y) (= (add3 z1 $y) (step3 $y)) (= (add3 z2 $y) (step3 (step3 $y)))
           (neg3 : Z3 -> Z3)
           (= (neg3 z0) z0) (= (neg3 z1) z2) (= (neg3 z2) z1)
           (theorem step3-cube (y : Z3) (== (step3 (step3 (step3 y))) y) (induction y))
           (theorem add3-left (x : Z3) (== (add3 z0 x) x))
           (theorem add3-right (x : Z3) (== (add3 x z0) x) (induction x))
           (theorem add3-z1-r (x : Z3) (== (add3 x z1) (step3 x)) (induction x))
           (theorem add3-z2-r (x : Z3) (== (add3 x z2) (step3 (step3 x))) (induction x))
           (theorem add3-step-l (x y : Z3) (== (add3 (step3 x) y) (step3 (add3 x y)))
             (induction x) (using step3-cube))
           (theorem add3-assoc (x y z : Z3)
             (== (add3 (add3 x y) z) (add3 x (add3 y z))) (induction x) (using add3-step-l))
           (theorem add3-comm (x y : Z3)
             (== (add3 x y) (add3 y x)) (induction x) (using add3-right add3-z1-r add3-z2-r))
           (theorem add3-neg-l (x : Z3) (== (add3 (neg3 x) x) z0) (induction x))
           (theorem add3-neg-r (x : Z3) (== (add3 x (neg3 x)) z0) (induction x))))))
         ($dom (quote (z0 z1 z2)))
         ($z3 (Carrier "Z3" $z3-sp (quote (("Zero" z0) ("Plus" add3) ("Neg" neg3)))))
         ($fin (algebra:check-finite-model &AG $z3 $dom))
         ($prf (algebra:check-laws &AG $z3 (quote ()) Z3
                 (quote (("Assoc" (Ref add3-assoc)) ("LeftUnit" (Ref add3-left))
                         ("RightUnit" (Ref add3-right)) ("LeftInv" (Ref add3-neg-l))
                         ("RightInv" (Ref add3-neg-r)) ("Comm" (Ref add3-comm))))))
         ($ver-rev (algebra:verify-theorem-on-carrier &neg-add-rev-ag $z3 $dom))
         ($ver-comm (algebra:verify-theorem-on-carrier &neg-add-comm-ag $z3 $dom)))
    (Z3Result (car-atom $fin) (algebra:model-stats $fin)
              (car-atom $prf) (algebra:model-stats $prf)
              $ver-rev $ver-comm)))
