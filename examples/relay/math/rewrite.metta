; Compact GSLT-driven equational proof authoring in Relay.
; Run: ./cetta --lang relay --relay-text laws langdef/relay/math/Algebra.module examples/relay/math/rewrite.metta
;
; Reads the authored GSLT presentation directly from &laws, derives proof-carrying
; rewrite rules from its actual laws (without claiming proved confluence), and
; reconstructs explicit Birkhoff proofs independently checked by algebra:check-proof.
!(import! &self algebra)
!(import! &self rewrite)

!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &M   (algebra:theory &mod "StdMonoid"))
!(bind! &DM  (algebra:theory &mod "StdDerivedMonoid"))
!(bind! &MWU (algebra:theory &mod "StdMonoidWithUnit"))
!(bind! &G   (algebra:theory &mod "StdGroup"))
!(bind! &OG  (algebra:theory &mod "StdOppositeGroup"))
!(bind! &AG  (algebra:theory &mod "StdAbelianGroup"))

; Freshly renamed and reversed group presentation (proves zero hardcoded law/op names).
!(bind! &WG
   (algebra:theory
     (algebra:parse-module "Weird"
       "Module Weird {
          Theory WeirdGroup() {
            Empty Exports { Carrier; }
            Terms { E . Carrier ::= \"e\"; Dot . Carrier ::= \"(\" Carrier \".\" Carrier \")\"; Flip . Carrier ::= \"~\" Carrier; }
            Equations {
              \"L1\" . a:Carrier |- a = \"Dot\"(a, \"E\"());
              \"L2\" . a:Carrier, b:Carrier, c:Carrier |- \"Dot\"(a, \"Dot\"(b, c)) = \"Dot\"(\"Dot\"(a, b), c);
              \"L3\" . a:Carrier |- \"E\"() = \"Dot\"(a, \"Flip\"(a));
              \"L4\" . a:Carrier |- a = \"Dot\"(\"E\"(), a);
              \"L5\" . a:Carrier |- \"E\"() = \"Dot\"(\"Flip\"(a), a);
            }
          }
        }")
     "WeirdGroup"))

!(bind! &sM   (rewrite:complete &M 100))
!(bind! &sMWU (rewrite:complete &MWU 200))
!(bind! &sG   (rewrite:complete &G 700))
!(bind! &sOG  (rewrite:complete &OG 700))
!(bind! &sAG  (rewrite:complete &AG 700))
!(bind! &sWG  (rewrite:complete &WG 700))

; 1. Associativity and unit normalization for noncommuting words.
!(bind! &word-nf     (rewrite:normalize &sM (quote (a b c)) (quote (Mult (Mult (Mult One a) (Mult b One)) (Mult One c))) 40))

; 2. Four benchmark identities in four one-line calls (each checked by algebra:check-proof).
!(bind! &unit-unique (rewrite:prove-with &sMWU unit-unique () (quote AltOne) (quote One) 40))
!(bind! &inv-one     (rewrite:prove-with &sG inv-one () (quote (Inv One)) (quote One) 40))
!(bind! &inv-inv     (rewrite:prove-with &sG inv-inv (quote (x)) (quote (Inv (Inv x))) (quote x) 40))
!(bind! &inv-mul     (rewrite:prove-with &sG inv-mul (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 40))

; 3. Permuted ([1,0]), renamed/reversed, Abelian, calculational, and map-synthesis proofs.
!(bind! &opp-invmul  (rewrite:prove-with &sOG opp-inv-mul (quote (x y)) (quote (Inv (OppMult x y))) (quote (OppMult (Inv y) (Inv x))) 40))
!(bind! &weird-invm  (rewrite:prove-with &sWG weird-inv-mul (quote (a b)) (quote (Flip (Dot a b))) (quote (Dot (Flip b) (Flip a))) 40))
!(bind! &ag-neg-add  (rewrite:prove-with &sAG neg-add-comm (quote (x y)) (quote (Neg (Plus x y))) (quote (Plus (Neg x) (Neg y))) 40))
!(bind! &calc-sand   (rewrite:calc &sM unit-sandwich (quote (x)) (quote (Mult (Mult One x) One)) (quote ((By "RightUnit" fwd) (Step x))) 20))
!(bind! &map-dm-m    (rewrite:check-map &DM &M "derived->monoid" (quote (("Elem" "Elem")))
                       (quote ((OpImage "One" () (App "One" ()))
                               (OpImage "Mult" ("x" "y") (App "Mult" ((Var "x") (Var "y")))))) 100))

; 4. Negative controls: noncommutative, absurd, and insufficient fuel.
!(bind! &nc-monoid (rewrite:prove-with &sM bad-comm (quote (x y)) (quote (Mult x y)) (quote (Mult y x)) 40))
!(bind! &nc-group  (rewrite:prove-with &sG bad-invmul (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv x) (Inv y))) 40))
!(bind! &absurd    (rewrite:prove-with &sG absurd (quote (x)) (quote One) (quote x) 40))
!(bind! &low-fuel  (rewrite:prove &G low-fuel (quote (x y)) (quote (Inv (Mult x y))) (quote (Mult (Inv y) (Inv x))) 10))

!(RewriteDemoPositive
   (WordNF     (car-atom &word-nf)     (index-atom &word-nf 1) (index-atom &word-nf 3) (index-atom &word-nf 4))
   (UnitUnique (car-atom &unit-unique) (rewrite:result-stats &unit-unique))
   (InvOne     (car-atom &inv-one)     (rewrite:result-stats &inv-one))
   (InvInv     (car-atom &inv-inv)     (rewrite:result-stats &inv-inv))
   (InvMul     (car-atom &inv-mul)     (rewrite:result-stats &inv-mul))
   (OppInvMul  (car-atom &opp-invmul)  (rewrite:result-stats &opp-invmul))
   (WeirdInvM  (car-atom &weird-invm)  (rewrite:result-stats &weird-invm))
   (AbelianNeg (car-atom &ag-neg-add)  (rewrite:result-stats &ag-neg-add))
   (CalcSand   (car-atom &calc-sand)   (rewrite:result-stats &calc-sand))
   (MapDMtoM   (car-atom &map-dm-m)    (algebra:map-stats &map-dm-m)))

!(RewriteDemoControls
   (NonCommMonoid (car-atom &nc-monoid))
   (NonCommGroup  (car-atom &nc-group))
   (Absurd        (car-atom &absurd))
   (LowFuel       (car-atom &low-fuel)))
