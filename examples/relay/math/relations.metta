; Finite relations as a concrete noncommutative rig in Relay.
; Run: ./cetta --quiet --lang relay --relay-text laws langdef/relay/math/Algebra.module examples/relay/math/relations.metta
;
; Subrelations of the 2-point reflexive order {(0,0), (0,1), (1,1)} are
; encoded as (Rel r00 r01 r11) with bits in {0, 1}, under union (Plus),
; diagrammatic relational composition (Mult), empty (Zero), and diagonal (One).
; The 6-element subrig {r11 <= r00} cuts StdRig finite-model checks from 2,290
; (all 8 subrelations) to 1,010 while keeping two ordered steps and their
; optional-bypass versions mutually distinct (5 elements is the minimum with
; diagonal unit at 607 checks, where optional bypass absorbs into the step).
!(import! &self algebra)
!(import! &self rewrite)

!(bind! &mod (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &rig (algebra:instance-theory &mod "StdRig"))
!(bind! &cm  (algebra:theory &mod "StdCommutativeMonoid"))

(= (bor 0 0) 0) (= (bor 0 1) 1) (= (bor 1 0) 1) (= (bor 1 1) 1)
(= (band 0 0) 0) (= (band 0 1) 0) (= (band 1 0) 0) (= (band 1 1) 1)

(= (rel-union (Rel $a $b $c) (Rel $d $e $f))
   (Rel (bor $a $d) (bor $b $e) (bor $c $f)))
(= (rel-comp (Rel $a $b $c) (Rel $d $e $f))
   (Rel (band $a $d) (bor (band $a $e) (band $b $f)) (band $c $f)))

!(bind! &rels (Carrier "OrderRel2" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1))
           ("Plus" rel-union) ("Mult" rel-comp)))))
!(bind! &comp-as-comm (Carrier "RelCompAsComm" &self
   (quote (("Zero" (Rel 1 0 1)) ("Plus" rel-comp)))))
!(bind! &union-as-mult (Carrier "UnionAsMult" &self
   (quote (("Zero" (Rel 0 0 0)) ("One" (Rel 1 0 1))
           ("Plus" rel-union) ("Mult" rel-union)))))

; 6-element faithful subrig of the 2-point reflexive order (r11 <= r00):
; empty={}, stay0={(0,0)}, step={(0,1)}, from0={(0,0),(0,1)}, diag=Delta, order=<=.
!(bind! &dom6 (quote ((Rel 0 0 0) (Rel 1 0 0) (Rel 0 1 0)
                      (Rel 1 1 0) (Rel 1 0 1) (Rel 1 1 1))))

; Generic StdRig derivation: optional step (x + 1) * y = (x * y) + y,
; plus the opposite-rig map opp-rig : StdRig -> StdRig and its transported dual.
!(bind! &rules (rewrite:complete &rig 200))
!(bind! &opt-then
   (rewrite:prove-with &rules opt-then (quote (x y))
     (quote (Mult (Plus x One) y)) (quote (Plus (Mult x y) y)) 40))
!(bind! &opp
   (rewrite:check-map &rig &rig "opp-rig" (quote (("Elem" "Elem")))
     (quote ((OpImage "Zero" () (App "Zero" ()))
             (OpImage "One"  () (App "One" ()))
             (OpImage "Plus" ("x" "y") (App "Plus" ((Var "x") (Var "y"))))
             (OpImage "Mult" ("x" "y") (App "Mult" ((Var "y") (Var "x")))))) 200))

; Two ordered steps: x = step (0->1), y = stay0 (guard at 0).
; Forward x ; y = empty; reversed y ; x = step.
; With optional bypass (+ 1): forward (x + 1) ; y = stay0; reversed y ; (x + 1) = from0.
!(let* (((RewriteProved $thm $rstats) &opt-then)
        ((CheckedProof $pt $pc $pl $pr $pp $pnodes)
           (algebra:check-proof &rig (algebra:theorem-ctx $thm)
             (algebra:theorem-lhs $thm) (algebra:theorem-rhs $thm)
             (algebra:theorem-proof $thm)))
        ((CheckedMap $mn $ms $md $msm $mom $mobls $mcap) &opp)
        ((TransportedTheorem $dn $dm $dt $dc $dl $dr $dp $dcost)
           (algebra:transport &opp $thm))
        ((CheckedFiniteModel $theory $table $mstats)
           (algebra:check-finite-model &rig &rels &dom6))
        ($steps (quote (("x" (Rel 0 1 0)) ("y" (Rel 1 0 0)))))
        ($seq (rewrite:term &rig $pc (quote (Mult x y))))
        ((ModelRefuted $ct $cc $claw $cenv $cl $cr)
           (algebra:check-finite-model &cm &comp-as-comm &dom6))
        ((ModelRefuted $ut $uc $ulaw $uenv $ul $ur)
           (algebra:check-finite-model &rig &union-as-mult &dom6)))
   (Relations
     $mstats
     (Proof $pnodes $mcap $dcost)
     (Steps (Forward (algebra:eval $table $steps $seq))
            (Reversed (algebra:eval-through &opp $table $steps $seq)))
     (OptionalStep
       (Forward  (algebra:eval $table $steps $pl)
                 (algebra:eval $table $steps $pr))
       (Reversed (algebra:eval-through &opp $table $steps $pl)
                 (algebra:eval $table $steps $dr)))
     (Controls
       (NoComm  $claw $cl $cr)
       (BadMult $ulaw $ul $ur))))
