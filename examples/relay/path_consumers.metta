; Two consumers sharing one small-type equality p : Id (Sort 0) Nat Nat.
; Consumer 1 (cast-small) uses p as-is at Sort 0 on executable Nat data.
; Consumer 2 (Audit) widens the same p to Sort 2 via explicit J, and its
; dependent result type Audit A B w carries both the transported value
; and a 2-cell loop witness whose type depends on w.
; Comparing a direct route (Sort 0 -> Sort 2) with a staged route through
; an intermediate universe (Sort 0 -> Sort 1 -> Sort 2) separates
; definitional conversion from propositional agreement (via J).
!(import! &self path)

; Consumer 1: uses p : Id (Sort 0) A B directly at its small carrier.
(: cast-small (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Pi x A B))))
  (fn A (fn B (fn p (fn x
    (J (Sort 0) A (fn C (Sort 0) (fn q (Id (Sort 0) A C) C)) x B p)))))))

; Two explicit J routes widening a small equality from Sort 0 to Sort 2.
(: lift-direct (Definition
  (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 0) x y) (Id (Sort 2) x y))))
  (fn x (fn y (fn p
    (J (Sort 0) x (fn z (Sort 0) (fn q (Id (Sort 0) x z) (Id (Sort 2) x z)))
      (Refl x) y p))))))

(: lift-01 (Definition
  (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 0) x y) (Id (Sort 1) x y))))
  (fn x (fn y (fn p
    (J (Sort 0) x (fn z (Sort 0) (fn q (Id (Sort 0) x z) (Id (Sort 1) x z)))
      (Refl x) y p))))))

(: lift-12 (Definition
  (Pi x (Sort 1) (Pi y (Sort 1) (Pi p (Id (Sort 1) x y) (Id (Sort 2) x y))))
  (fn x (fn y (fn p
    (J (Sort 1) x (fn z (Sort 1) (fn q (Id (Sort 1) x z) (Id (Sort 2) x z)))
      (Refl x) y p))))))

(: lift-staged (Definition
  (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 0) x y) (Id (Sort 2) x y))))
  (fn x (fn y (fn p (Ref lift-12 x y (Ref lift-01 x y p)))))))

; Propositional 2-cell coherence between the direct and staged routes.
(: routes-agree (Definition
  (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 0) x y)
    (Id (Id (Sort 2) x y) (Ref lift-direct x y p) (Ref lift-staged x y p)))))
  (fn x (fn y (fn p
    (J (Sort 0) x
      (fn z (Sort 0) (fn q (Id (Sort 0) x z)
        (Id (Id (Sort 2) x z) (Ref lift-direct x z q) (Ref lift-staged x z q))))
      (Refl (Refl x)) y p))))))

; Consumer 2 family: indexed by the widened path w : Id (Sort 2) A B
; (lives in Sort 3 because Id (Sort 2) A B : Sort 3).
(: Audit (Inductive 2
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi w (Id (Sort 2) A B) (Sort 3))))
  (Constructors
    (seal (Pi A (Sort 0) (Pi B (Sort 0) (Pi w (Id (Sort 2) A B)
      (Pi val B
        (Pi loop (Id (Id (Sort 2) A B) w w)
          (Audit A B w))))))))))

; Dependent transport of Audit across a 2-cell equality between widened paths.
(: transport-audit (Definition
  (Pi A (Sort 0) (Pi B (Sort 0)
    (Pi w1 (Id (Sort 2) A B) (Pi w2 (Id (Sort 2) A B)
      (Pi eq (Id (Id (Sort 2) A B) w1 w2)
        (Pi a (Audit A B w1) (Audit A B w2)))))))
  (fn A (fn B (fn w1 (fn w2 (fn eq (fn a
    (J (Id (Sort 2) A B) w1
      (fn w (Id (Sort 2) A B) (fn h (Id (Id (Sort 2) A B) w1 w) (Audit A B w)))
      a w2 eq)))))))))

; Dependent consumers of Audit via IndG.
(: audit-val (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi w (Id (Sort 2) A B) (Pi a (Audit A B w) B))))
  (fn A (fn B (fn w (fn a
    (IndG Audit (Params A B) (fn u (fn r B))
      (Cases (Case seal (fn u (fn v (fn l v)))))
      (Indices w) a)))))))

(: audit-loop (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi w (Id (Sort 2) A B)
    (Pi a (Audit A B w) (Id (Id (Sort 2) A B) w w)))))
  (fn A (fn B (fn w (fn a
    (IndG Audit (Params A B) (fn u (fn r (Id (Id (Sort 2) A B) u u)))
      (Cases (Case seal (fn u (fn v (fn l l)))))
      (Indices w) a)))))))

; Combine both consumers on the same shared p: direct, staged, and
; retargeted (direct transported to the staged index via routes-agree).
(: run-direct (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Pi x A
    (Audit A B (Ref lift-direct A B p))))))
  (fn A (fn B (fn p (fn x
    (seal A B (Ref lift-direct A B p)
          (Ref cast-small A B p x)
          (Refl (Ref lift-direct A B p)))))))))

(: run-staged (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Pi x A
    (Audit A B (Ref lift-staged A B p))))))
  (fn A (fn B (fn p (fn x
    (seal A B (Ref lift-staged A B p)
          (Ref cast-small A B p x)
          (Refl (Ref lift-staged A B p)))))))))

(: retarget-staged (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Pi x A
    (Audit A B (Ref lift-staged A B p))))))
  (fn A (fn B (fn p (fn x
    (Ref transport-audit A B
      (Ref lift-direct A B p)
      (Ref lift-staged A B p)
      (Ref routes-agree A B p)
      (Ref run-direct A B p x))))))))

; Propositional agreement of retarget-staged and run-staged directly via J on p
; at the dependent result type Audit A B (lift-staged A B p).
(: consumers-agree (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi p (Id (Sort 0) A B) (Pi x A
    (Id (Audit A B (Ref lift-staged A B p))
        (Ref retarget-staged A B p x)
        (Ref run-staged A B p x))))))
  (fn A (fn B (fn p (fn x
    (J (Sort 0) A
      (fn C (Sort 0) (fn q (Id (Sort 0) A C)
        (Id (Audit A C (Ref lift-staged A C q))
            (Ref retarget-staged A C q x)
            (Ref run-staged A C q x))))
      (Refl (seal A A (Refl A) x (Refl (Refl A))))
      B p)))))))

(= (recheck-at $term $target)
  (case (type:normal (Ann $target $term))
    (((Normal $_nt $val)
      (case (type:check $val $target)
        (((Checked $_rt) (Preserved $val))
         ($bad (LostCheck $bad)))))
     ($err (Refused $err)))))

(= (body-head $site)
  (case (scope:view $site)
    (((Children ($op $dom $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-head $body) (scope:view $op)))
     ((Children ($op $body))
      (if (== (scope:view $op) (Leaf Lam)) (body-head $body) (scope:view $op)))
     ((Children $parts) (scope:view (car-atom $parts)))
     ($leaf $leaf))))

(= (verdict $res) (case $res (((Rejected $why $_q) (Rejected $why)) ($other (car-atom $other)))))

; 1. Both consumers share p : Id (Sort 0) Nat Nat; result types depend
;    on the widened proof, and retargeted/extracted forms stay neutral on open p.
!(bind! &t-direct (quote (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Audit Nat Nat (Ref lift-direct Nat Nat p))))))
!(bind! &t-staged (quote (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat (Audit Nat Nat (Ref lift-staged Nat Nat p))))))
!(let* (($t-loop (quote (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat
                   (Id (Id (Sort 2) Nat Nat) (Ref lift-staged Nat Nat p) (Ref lift-staged Nat Nat p))))))
        ((Preserved $vd) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-direct Nat Nat p n)))) &t-direct))
        ((Preserved $vs) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-staged Nat Nat p n)))) &t-staged))
        ((Preserved $vr) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref retarget-staged Nat Nat p n)))) &t-staged))
        ((Preserved $vl) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat
                            (Ref audit-loop Nat Nat (Ref lift-staged Nat Nat p) (Ref retarget-staged Nat Nat p n))))) $t-loop)))
   (SharedProof
     (DirectHead (body-head (Contextual 0 $vd)))
     (StagedHead (body-head (Contextual 0 $vs)))
     (RetargetHead (body-head (Contextual 0 $vr)))
     (LoopConsumerHead (body-head (Contextual 0 $vl)))))

; 2. Definitional vs propositional agreement across the direct and staged routes:
;    inconvertible on open p, bridged propositionally by routes-agree and
;    consumers-agree (both neutral J), and definitionally equal again on Refl Nat.
!(let* (($ts &t-staged)
        ($t-route-eq (quote (Pi p (Id (Sort 0) Nat Nat)
                       (Id (Id (Sort 2) Nat Nat) (Ref lift-direct Nat Nat p) (Ref lift-staged Nat Nat p)))))
        ($t-cons-eq (quote (Pi p (Id (Sort 0) Nat Nat) (Pi n Nat
                       (Id (Audit Nat Nat (Ref lift-staged Nat Nat p))
                           (Ref retarget-staged Nat Nat p n)
                           (Ref run-staged Nat Nat p n))))))
        ((Preserved $v-ra) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (Ref routes-agree Nat Nat p))) $t-route-eq))
        ((Preserved $v-ca) (recheck-at (quote (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref consumers-agree Nat Nat p n)))) $t-cons-eq)))
   (Agreement
     (OpenRoutesDef (verdict (type:equal (Pi p (Id (Sort 0) Nat Nat) (Id (Sort 2) Nat Nat))
       (fn p (Id (Sort 0) Nat Nat) (Ref lift-direct Nat Nat p))
       (fn p (Id (Sort 0) Nat Nat) (Ref lift-staged Nat Nat p)))))
     (OpenRoutesProp (body-head (Contextual 0 $v-ra)))
     (OpenDirectAtStaged (verdict (type:check
       (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-direct Nat Nat p n))) $ts)))
     (OpenConsumersDef (verdict (type:equal $ts
       (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref retarget-staged Nat Nat p n)))
       (fn p (Id (Sort 0) Nat Nat) (fn n Nat (Ref run-staged Nat Nat p n))))))
     (OpenConsumersProp (body-head (Contextual 0 $v-ca)))
     (ClosedRoutesDef (verdict (type:equal (Id (Sort 2) Nat Nat)
       (Ref lift-direct Nat Nat (Refl Nat))
       (Ref lift-staged Nat Nat (Refl Nat)))))
     (ClosedConsumersDef (verdict (type:equal (Audit Nat Nat (Ref lift-staged Nat Nat (Refl Nat)))
       (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero)))
       (Ref run-staged Nat Nat (Refl Nat) (succ (succ zero))))))))

; 3. Executable use on p = Refl Nat and n = 2: live Ref evaluation and
;    checked normalization produce the same value, loop, and coherence witness.
!(let* (($val-direct (Ref audit-val Nat Nat (Ref lift-direct Nat Nat (Refl Nat))
                       (Ref run-direct Nat Nat (Refl Nat) (succ (succ zero)))))
        ($val-staged (Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat))
                       (Ref run-staged Nat Nat (Refl Nat) (succ (succ zero)))))
        ($val-retarget (Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat))
                         (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero)))))
        ($loop-retarget (Ref audit-loop Nat Nat (Ref lift-staged Nat Nat (Refl Nat))
                          (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero)))))
        ($agree-closed (Ref consumers-agree Nat Nat (Refl Nat) (succ (succ zero))))
        ((Preserved $norm-val) (recheck-at
           (quote (Ref audit-val Nat Nat (Ref lift-staged Nat Nat (Refl Nat))
                    (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero)))))
           (quote Nat)))
        ((Preserved $norm-agree) (recheck-at
           (quote (Ref consumers-agree Nat Nat (Refl Nat) (succ (succ zero))))
           (quote (Id (Audit Nat Nat (Ref lift-staged Nat Nat (Refl Nat)))
                      (Ref retarget-staged Nat Nat (Refl Nat) (succ (succ zero)))
                      (Ref run-staged Nat Nat (Refl Nat) (succ (succ zero))))))))
   (Executable
     (LiveValues $val-direct $val-staged $val-retarget)
     (MatchesNormal (== $val-retarget $norm-val) (== $agree-closed $norm-agree))
     (LiveLoop $loop-retarget)
     (LiveAgree $agree-closed)))

; 4. Alignment with library path:lift, path:route, and path:cohere,
;    plus nearby invalid universe routes and well-typed target refusals.
!(let* (((Has $pd $td) (path:lift (quote (Sort 0)) (quote (Sort 2))))
        ((Has $ps $ts) (path:route (quote (Sort 0)) (quote ((Sort 1) (Sort 2)))))
        ((Has $pc $tc) (path:cohere (quote (Sort 0)) (quote (Sort 2)) $pd $ps)))
   (RoutesAndRefusals
     (MatchesLift (verdict (type:equal $td
       (fn x (Sort 0) (fn y (Sort 0) (fn p (Id (Sort 0) x y) (Ref lift-direct x y p)))) $pd)))
     (MatchesRoute (verdict (type:equal $ts
       (fn x (Sort 0) (fn y (Sort 0) (fn p (Id (Sort 0) x y) (Ref lift-staged x y p)))) $ps)))
     (MatchesCohere (verdict (type:equal $tc
       (fn x (Sort 0) (fn y (Sort 0) (fn p (Id (Sort 0) x y) (Ref routes-agree x y p)))) $pc)))
     (DownhillRoute (verdict (path:route (quote (Sort 0)) (quote ((Sort 2) (Sort 1))))))
     (LowerStep (verdict (path:lift (quote (Sort 1)) (quote (Sort 0)))))
     (ExplicitLower (verdict (type:check
       (fn x (Sort 0) (fn y (Sort 0) (fn p (Id (Sort 1) x y)
         (J (Sort 1) x (fn z (Sort 1) (fn q (Id (Sort 1) x z) (Id (Sort 0) x z))) (Refl x) y p))))
       (Pi x (Sort 0) (Pi y (Sort 0) (Pi p (Id (Sort 1) x y) (Id (Sort 0) x y)))))))
     (ReflBetweenRoutes (verdict (type:check
       (fn p (Id (Sort 0) Nat Nat) (Refl (Ref lift-direct Nat Nat p)))
       (Pi p (Id (Sort 0) Nat Nat)
         (Id (Id (Sort 2) Nat Nat) (Ref lift-direct Nat Nat p) (Ref lift-staged Nat Nat p))))))
     (WrongEndpoint (verdict (type:check
       (fn p (Id (Sort 0) Nat Bool) (Ref run-direct Nat Nat p zero))
       (Pi p (Id (Sort 0) Nat Bool) (Audit Nat Bool (Ref lift-direct Nat Bool p))))))))

; Build agreement for the same two consumers from their signatures.
; Compare with the direct proof while B and the path are still open.
!(let* (($left (quote (fn B (Sort 0) (fn p (Id (Sort 0) Nat B)
            (Ref retarget-staged Nat B p (succ (succ zero)))))))
        ($right (quote (fn B (Sort 0) (fn p (Id (Sort 0) Nat B)
            (Ref run-staged Nat B p (succ (succ zero)))))))
        ((Has $proof $T) (path:agree Nat $left $right)))
  (Generated
    (verdict (type:check $proof $T))
    (verdict (type:equal $T $proof (fn B (Sort 0) (fn p (Id (Sort 0) Nat B)
       (Ref consumers-agree Nat B p (succ (succ zero)))))))
    (verdict (path:agree-by Nat $left $right (quote (Refl zero))))))
