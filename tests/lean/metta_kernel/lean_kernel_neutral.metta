; A neutral term resists every admissible head computation. Vary
; a single header observation at a time around the same major.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (kind) (known (Sort (Succ Zero))))
(= (name-of $label) (kernel:name ($label)))
(= (con-name $label $part) (kernel:pair (name-of $label) $part))
(= (constant-head $name) (kernel:node (Const $name ())))
(= (new-type $label) (constant-head (name-of $label)))
(= (local-at $label) (kernel:node (Local 0 (new-type $label))))
(= (new-ctor $label $part) (constant-head (con-name $label $part)))
(= (under $n $t) (if (== $n 0) $t (kernel:node (Pi (kind) (under (- $n 1) $t)))))
(= (tagged $label $level $ctors $arity)
   (let* (($s (name-of $label)) ($k (con-name $label "mk"))
          ($ks (if (== $ctors 1) ($k) ($k (con-name $label "other"))))
          ($r (con-name $label "rec")) ($g (con-name $label "map"))
          ($t (under $arity (new-type $label))) ($u (kernel:node (Sort $level))))
     (kernel:each Add
       ((Constant $s () $u) (Inductive $s (Says ($s) 0 0 0 false false) $ks)
        (Constant $k () (new-type $label)) (Constant $r () $t) (Constant $g () $t)
        (Equation $r $k () (constant-head $r) (new-ctor $label "mk") $t)))))
!(tagged "Data" (Succ Zero) 2 2)
!(tagged "One" (Succ Zero) 1 2)
!(tagged "Proof" Zero 2 2)
!(tagged "Empty" (Succ Zero) 2 0)
(= (neutral-query $which $op $xs)
   (kernel:blocked (kernel:apply (new-ctor $which $op) $xs)))
(= (saturated $which $op)
   (neutral-query $which $op ((local-at $which) (kind))))
!(holds "a saturated eliminator on a variable" (collapse (saturated "Data" "rec")))
!(refused "a name from the same namespace" (collapse (saturated "Data" "map")))
!(refused "a singleton structure" (collapse (saturated "One" "rec")))
!(refused "a proposition has no observable choice" (collapse (saturated "Proof" "rec")))
!(refused "an expression with no major slot" (collapse (saturated "Empty" "rec")))
!(refused "the eliminator still needs its major"
   (collapse (neutral-query "Data" "rec" ((local-at "Data")))))
!(holds "extra arguments leave the actual major in place"
   (collapse (neutral-query "Data" "rec" ((kind) (local-at "Data") (kind)))))
!(refused "a later argument cannot stand in for the major"
   (collapse (neutral-query "Data" "rec" ((local-at "Data") (new-ctor "Data" "mk") (kind)))))

(= (is-neutral $label $op)
   (kernel:neutral-major (con-name $label $op) ((local-at $label) (kind))))
!(holds "a data major that cannot be rebuilt" (collapse (is-neutral "Data" "rec")))
!(refused "a structure may be rebuilt" (collapse (is-neutral "One" "rec")))
!(answers "the eliminator must belong to this type" (collapse (is-neutral "Data" "map")) false)
!(answers "the inert symbol at a frozen major"
   (collapse (kernel:inert (Const (con-name "Data" "rec") ()) ((local-at "Data") (kind))))
   (Symbol (con-name "Data" "rec")))
!(refused "the same eliminator could reduce at a constructor"
   (collapse (kernel:inert (Const (con-name "Data" "rec") ()) ((new-ctor "Data" "mk") (kind)))))

; A recursive proposition has to have an index and require a field
; even when all of the arguments of its constructor are proofs.
(= (probe-proof $l $indices $nested $rec $many $flags)
   (let* (($s (name-of "Predicate")) ($k (con-name "Predicate" "mk"))
          ($ks (if $many ($k (con-name "Predicate" "more")) ($k)))
          ($info (Inductive $s (Says ($s) 0 $indices $nested $rec $flags) $ks))
          ($_put (kernel:do Add $info))
          ($answer (collapse (kernel:neutral-type $s (new-type "Predicate") $l)))
          ($_undo (remove-atom &kernel:inductives $info)))
     $answer))
!(kernel:do Add (Constant (con-name "Predicate" "mk") () (under 1 (new-type "Predicate"))))
!(holds "a recursive proof of an indexed predicate" (probe-proof Zero 1 0 true false false))
!(refused "a level variable is no guarantee of Prop" (probe-proof (Param 0) 1 0 true false false))
!(refused "the predicate needs an index" (probe-proof Zero 0 0 true false false))
!(refused "a nested predicate needs its own observation" (probe-proof Zero 1 1 true false false))
!(refused "a nonrecursive predicate" (probe-proof Zero 1 0 false false false))
!(refused "another constructor" (probe-proof Zero 1 0 true true false))
!(answers "a K permission invalidates this observation"
   (probe-proof Zero 1 0 true false (Features false true false false false)) false)
!(answers "a projection permission invalidates this observation"
   (probe-proof Zero 1 0 true false (Features false false true false false)) false)

; The declarations of Nat are absent. An isolated numeral or pair of
; numerals alone cannot establish the constructor or distinctness rule.
!(refused "a numeral without the implementation of Nat"
   (collapse (kernel:constructor-form (kernel:node (Nat 1)))))
!(kernel:do Add (Constant (kernel:library Nat) () (kind)))
!(refused "a bare name does not license a literal mismatch"
   (collapse (kernel:separate-data (kernel:meaning () Nat) (kernel:node (Nat 2)) (kernel:node (Nat 3)))))
!(refused "different constructors cannot separate proofs"
   (collapse (kernel:separate-data (new-type "Proof") (new-ctor "Proof" "mk") (new-ctor "Proof" "other"))))
(= (abstract-pair $first $second)
   (let* (($t (kernel:node (Local 0 (known (Sort (Param 0)))))) ($u (new-type "One"))
          ($x (kernel:node (Local 1 (if $first $t $u))))
          ($y (kernel:node (Local 2 (if $second $t $u)))))
     (kernel:separate-data $t $x $y)))
!(holds "different variables of the shared abstract type" (collapse (abstract-pair true true)))
!(refused "the first local needs that type" (collapse (abstract-pair false true)))
!(refused "the second local needs that type" (collapse (abstract-pair true false)))
; A numeral mismatch at an opaque binary name requires the actual
; namespace, the declared arity and the canonical monomorphic type.
(= (opaque-case $prefix $declared $applied $codomain $expected)
   (let* (($c (con-name $prefix "add")) ($nat (kernel:meaning () Nat))
          ($t (kernel:node (Pi $nat (kernel:node (Pi $nat $codomain)))))
          ($def (Constant $c $declared $t)) ($op (kernel:node (Const $c $applied)))
          ($left (kernel:node (App $op (kernel:node (Nat 1))))) ($right (kernel:node (Nat 2)))
          ($_register (kernel:do Add $def))
          ($answer (collapse (kernel:opaque-comparison $nat $left $right $expected)))
          ($_remove (remove-atom &kernel:constants $def)))
     $answer))
!(holds "a distinct result for the literal operands"
   (opaque-case "Nat" () () (kernel:meaning () Nat) 5))
!(answers "a matching number provides no contradiction"
   (opaque-case "Nat" () () (kernel:meaning () Nat) 3) false)
!(refused "the operation is in another namespace"
   (opaque-case "Bits" () () (kernel:meaning () Nat) 5))
!(refused "the operation is declared with a parameter"
   (opaque-case "Nat" ((Param 0)) () (kernel:meaning () Nat) 5))
!(refused "the operation was applied with a parameter"
   (opaque-case "Nat" () (Zero) (kernel:meaning () Nat) 5))
!(refused "the operation has another codomain" (opaque-case "Nat" () () (kind) 5))
!(answers "a visible enumeration"
   (collapse (kernel:branch-domain (new-type "Data")))
   (Cases (name-of "Data") () ((con-name "Data" "mk") (con-name "Data" "other"))))
!(refused "a choice of proofs cannot separate branches"
   (collapse (kernel:branch-domain (new-type "Proof"))))
!(refused "a nullary structure can rebuild a neutral"
   (collapse (kernel:branch-domain (new-type "One"))))
!(answers "a singleton cannot force a chain of discriminants"
   (collapse (kernel:enumeration (con-name "One" "rec"))) false)
!(summary neutral)
