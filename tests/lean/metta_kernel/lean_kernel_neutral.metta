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

; The indexed comparison requires the actual single index and a
; field. A qualifying shape alone gives no rigidity to a proof.
(= (probe-proof $l $indices $nested $rec $many $flags)
   (let* (($s (name-of "Predicate")) ($k (con-name "Predicate" "mk"))
          ($ks (if $many ($k (con-name "Predicate" "more")) ($k)))
          ($info (Inductive $s (Says ($s) 0 $indices $nested $rec $flags) $ks))
          ($_put (kernel:do Add $info))
          ($answer (collapse (kernel:proof-branch $s 1 $l)))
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
!(refused "a bare numeral cannot supply its own implementation"
   (collapse (kernel:required (kernel:node (Nat 1)))))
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
; A direct alias cannot borrow a primitive observation by name.
; An equation at another left side also excludes neutrality.
(= (alternative-operator $alias)
   (let* (($c (con-name "Nat" "add")) ($nat (kernel:meaning () Nat))
          ($fn (kernel:node (Pi $nat (kernel:node (Pi $nat $nat)))))
          ($op (constant-head $c)) ($name (name-of "writtenAdd")) ($h (constant-head $name))
          ($a (Constant $c () $fn)) ($b (Constant $name () $fn))
          ($eq (if $alias (Equation $name 0 () $h $op $fn) (Equation $c $name () $op $h $fn)))
          ($_register (kernel:each Add ($a $b $eq)))
          ($left (kernel:node (App (if $alias $h $op) (kernel:node (Nat 1)))))
          ($answer (collapse (kernel:opaque-comparison $nat $left (kernel:node (Nat 2)) 5)))
          ($_rule (remove-atom &kernel:equations $eq))
          ($_a (remove-atom &kernel:constants $a)) ($_b (remove-atom &kernel:constants $b)))
     $answer))
!(refused "an alias does not supply a declaration marker" (alternative-operator true))
!(refused "a rule need not be a definition" (alternative-operator false))
!(answers "a visible enumeration"
   (collapse (kernel:branch-domain (new-type "Data")))
   (Cases (name-of "Data") () ((con-name "Data" "mk") (con-name "Data" "other"))))
!(refused "a choice of proofs cannot separate branches"
   (collapse (kernel:branch-domain (new-type "Proof"))))
!(refused "a nullary structure can rebuild a neutral"
   (collapse (kernel:branch-domain (new-type "One"))))
!(answers "a singleton cannot force a chain of discriminants"
   (collapse (kernel:enumeration (con-name "One" "rec"))) false)
; These checks vary one declaration of a neutral spine at a time.
; Full endpoint typing remains a separate condition of AtInputs.
(= (stored-head $label $part)
   (kernel:do Add (Constant (con-name $label $part) () (new-type $label))))
!(stored-head "Data" "abstract")
!(stored-head "Proof" "abstract")
!(stored-head "One" "abstract")
(= (observation $owner $name $major)
   (kernel:apply (new-ctor $owner $name) (cons $major (cons (kind) ()))))
(= (blocked-data)
   (observation "Data" "rec" (new-ctor "Data" "abstract")))
(= (observed-against $y)
   (kernel:stalled-data (new-type "Data") (blocked-data) $y))
!(holds "a checked data constructor against a neutral observation"
   (collapse (observed-against (new-ctor "Data" "mk"))))
!(answers "a visible constructor can reduce" (collapse (kernel:stalled
   (observation "Data" "rec" (new-ctor "Data" "mk")))) false)
!(refused "the typed endpoint must have an actual constructor name"
   (collapse (observed-against (new-ctor "Data" "abstract"))))
!(refused "no comparison of two stuck eliminators"
   (collapse (observed-against (blocked-data))))
!(refused "a same-arity function is not the owner recursor"
   (collapse (kernel:stalled (observation "Data" "map" (new-ctor "Data" "abstract")))))
!(refused "the major argument is missing"
   (collapse (kernel:stalled (kernel:node (App (new-ctor "Data" "rec") (kind))))))
!(holds "a later argument does not replace the major"
   (collapse (kernel:stalled (kernel:node (App (blocked-data) (new-ctor "Data" "mk"))))))
!(refused "an opaque proof does not block computation at a data type"
   (collapse (kernel:stalled (observation "Proof" "rec" (new-ctor "Proof" "abstract")))))
!(refused "a singleton structure may use eta"
   (collapse (kernel:stalled (observation "One" "rec" (new-ctor "One" "abstract")))))
!(refused "a major of another data family"
   (collapse (kernel:stalled (observation "Data" "rec" (new-ctor "One" "abstract")))))
!(refused "an absent declaration cannot show neutrality"
   (collapse (kernel:stalled (observation "Data" "rec" (new-ctor "Data" "missing")))))
!(refused "an empty structure has no field at slot zero"
   (collapse (kernel:stalled (kernel:node (App (kernel:node (Proj (name-of "One") 0))
                                                (new-ctor "One" "abstract"))))))
!(kernel:do Add (Constant (con-name "Data" "other") () (under 1 (new-type "Data"))))
!(refused "the terminal constructor still needs a field"
   (collapse (observed-against (new-ctor "Data" "other"))))
; Change the constructor's levels while leaving the result type alone.
(= (another-instance)
   (let* (($id (con-name "Data" "mk")) ($old (kernel:constant $id))
          ($new (Constant $id ((Param 0)) (new-type "Data")))
          ($_clear (remove-atom &kernel:constants $old)) ($_new (kernel:do Add $new))
          ($reply (collapse (observed-against (kernel:node (Const $id (Zero))))))
          ($_undo (remove-atom &kernel:constants $new)) ($_back (kernel:do Add $old)))
     $reply))
!(refused "the constructor and carrier instances must agree" (another-instance))
; A declaration called Quot.lift cannot license an observation.
(= (false-quotient)
   (let* (($q (kernel:library Quot)) ($t (new-type "Quot")) ($c (kernel:library Quot.lift))
          ($v (name-of "q"))
          ($_register (kernel:each Add ((Constant $q () (kind)) (Constant $v () $t)
                                        (Constant $c () (kernel:node (Pi $t $t)))))))
     (kernel:stalled (kernel:node (App (constant-head $c) (constant-head $v))))))
!(refused "the quotient package must be installed" (collapse (false-quotient)))

; Vary the declaration metadata around the major of an eliminator.
; These are observations only. They never install a conclusion.
(= (release-family $label $level $index $rec $field $many)
   (let* (($s (name-of $label)) ($k (con-name $label "mk"))
          ($ks (if $many ($k (con-name $label "other")) ($k)))
          ($result (new-type $label)) ($ctor (if $field (kernel:node (Pi (new-type "Data") $result)) $result))
          ($r (kernel:node (Pi $result (new-type "Data")))))
     (kernel:each Add
       ((Constant $s () (kernel:node (Sort $level)))
        (Constant $k () $ctor) (Constant (con-name $label "rec") () $r)
        (Constant (con-name $label "map") () $r)
        (Constant (con-name $label "value") () $result)
        (Inductive $s (Says ($s) 0 $index 0 $rec false) $ks)))))
!(release-family "Pair" Zero 0 false true false)
!(release-family "Multi" Zero 0 false true true)
!(release-family "Nullary" Zero 0 false false false)
!(release-family "Index" Zero 1 false true false)
!(release-family "Chain" Zero 0 true true false)
!(release-family "Record" (Succ Zero) 0 false true false)
(= (hidden $s) (new-ctor $s "value"))
(= (built $s) (kernel:node (App (new-ctor $s "mk") (new-ctor "Data" "mk"))))
(= (eliminate $s $tag $major) (kernel:node (App (new-ctor $s $tag) $major)))
(= (compare-proof $s $tag $major $a $rhs)
   (let $x (eliminate $s $tag $major) (kernel:proof-major $a $x $rhs $x)))
(= (release-major $s)
   (compare-proof $s "rec" (hidden $s) (new-type "Data") (new-ctor "Data" "mk")))
!(holds "historical conversion does not rebuild a proof record" (collapse (release-major "Pair")))
!(refused "another operator of the same family"
   (collapse (compare-proof "Pair" "map" (hidden "Pair") (new-type "Data") (new-ctor "Data" "mk"))))
!(refused "a major of another proposition"
   (collapse (compare-proof "Pair" "rec" (hidden "Index") (new-type "Data") (new-ctor "Data" "mk"))))
!(refused "the other side must expose a constructor"
   (collapse (compare-proof "Pair" "rec" (hidden "Pair") (new-type "Data") (hidden "Data"))))
!(refused "the other side has eta"
   (collapse (compare-proof "Pair" "rec" (hidden "Pair") (new-type "Record") (built "Record"))))
!(refused "a constructor without fields can use K" (collapse (release-major "Nullary")))
!(refused "several constructors" (collapse (release-major "Multi")))
!(refused "a data major permits ordinary eta" (collapse (release-major "Record")))
!(answers "a visible constructor does not require the policy"
   (collapse (compare-proof "Pair" "rec" (built "Pair") (new-type "Data") (new-ctor "Data" "mk"))) false)
(= (partial-type) (kernel:node (Pi (new-type "Data") (new-type "Record"))))
!(kernel:do Add (Constant (con-name "Record" "alias") () (partial-type)))
(= (partial $same $part)
   (let* (($a (partial-type)) ($x (kernel:node (Local 0 (if $same $a (kind))))))
     (kernel:partial-function $a $x (new-ctor "Record" $part))))
!(holds "a partial constructor into an eta record" (collapse (partial true "mk")))
!(refused "another function of the same type" (collapse (partial true "alias")))
!(refused "the local must have that product" (collapse (partial false "mk")))
!(refused "a comparison without a proof major"
   (collapse (kernel:release-contrast (new-type "Data") (hidden "Data") (new-ctor "Data" "mk")
                                       (hidden "Data") (new-ctor "Data" "mk"))))
!(kernel:select Intermediate)
!(refused "the newer procedure compares partial constructors" (collapse (partial true "mk")))
!(answers "a record of proofs can now be rebuilt" (collapse (release-major "Pair")) false)
!(holds "an indexed family still needs an exposed major" (collapse (release-major "Index")))
!(holds "a recursive proof is not a structure" (collapse (release-major "Chain")))
!(refused "a direct indexed constructor has no hidden let"
   (collapse (compare-proof "Index" "rec" (built "Index") (new-type "Data") (new-ctor "Data" "mk"))))

(= (major-before-lets $part)
   (let* (($x (built "Index")) ($t (kernel:node (Typed (new-type "Index") $x)))
          ($binding (kernel:node (Let $t (kernel:node (Bound 0)))))
          ($raw (eliminate "Index" $part $binding)))
     (kernel:proof-major (new-type "Data") (eliminate "Index" "rec" $x) (new-ctor "Data" "mk") $raw)))
!(holds "a let in the observed major hides its constructor" (collapse (major-before-lets "rec")))
!(refused "a let under an unrelated operator" (collapse (major-before-lets "map")))

; The data comparison may use an actual postulate only after both
; endpoints have proved inert. It does not grant projection or eta.
(= (compare-assumed $c $l $recorded $defined)
   (let* (($a (constant-head $c)) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($_type (kernel:do Add (Constant $c () (kernel:node (Sort $l)))))
          ($_fact (if $recorded (kernel:do Add (Assumption $c)) true))
          ($_value (if $defined (kernel:do Add (Equation $c 0 () $a (new-type "One") (kind))) true)))
     (kernel:separate-data $a $x $y)))
!(holds "two independent values of a postulated data type"
   (collapse (compare-assumed (name-of "Carrier") (Succ Zero) true false)))
!(refused "the head has to be a recorded assumption"
   (collapse (compare-assumed (name-of "Unrecorded") (Succ Zero) false false)))
!(refused "a proof carrier does not separate assumptions"
   (collapse (compare-assumed (name-of "Statement") Zero true false)))
!(refused "a possible head equation prevents this observation"
   (collapse (compare-assumed (name-of "Defined") (Succ Zero) true true)))
!(refused "a primitive operation cannot establish a rigid type"
   (collapse (compare-assumed (con-name "Nat" "add") (Succ Zero) true false)))
!(refused "the data test grants no general eta exemption"
   (collapse (kernel:without-eta (new-type "Carrier"))))
!(answers "a structure still gets its own eta test"
   (collapse (kernel:rigid-data (new-type "One"))) false)

(= (postulated-application $domain)
   (let* (($a (new-type "Carrier")) ($x (kernel:node (Local 0 $domain))) ($y (kernel:node (Local 1 $domain)))
          ($f (kernel:node (Local 2 (kernel:node (Pi $domain $a))))))
     (kernel:separate-data $a (kernel:node (App $f $x)) (kernel:node (App $f $y)))))
!(holds "a rigid call may distinguish data at its actual domain"
   (collapse (postulated-application (new-type "Carrier"))))
!(answers "the same call cannot tell two proofs apart"
   (collapse (postulated-application (new-type "Statement"))) false)

!(holds "a byte literal requires a ByteArray declaration"
   (collapse (kernel:bad-node (Bytes (0)))))
!(kernel:do Add (Constant (kernel:library ByteArray) () (kind)))
!(answers "existence alone settles neither byte formation nor a refusal"
   (collapse (kernel:bad-node (Bytes (0)))) false)

!(summary neutral)
