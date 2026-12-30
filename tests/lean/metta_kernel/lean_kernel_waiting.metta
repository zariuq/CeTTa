; Distinguish a local of a data type from a proof awaiting a constructor.
; Exercise the receiving rules directly on a reduced telescope. The export
; controls in check_lean_kernel.py supply the full checked declarations.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (type) (Sort (Succ Zero)))
(= (prop) (Sort Zero))
(= (c $name) (Const ($name) ()))
(= (id-of $s) (kernel:name ($s)))
(= (part $s $tag) (kernel:name ($s $tag)))
(= (node $s) (known (c $s)))
(= (declare-type $s $t)
   (let $id (id-of $s) (kernel:declare ((Constant $id () (known $t)) (Assumption $id)))))
!(declare-type "A" (type))
!(declare-type "T" (type))
!(declare-type "P" (prop))
!(kernel:do Add (Constant (id-of "Hidden") () (known (type))))
(= (action-type $u $t) (Pi (c $u) (Pi (Pi (c $u) (c $t)) (c $t))))
!(declare-type "step" (action-type "A" "T"))
!(declare-type "anotherInput" (action-type "T" "T"))
!(declare-type "otherStep" (action-type "A" "T"))
!(declare-type "proofStep" (action-type "P" "T"))
!(declare-type "hiddenStep" (action-type "Hidden" "T"))
!(declare-type "atProof" (action-type "A" "P"))
!(declare-type "atHidden" (action-type "A" "Hidden"))
!(kernel:do Add (Constant (id-of "hidden") () (known (action-type "A" "T"))))
!(declare-type "target" (c "T"))

; Q : A → Prop, Q.mk : ∀ i, (A → Q) → Q i. The constructor's
; second field and the recursive calls must not contribute the index.
(= (pred $s $i) (App (c $s) $i))
(= (below $s) (Pi (c "A") (pred $s 0)))
(= (intro $s $levels $i $p) (App (App (Const ($s "mk") $levels) $i) $p))
(= (motive $s $l) (Pi (c "A") (Pi (pred $s 0) (Sort $l))))
(= (minor $s)
   (Pi (c "A") (Pi (below $s)
       (Pi (Pi (c "A") (App (App 3 0) (App 1 0))) (App (App 3 2) (intro $s () 2 1))))))
(= (observe $s $r $l $m $branch $i $p)
   (App (App (App (App (Const ($s $r) ($l)) $m) $branch) $i) $p))
(= (rule-under $s $d $body)
   (known (Lam (motive $s (Param 0)) (Lam (minor $s) (Lam (c "A") (Lam $d $body))))))
(= (indexed-rule $s $mode)
   (let* (($r (if (== $mode Name) "map" "rec"))
          ($ps (if (== $mode Arity) ((Param (kernel:name ("u"))) (Param (kernel:name ("v")))) ((Param (kernel:name ("u"))))))
          ($owner (if (== $mode Owner) "J" $s))
          ($levels (if (== $mode Levels) (Zero) ()))
          ($index (if (== $mode Index) (c "target") 1))
          ($field (if (== $mode Field) 1 0))
          ($major (intro $owner $levels $index $field))
          ($head (if (== $mode Prefix) "map" $r))
          ($lhs (observe $s $head (Param 0) 3 2 1 $major))
          ($d (if (== $mode Domain) (c "A") (below $s)))
          ($calls (Lam (c "A") (observe $s $r (Param 0) 4 3 0 (App 1 0))))
          ($rhs (App (App (App 2 1) 0) $calls)))
     (Equation (part $s $r) (part $s "mk") $ps
               (rule-under $s (below $s) $lhs) (rule-under $s $d $rhs) (known (type)))))
(= (indexed-header $s $mode)
   (let* (($i (id-of $s)) ($k (part $s "mk"))
          ($args (if (== $mode Parameters) 1 0)) ($index (if (== $mode Count) 0 1))
          ($members (if (== $mode Block) ((id-of "J")) ($i))))
     (Inductive $i (Says $members $args $index 0 true false) ($k))))
(= (indexed $s)
   (let* (($i (id-of $s)) ($k (part $s "mk"))
          ($r (known (Pi (motive $s (Param 0)) (Pi (minor $s)
                      (Pi (c "A") (Pi (pred $s 0) (App (App 3 1) 0))))))))
     (kernel:declare
       ((Constant $i () (known (Pi (c "A") (prop))))
        (Constant $k () (known (Pi (c "A") (Pi (below $s) (pred $s 1)))))
        (Constant (part $s "rec") ((Param (kernel:name ("u")))) $r)
        (Constant (part $s "map") ((Param (kernel:name ("u")))) $r)
        (indexed-header $s Valid)))))
!(indexed "Q")
!(indexed "J")

(= (at-index $s $op $i $major $mode)
   (let* (($r (if (== $mode Name) "map" "rec"))
          ($u (case $mode ((Return "A") (AsProof "P") (AsHidden "Hidden") ($_ "T"))))
          ($ix (if (== $mode Wrong) 3 2))
          ($t (if (== $mode Ignore) (c "target") (App (App (c $op) $ix) 0)))
          ($body (case $mode ((Let (Let (c "T") (c "target") $t)) (Loose 3) ($_ $t))))
          ($raw (known (Lam (c "A") (Lam (below $s) (Lam (Pi (c "A") (c $u)) $body)))))
          ($b (if (== $mode Wrong) (kernel:open $raw ((kernel:node (Local 2 (node "A"))))) $raw))
          ($m (known (Lam (c "A") (Lam (pred $s 0) (c $u))))))
     (kernel:apply (known (Const ($s $r) ((Succ Zero)))) ($major $i $b $m))))

(= (query $s $op $x $mode)
   (let* (($label (if (== $mode Receiver) "J" $s))
          ($type (kernel:node (App (node $label) $x)))
          ($p (kernel:node (Local 3 $type)))
          ($major (if (== $mode Applied)
                      (kernel:node (App (kernel:node (Local 4 (kernel:node (Pi $type $type)))) $p)) $p)))
     (at-index $s $op $x $major $mode)))
(= (observe-case $mode)
   (let* (($rule (indexed-rule "Q" $mode)) ($_add (kernel:do Add $rule))
          ($x (kernel:node (Local 1 (node "A"))))
          ($e (query "Q" "step" $x $mode))
          ($found (collapse
            (let* (((Possible $_h ($x) $_n $v) (kernel:possible-step 1 (node "T") $e))
                   ((Marks 0 $_m false false) (kernel:marks $v))) true)))
          ($_discard (remove-atom &kernel:equations $rule)))
     $found))
!(holds "a specialized call retains the index" (observe-case Valid))
!(refused "the registered recursor name matters" (observe-case Name))
!(refused "the local has a different predicate" (observe-case Receiver))
!(refused "the motive returns another type" (observe-case Return))
!(refused "the universe vector does not fit" (observe-case Arity))
!(refused "the field binder changed" (observe-case Domain))
!(refused "the prefix of the equation changed" (observe-case Prefix))
!(refused "the constructor changed its index" (observe-case Index))
!(refused "the constructor lost its last field" (observe-case Field))
!(refused "the constructor belongs to a different predicate" (observe-case Owner))
!(refused "the constructor levels changed" (observe-case Levels))
!(refused "the major is a call rather than a local proof" (observe-case Applied))

!(kernel:do Add (indexed-rule "Q" Valid))
!(kernel:do Add (indexed-rule "J" Valid))
(= (left) (kernel:node (Local 0 (node "A"))))
(= (right) (kernel:node (Local 1 (node "A"))))
(= (observe-wait $op $arg $mode)
   (kernel:waiting-index (node "T") (query "Q" $op $arg $mode)))
(= (e $s $op $arg) (query $s $op $arg Valid))
(= (clash $x $y) (kernel:proof-apart (node "T") $x $y))
(= (first) (e "Q" "step" (left)))
(= (second) (e "Q" "step" (right)))
(= (independent) (kernel:node (Local 4 (node "T"))))
!(holds "different retained elements" (collapse (clash (first) (second))))
!(answers "the same element" (collapse (clash (first) (first))) false)
!(holds "an independent local" (collapse (clash (first) (independent))))
!(holds "an independent local on the left" (collapse (clash (independent) (first))))
!(refused "another recursor" (collapse (clash (first) (e "J" "step" (right)))))
!(refused "a different operation" (collapse (clash (first) (e "Q" "otherStep" (right)))))
!(refused "the local has another type"
  (collapse (clash (first) (kernel:node (Local 4 (node "A"))))))
; The first argument of an already visible postulate fixes the
; same index. Its name alone does not determine the argument.
(= (shown-at $op $i)
   (kernel:apply (node $op) ((known (Lam (c "A") (c "target"))) $i)))
!(holds "only the right call exposes its method"
   (collapse (clash (first) (shown-at "step" (right)))))
!(holds "only the left call exposes its method"
   (collapse (clash (shown-at "step" (right)) (first))))
!(answers "a matching presentation on the right"
   (collapse (clash (first) (shown-at "step" (left)))) false)
!(answers "a matching presentation on the left"
   (collapse (clash (shown-at "step" (left)) (first))) false)
!(refused "another operation on the right"
   (collapse (clash (first) (shown-at "otherStep" (right)))))
!(refused "another operation on the left"
   (collapse (clash (shown-at "otherStep" (right)) (first))))
!(refused "the index is ignored" (collapse (observe-wait "step" (left) Ignore)))
!(refused "the wrong element was retained" (collapse (observe-wait "step" (left) Wrong)))
!(refused "an opaque operator" (collapse (observe-wait "hidden" (left) Valid)))
!(refused "the operator returns another type" (collapse (observe-wait "atProof" (left) Valid)))
!(refused "the first domain is wrong"
  (collapse (observe-wait "proofStep" (left) Valid)))
!(refused "an opaque index type"
  (collapse (observe-wait "hiddenStep" (kernel:node (Local 0 (node "Hidden"))) Valid)))
!(refused "the element itself is a proof"
  (collapse (observe-wait "proofStep" (kernel:node (Local 0 (node "P"))) Valid)))
!(refused "a proof that cannot use K may still have a constructor"
  (collapse (let (Spine $h $rev) (kernel:spine (first))
              (kernel:neutral-major (part "Q" "rec") $rev))))


; A call may have pending syntax inside its method. A check at
; the entire call must precede any substitution with the equation.
(= (inspect-call $mode)
   (let (Possible $_r $_is $_n $_v)
        (kernel:possible-step 1 (node "T") (query "Q" "step" (left) $mode)) true))
!(refused "a valued let is still pending" (collapse (inspect-call Let)))
!(refused "a loose variable in the method" (collapse (inspect-call Loose)))
!(refused "a different first domain, also data"
  (collapse (observe-wait "anotherInput" (left) Valid)))
(= (outside $u $op $mode)
   (kernel:proof-apart (node $u) (query "Q" $op (left) $mode) (kernel:node (Local 4 (node $u)))))
!(refused "the result type is not an assumption" (collapse (outside "Hidden" "atHidden" AsHidden)))
!(refused "the result type is a proposition" (collapse (outside "P" "atProof" AsProof)))

; Replace a single descriptor. The caller and argument still
; have their original syntax and declaration types.
(= (changed-header $mode $expected)
   (let* (($valid (indexed-header "Q" Valid)) ($other (indexed-header "Q" $mode))
          ($_remove (remove-atom &kernel:inductives $valid))
          ($_put (kernel:do Add $other))
          ($found (collapse
            (let (Possible $_r $_is $_n $_v) (kernel:possible-step $expected (node "T") (first)) true)))
          ($_discard (remove-atom &kernel:inductives $other)) ($_reset (kernel:do Add $valid)))
     $found))
!(refused "the predicate belongs to another block" (changed-header Block 1))
!(refused "the block now has a parameter" (changed-header Parameters 1))
!(refused "the declaration and index count disagree" (changed-header Count 1))
!(refused "the call and index count disagree" (changed-header Count 0))

; A common type prefix may observe the index. It does not get
; to assume that different source expressions have different values.
(= (in-family $u $x $y)
   (let* (($a (node $u)) ($t (kernel:node (Pi $a (known (type)))))
          ($f (kernel:node (Local 6 $t))))
     (kernel:distinct-indices (kernel:node (App $f $x)) (kernel:node (App $f $y)))))
!(holds "unequal data in the index" (collapse (in-family "T" (first) (second))))
!(answers "a repeated call at a type index"
   (collapse (let $x (query "Q" "step" (left) Ignore) (in-family "T" $x $x))) false)
!(answers "different syntax under the same local operator can agree"
   (collapse (let* (($a (node "A")) ($op (kernel:node (Local 4 (kernel:node (Pi $a $a)))))
                    ($id (known (Lam (c "A") 0))) ($v (left)))
       (in-family "A" (kernel:node (App $op $v))
                      (kernel:node (App $op (kernel:node (App $id $v))))))) false)
!(refused "even a repeated proof requires data to be observed"
   (collapse (let $x (kernel:node (Local 3 (node "P"))) (in-family "P" $x $x))))
!(refused "an opaque type does not license this comparison"
   (collapse (let $x (kernel:node (Local 3 (node "Hidden"))) (in-family "Hidden" $x $x))))

; A single recursive constructor, this time without an index.
; The only branch can produce a visible value independent of its
; field. That restricts a possible constructor result even though
; the receiver is not permitted to assume the constructor exists.
(= (field) (Pi (c "A") (c "Step")))
(= (build-step $x) (App (Const ("Step" "next") ()) $x))
(= (step-motive) (Pi (c "Step") (type)))
(= (step-method)
   (Pi (field) (Pi (Pi (c "A") (App 2 (App 1 0))) (App 2 (build-step 1)))))
(= (step-call $m $f $p) (App (App (App (Const ("Step" "rec") ()) $m) $f) $p))
(= (step-rule $e)
   (known (Lam (step-motive) (Lam (step-method) (Lam (field) $e)))))
(= (single-step)
   (let* (($s (id-of "Step")) ($k (part "Step" "next")) ($r (part "Step" "rec"))
          ($t (known (Pi (step-motive) (Pi (step-method) (Pi (c "Step") (App 2 0))))))
          ($l (step-rule (step-call 2 1 (build-step 0))))
          ($rhs (step-rule (App (App 1 0) (Lam (c "A") (step-call 3 2 (App 1 0)))))))
     (kernel:declare
       ((Constant $s () (known (prop))) (Constant $k () (known (Pi (field) (c "Step"))))
        (Constant $r () $t) (Inductive $s (Says ($s) 0 0 0 true false) ($k))
        (Equation $r $k () $l $rhs (known (type)))))))
!(single-step)
!(declare-type "wait" (c "Step"))
(= (hot) (Const ("Mark" "hot") ()))
(= (cold) (Const ("Mark" "cold") ()))
(= (choice-ty $e)
   (Pi (Pi (c "Mark") (type)) (Pi (App 0 (cold)) (Pi (App 1 (hot)) $e))))
(= (choice-side $e)
   (known (Lam (Pi (c "Mark") (type)) (Lam (App 0 (cold)) (Lam (App 1 (hot)) $e)))))
(= (choice-rule $op $tag $v)
   (let $body (App (App (App (App (Const ("Mark" $op) ()) 2) 1) 0) (Const ("Mark" $tag) ()))
     (Equation (part "Mark" $op) (part "Mark" $tag) () (choice-side $body)
               (choice-side $v) (known (type)))))
(= (choices)
   (let* (($s (id-of "Mark")) ($i (part "Mark" "cold")) ($j (part "Mark" "hot"))
          ($a (node "Mark")) ($t (known (choice-ty (Pi (c "Mark") (App 3 0))))))
     (kernel:declare
       ((Constant $s () (known (type))) (Constant $i () $a) (Constant $j () $a)
        (Inductive $s (Says ($s) 0 0 0 false false) ($i $j))
        (Constant (part "Mark" "rec") () $t) (Constant (part "Mark" "map") () $t)
        (choice-rule "rec" "cold" 1) (choice-rule "rec" "hot" 0) (choice-rule "map" "hot" 0)))))
!(choices)
!(declare-type "inspect" (Pi (field) (c "Mark")))
(= (watch $t $body)
   (known (step-call (Lam (c "Step") (c $t))
          (Lam (field) (Lam (Pi (c "A") (c $t)) $body))
          (c "wait"))))
(= (constant-branch) (watch "Mark" (hot)))
(= (mark-if $op $major)
   (let* (($f (known (Const ("Mark" $op) ()))) ($m (known (Lam (c "Mark") (c "Mark")))))
     (kernel:apply $f ($major (known (hot)) (known (cold)) $m))))
(= (reports $x)
   (kernel:method-clash (node "Mark") $x (known (cold))))
!(holds "a forced branch excludes another constructor" (collapse (reports (constant-branch))))
!(answers "the same constructor cannot be excluded"
   (collapse (kernel:method-clash (node "Mark") (constant-branch) (known (hot)))) false)
!(holds "carry a possible constructor through an outer selector"
   (collapse (reports (mark-if "rec" (constant-branch)))))
!(refused "the actual recursor must own the outer choice"
   (collapse (reports (mark-if "map" (constant-branch)))))
!(refused "the outer selector has another result type"
   (collapse (kernel:possible-result (node "T") (mark-if "rec" (constant-branch)))))
!(refused "the observer cannot use the hidden field"
   (collapse (kernel:possible-result (node "Mark") (watch "Mark" (App (c "inspect") 1)))))
!(refused "the branch result must still have the target type"
   (collapse (kernel:possible-result (node "Mark") (watch "Mark" (c "target")))))
!(refused "a loose variable crosses the boundary"
   (collapse (kernel:independent-result (node "Mark") 1 (known (App (c "inspect") 0)))))
!(refused "a pending let occurs in the result"
   (collapse (kernel:independent-result (node "Mark") 1
      (known (App (c "inspect") (Let (field) (Lam (c "A") (c "wait")) 0))))))

; A field can be read from this consequence only at a visible data
; receiver and with the supplied projection permission.
(= (packet $s $sort $eta)
   (let* (($i (id-of $s)) ($k (part $s "mk")) ($d (known (Pi (c "Mark") (c $s)))))
     (kernel:declare ((Constant $i () (known $sort)) (Constant $k () $d)
                      (Inductive $i (Says ($i) 0 0 0 false (Features false false true $eta true)) ($k))))))
!(packet "Flags" (type) true)
!(packet "Frozen" (type) false)
!(packet "Claim" (prop) true)
(= (select-flag $s)
   (let $x (watch $s (App (Const ($s "mk") ()) (hot)))
     (kernel:do (FieldOf (id-of $s) $x) 0)))
!(holds "a permitted projection of the possible constructor" (collapse (reports (select-flag "Flags"))))
!(refused "the selected type changed"
   (collapse (kernel:possible-result (node "T") (select-flag "Flags"))))
!(refused "no structure eta was supplied" (collapse (reports (select-flag "Frozen"))))
!(refused "a receiver in Prop" (collapse (reports (select-flag "Claim"))))

; Leave the wrong universe, return type or owner out of the membership
; test independently, even on a raw table no checker would install.
(= (raw-family)
   (let* (($s (id-of "Raw")) ($i (part "Raw" "bad")) ($j (part "Raw" "poly"))
          ($k (part "Raw" "other")) ($t (node "Raw")))
     (kernel:declare
       ((Constant $s () (known (type))) (Constant $i () (node "Mark"))
        (Constant $j ((Param 0)) $t) (Constant $k () $t)
        (Inductive $s (Says ($s) 0 0 0 false false) ($i $j))))))
!(raw-family)
!(refused "the actual constructor returns another type"
   (collapse (kernel:enum-member (node "Raw") (known (Const ("Raw" "bad") ())))))
!(refused "the actual constructor uses other levels"
   (collapse (kernel:enum-member (node "Raw") (known (Const ("Raw" "poly") (Zero))))))
!(refused "a symbol at the right type still needs constructor membership"
   (collapse (kernel:enum-member (node "Raw") (known (Const ("Raw" "other") ())))))

; A selector on data cannot proceed if the sole method leaves
; a data variable. A real constructor, however, can select a branch.
(= (data-variable $s) (kernel:node (Local 0 (node $s))))
(= (variable-branch)
   (kernel:open (watch "Mark" 2) (cons (data-variable "Mark") ())))
(= (variable-receiver $s)
   (let* (($raw (watch "Flags" (App (Const ("Flags" "mk") ()) 2)))
          ($e (kernel:open $raw (cons (data-variable $s) ()))))
     (kernel:do (FieldOf (id-of "Flags") $e) 0)))
(= (still-waits $e)
   (let* (((Spine $_f $rev) (kernel:spine (mark-if "rec" $e))))
     (kernel:neutral-major (part "Mark" "rec") $rev)))
!(holds "a selector on the returned variable" (collapse (still-waits (variable-branch))))
!(holds "a selector on a field returning a variable"
   (collapse (still-waits (variable-receiver "Mark"))))
!(refused "the method can supply a constructor" (collapse (still-waits (constant-branch))))
!(refused "a field of the wrong type cannot prove neutrality"
   (collapse (still-waits (variable-receiver "T"))))
!(refused "only the recursor can observe this major"
   (collapse (kernel:frozen-type (part "Mark" "map") (variable-branch))))
!(refused "the selector belongs to another family"
   (collapse (kernel:frozen-type (part "Q" "rec") (variable-branch))))
!(refused "a later argument cannot stand in for the selector"
   (collapse (kernel:neutral-major (part "Mark" "rec") ((data-variable "Mark") (known (cold))))))
!(summary waiting)
