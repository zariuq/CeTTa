; Negative decisions must be witnessed by facts about a declaration.
; No line from the proof finder is needed for any of these questions.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (type) (Sort (Succ Zero)))
(= (prop) (Sort Zero))
(= (c $x) (Const ($x) ()))
(= (conflict $kind $type $value)
   (kernel:conflict (Value $kind (Constant 0 () (known $type)) (known $value) ())))
(= (separates $type $x $y)
   (kernel:separate (known $type) (known $x) (known $y)))
(= (unsettled $title $answers) (verdict $title (not (== $answers (true)))))

!(holds "a theorem needs a proposition"
   (collapse (conflict "thm" (prop) (Pi (prop) 0))))
!(answers "a definition can name a sort" (collapse (conflict "def" (type) (prop))) false)
!(holds "a sort cannot have itself as its type" (collapse (conflict "def" (prop) (prop))))
!(holds "an incompatible variable under a binder"
   (collapse (conflict "def" (Pi (prop) 0) (Lam (prop) 0))))
!(unsettled "an identity" (collapse (conflict "def" (Pi (type) (type)) (Lam (type) 0))))
!(holds "a missing constant" (collapse (kernel:bad-use (known (c "A")))))
!(answers "declare a type" (collapse (assume ("A") 0 (type))) Accepted)
!(answers "a failed lookup was not cached" (collapse (kernel:bad-use (known (c "A")))) false)
!(holds "the same name at the wrong universe arity"
   (collapse (kernel:bad-use (known (Const ("A") (Zero))))))
!(holds "a shared term with an unknown argument"
   (collapse (kernel:bad-use (known (App (c "A") (c "x"))))))
!(holds "a projection must name an inductive"
   (collapse (kernel:bad-use (known (Proj ("A") 0 (c "A"))))))
!(holds "a numeral needs the installed family"
   (collapse (kernel:bad-use (known (Nat 1)))))
!(holds "a string needs its constructors" (collapse (kernel:bad-use (known (Str ())))))

!(answers "declare a proposition" (collapse (assume ("P") 0 (prop))) Accepted)
!(answers "one proof" (collapse (assume ("p") 0 (c "P"))) Accepted)
!(answers "another proof" (collapse (assume ("q") 0 (c "P"))) Accepted)
!(unsettled "two proofs of the same proposition"
   (collapse (separates (c "P") (c "p") (c "q"))))
!(holds "a proposition is not its own proof" (collapse (conflict "thm" (c "P") (c "P"))))
!(holds "a proof is not the proposition" (collapse (conflict "def" (prop) (c "p"))))
!(unsettled "the declared proof has the requested type" (collapse (conflict "thm" (c "P") (c "p"))))
!(holds "different postulates are different types" (collapse (kernel:apart (known (c "P")) (known (c "A")))))
!(unsettled "absence alone supplies no rigidity"
  (collapse (kernel:apart (known (prop)) (known (c "Unknown")))))
!(answers "a transparent alias" (collapse (give "def" ("Alias") 0 (type) (c "A"))) Accepted)
!(unsettled "the left family might unfold"
  (collapse (kernel:apart (known (c "Alias")) (known (c "A")))))
!(unsettled "the right family might unfold"
  (collapse (kernel:apart (known (c "A")) (known (c "Alias")))))
!(answers "an alias unfolds" (collapse (kernel:expose (known (c "Alias")))) (known (c "A")))
!(answers "declare an opaque alias" (collapse (give "opaque" ("Hidden") 0 (type) (c "A"))) Accepted)
!(answers "an opaque alias stays hidden"
   (collapse (kernel:expose (known (c "Hidden")))) (known (c "Hidden")))
!(answers "instantiate one binder with a closed argument"
   (collapse (kernel:expose (known (App (Lam (type) 0) (c "A"))))) (known (c "A")))
!(answers "the returned type still depends on the argument"
   (collapse (assume ("id") 0 (Pi (type) (Pi 0 1)))) Accepted)
!(answers "instantiate a dependent argument"
   (collapse (kernel:required (known (App (c "id") (c "A"))))) (known (Pi (c "A") (c "A"))))

; A family with one nullary constructor. With eta every variable can be
; rebuilt as that constructor. Without it a variable stays neutral.
(= (family $x $eta)
   (let* (($n (kernel:name ($x))) ($k (kernel:name ($x "mk")))
          ($t (known (type))) ($a (known (c $x)))
          ($info (Features false false true $eta true)))
     (kernel:declare ((Constant $n () $t) (Constant $k () $a)
                      (Inductive $n (Says ($n) 0 0 0 false $info) ($k))))))
!(answers "eta permitted" (collapse (family "One" true)) (true true true))
!(answers "eta absent" (collapse (family "Other" false)) (true true true))
(= (variables $name)
   (let* (($a (known (c $name))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a))))
     (kernel:separate $a $x $y)))
!(unsettled "eta can identify distinct variables" (collapse (variables "One")))
!(holds "rigid variables at a data type without eta" (collapse (variables "Other")))
!(holds "a nullary structure has no field zero"
   (collapse (kernel:bad-use (known (Proj ("Other") 0 (Const ("Other" "mk") ()))))))

; A primary family contributes its constructors in the declared order.
; Two fields put the first minor at index two in its computation rule.
(= (motive-domain) (Pi (c "T") (type)))
(= (second-domain $rec) (if $rec (c "T") (c "A")))
(= (minor-domain $rec)
   (Pi (c "A") (Pi (second-domain $rec)
     (if $rec (Pi (App 2 0) (App 3 (App (App (Const ("T" "mk") ()) 2) 1)))
         (App 2 (App (App (Const ("T" "mk") ()) 1) 0))))))
(= (equation-at $rec $e)
   (Lam (motive-domain) (Lam (minor-domain $rec) (Lam (c "A") (Lam (second-domain $rec) $e)))))
(= (rule-body $e) (equation-at false $e))
(= (minor) (App (App 2 1) 0))
(= (header $name $count $index $nf $rk $us $body)
   (header-at false $name $count $index $nf $rk $us $body))
(= (header-at $rec $name $count $index $nf $rk $us $body)
   (let* (($t (kernel:name ("T"))) ($k (kernel:name ("T" "mk"))) ($r (kernel:name ("T" $name)))
          ($a (known (type))) ($e (known (Pi (c "A") (Pi (second-domain $rec) (c "T")))))
          ($ctor (name ("T" "mk"))) ($rhs (term $body))
          ($rule (JsonObject ((JsonPair "ctor" $ctor) (JsonPair "nfields" $nf) (JsonPair "rhs" $rhs))))
          ($family (Type $t (Constant $t () $a) ($k) (Says ($t) 0 0 0 $rec (Features false false false false true))))
          ($record (Ctor $k (Constant $k () $e) $e $count (Says $t $index 0)))
          ($rtype (known (Pi (motive-domain) (Pi (minor-domain $rec) (Pi (c "T") (App 2 0))))))
          ($recursor (Recursor $r (Text $us $rtype) ($rule) (Says ($t) 0 1 1 0 $rk))))
     (kernel:block-records ($family) ($record) ($recursor))))
(= (rhs $e) (header "rec" 2 0 2 false (u) (rule-body $e)))
!(holds "minor at both fields" (collapse (rhs (minor))))
(= (recursive-body $name)
   (header-at true "rec" 2 0 2 false (u)
     (equation-at true (App (minor) (App (App (App (Const $name ()) 3) 2) 0)))))
!(holds "recursive calls may follow the fields" (collapse (recursive-body ("T" "rec"))))
!(unsettled "another name cannot stand for a recursive call"
   (collapse (recursive-body ("S" "rec"))))
!(unsettled "a minor that needs an induction hypothesis must receive one"
   (collapse (header-at true "rec" 2 0 2 false (u) (equation-at true (minor)))))
!(unsettled "a nonrecursive minor cannot receive an extra call"
   (collapse (rhs (App (minor) (Lam (type) (App (Const ("T" "rec") ()) 0))))))
(= (direct-call $head $field)
   (let* (($rec (kernel:name ("T" "rec"))) ($other (kernel:name ("S" "rec")))
          ($body (known (Pi (c "T") (c "T")))) ($call (known (App (Const $head ()) $field))))
     (let true (kernel:direct-calls 1 $body ($call) ($rec $other)) true)))
!(holds "a direct recursive call" (collapse (direct-call ("T" "rec") 0)))
!(refused "the other recursor of the same block" (collapse (direct-call ("S" "rec") 0)))
!(refused "a call on another field" (collapse (direct-call ("T" "rec") 1)))
!(unsettled "another head cannot stand for this minor" (collapse (rhs (App (App 3 1) 0))))
!(unsettled "the fields cannot be interchanged" (collapse (rhs (App (App 2 0) 1))))
!(unsettled "the second field is required" (collapse (rhs (App 2 1))))
!(unsettled "a missing binder" (collapse (header "rec" 2 0 2 false (u) (Lam (type) 0))))
!(unsettled "the recursor name is fixed" (collapse (header "run" 2 0 2 false (u) (rule-body (minor)))))
!(unsettled "the constructor arity is fixed" (collapse (header "rec" 1 0 2 false (u) (rule-body (minor)))))
!(unsettled "the constructor index is fixed" (collapse (header "rec" 2 1 2 false (u) (rule-body (minor)))))
!(unsettled "the rule must have the constructor arity" (collapse (header "rec" 2 0 1 false (u) (rule-body (minor)))))
!(unsettled "the recursor must respect K" (collapse (header "rec" 2 0 2 true (u) (rule-body (minor)))))
!(unsettled "the recursor must respect elimination" (collapse (header "rec" 2 0 2 false () (rule-body (minor)))))
(= (wide $imp $np)
   (let* (($a (known (prop))) ($e (known (Pi (prop) (c "T"))))
          ($info (Features $imp false false false false))
          ($t (Type 1 (Constant 1 () $a) (2) (Says (1) $np 0 0 false $info))))
     (kernel:oversize ($t) ((Ctor 2 (Constant 2 () $e) $e (- 1 $np) (Says 1 0 $np))))))
!(holds "a predicative field above the ceiling" (collapse (wide false 0)))
!(answers "impredicative fields have no such ceiling" (collapse (wide true 0)) false)
!(answers "a parameter is outside the field check" (collapse (wide false 1)) false)

; Inversion and applications. Distinct presentations of a level can
; denote exactly the same universe.
!(answers "a product has the computed imax"
   (collapse (kernel:form (kernel:required (known (Pi (prop) (prop))))))
   (Sort (IMax (Succ Zero) (Succ Zero))))
!(answers "an equal level in another form"
   (collapse (conflict "def" (Sort (Max Zero (Succ Zero))) (prop))) false)
!(holds "unequal levels in a function result"
   (collapse (conflict "def" (Pi (type) (prop)) (Lam (type) 0))))
; A local family need not compute. Its result has a known sort after
; one beta reduction in its type. A matching level alone proves nothing.
(= (family-value)
   (let* (($domain (known (Pi (prop) (App (Lam (prop) (type)) 0))))
          ($f (kernel:node (Local 0 $domain))) ($p (kernel:node (Local 1 (known (prop))))))
     (kernel:node (App $f $p))))
!(holds "a family returning small types cannot return Type"
   (collapse (kernel:apart (family-value) (known (type)))))
!(holds "the sort comparison is symmetric"
   (collapse (kernel:apart (known (type)) (family-value))))
!(unsettled "the result universe permits Prop"
   (collapse (kernel:apart (family-value) (known (prop)))))
!(unsettled "the same universe written with imax"
   (collapse (kernel:apart (known (Sort (IMax (Succ Zero) Zero))) (family-value))))
!(holds "a bound proposition is a type but a proof of it cannot serve as one"
   (collapse (kernel:bad-type "def" (known (Pi (prop) (Pi 0 (Pi 0 1)))))))
!(answers "a function from proofs to proofs"
   (collapse (kernel:bad-type "def" (known (Pi (prop) (Pi 0 1))))) false)
!(holds "application at the wrong universe"
   (collapse (kernel:bad-argument (known (App (Lam (prop) 0) (prop))))))
!(answers "application at the required universe"
   (collapse (kernel:bad-argument (known (App (Lam (type) 0) (prop))))) false)
(= (two-arguments $name $same)
   (let* (($a (known (c $name))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($z (kernel:node (Local 2 $a))) ($q (kernel:node (Pi $a $a))))
     (kernel:diagonal $q $a $x $y ($x) ((if $same $y $z)))))
!(holds "a common value cannot equal two distinct rigid variables"
   (collapse (two-arguments "Other" false)))
!(unsettled "the same variable twice" (collapse (two-arguments "Other" true)))
!(unsettled "proof irrelevance protects the diagonal" (collapse (two-arguments "P" false)))
!(unsettled "eta protects the diagonal" (collapse (two-arguments "One" false)))
(= (variance $np)
   (let* (($t (known (type))) ($x (kernel:node (Local 0 $t)))
          ($f (kernel:node (Pi $x $t))))
     (kernel:negative-domain $np (kernel:node (Pi $f $x)))))
!(holds "a negative recursive domain" (collapse (variance 0)))
!(answers "an ordinary function on a parameter" (collapse (variance 1)) false)

; In a historical signature the large-elimination and K flags follow
; from the declaration. An index can expose a field, but changing it by
; an arbitrary function on the way to the index loses that guarantee.
(= (old-flags $type $fields $k $small)
   (let true (kernel:historical-permissions (known $type) 1 $fields $k $small) true))
(= (single-ctor) ((Ctor 1 c (known (c "T")) 0 (Says 2 0 0))))
!(holds "a nullary proposition has K" (collapse (old-flags (prop) (single-ctor) true false)))
!(refused "K cannot be withheld here" (collapse (old-flags (prop) (single-ctor) false false)))
!(refused "K cannot be asserted on data" (collapse (old-flags (type) (single-ctor) true false)))
!(refused "the large motive needs its parameter" (collapse (old-flags (prop) () false true)))
!(holds "the empty family" (collapse (old-flags (prop) () false false)))
(= (indexed-field $index $small)
   (let $t (known (Pi (c "A") (App (c "T") $index)))
     (old-flags (Pi (c "A") (prop)) ((Ctor 1 c $t 1 (Says 2 0 0))) false $small)))
!(holds "the field itself is an index" (collapse (indexed-field 0 false)))
!(refused "a function of a field cannot expose it" (collapse (indexed-field (App (c "f") 0) false)))
!(holds "a small motive does not expose hidden data" (collapse (indexed-field (App (c "f") 0) true)))
!(holds "different parameter universes"
   (collapse (kernel:other-domain 1 (known (Pi (type) (prop))) (known (Pi (prop) (prop))))))
!(answers "a domain of another name is deferred to conversion"
   (collapse (kernel:other-domain 1 (known (Pi (c "Alias") (prop))) (known (Pi (c "A") (prop))))) false)

; Two motives, one minor, one index and the major premise.
(= (motive-record $f $us $k $nm $body)
   (let* (($t (known (Pi (type) (Pi (type) (Pi (type) (Pi (type) (Pi (type) $body)))))))
          ($r (Recursor 8 (Text $us $t) () (Says (4 5) 0 2 $nm 1 $k))))
     (let true (kernel:do (RecursorHeader ($r) (u) 1 false) (Pair $f 8)) true)))
!(holds "the first motive" (collapse (motive-record 0 (u) false 1 (App (App 4 1) 0))))
!(holds "the second motive" (collapse (motive-record 1 (u) false 1 (App (App 3 1) 0))))
!(refused "exchange of motives" (collapse (motive-record 1 (u) false 1 (App (App 4 1) 0))))
!(refused "exchange of index and major" (collapse (motive-record 1 (u) false 1 (App (App 3 0) 1))))
!(refused "another K flag" (collapse (motive-record 1 (u) true 1 (App (App 3 1) 0))))
!(refused "another universe list" (collapse (motive-record 1 () false 1 (App (App 3 1) 0))))
!(refused "another minor count" (collapse (motive-record 1 (u) false 2 (App (App 3 1) 0))))

; An abstract type at a universe that sometimes carries data must
; support the declaration at those instances too.
(= (abstract $level)
   (let* (($u (known (Sort $level))) ($t (kernel:node (Local 0 $u)))
          ($x (kernel:node (Local 1 $t))) ($y (kernel:node (Local 2 $t))))
     (kernel:separate $t $x $y)))
!(holds "a data instance witnesses the mismatch" (collapse (abstract (IMax (Param 0) (Param 1)))))
!(answers "the imax always collapses" (collapse (abstract (IMax (Param 0) Zero))) false)
!(answers "an opaque arithmetic name is insufficient for rigidity"
   (collapse (kernel:fixed-head (kernel:name ("Nat" "add")))) false)
!(answers "an opaque byte operation is insufficient for rigidity"
   (collapse (kernel:fixed-head (kernel:name ("ByteArray" "size")))) false)
!(answers "an ordinary opaque name can be rigid"
   (collapse (kernel:fixed-head (kernel:name ("Hidden")))) true)
!(holds "a nested helper is reserved" (collapse (kernel:auxiliary-name (kernel:name ("_nested" "F")))))
!(answers "a suffix does not make the name reserved"
   (collapse (kernel:auxiliary-name (kernel:name ("F" "_nested")))) false)
!(holds "a nested parameter cannot cite a constructor of the pending block"
   (collapse (kernel:do BadParameter (known (Const ("T" "mk") ())))))
!(answers "a nested parameter can cite an earlier declaration"
   (collapse (kernel:do BadParameter (known (c "A")))) false)

; A parameter and a family variable occupy different parts of the
; telescope. The family may occur as a recursive result, never as its
; own rigid index.
!(answers "a field is outside the parameter telescope"
  (collapse (kernel:other-domain 0 (known (Pi (type) (prop))) (known (Pi (prop) (prop))))) false)
!(answers "a proof field respects the ceiling"
  (collapse (kernel:do (WideDomain 0 Zero) (kernel:node (Local 0 (known (c "P")))))) false)
!(refused "the forced type requires the right universe arity"
  (collapse (kernel:required (known (Const ("A") (Zero))))))
!(answers "a proposition can be the type of a theorem"
  (collapse (kernel:bad-type "thm" (known (c "P")))) false)
(= (occurrence $head $index)
   (let* (($t (known (type))) ($p (kernel:node (Local 0 $t))) ($r (kernel:node (Local 1 $t)))
          ($u (if $head $r $p)) ($v (if $index $r $p)))
     (kernel:bad-recursion 1 (kernel:node (App $u $v)))))
!(holds "a family variable at its own index" (collapse (occurrence true true)))
!(answers "a family variable at a parameter" (collapse (occurrence true false)) false)
!(answers "a parameter head is outside the family test" (collapse (occurrence false true)) false)

; The constructor is observable only at its actual structure, arity
; and levels. The first field of a reconstructed value may itself
; have eta or be a proof.
(= (record-type $name $sort $field $flags)
   (let* (($s (kernel:name ($name))) ($k (kernel:name ($name "mk")))
          ($u (known $sort)) ($t (known (Pi (c $field) (c $name)))))
     (kernel:declare ((Constant $s () $u) (Constant $k () $t)
                      (Inductive $s (Says ($s) 0 0 0 false $flags) ($k))))))
(= (record-eta) (Features false false true true true))
!(record-type "Pack" (type) "Other" (record-eta))
!(record-type "Blank" (type) "One" (record-eta))
!(record-type "Evidence" (type) "P" (record-eta))
!(record-type "HiddenData" (prop) "A" false)
!(record-type "HiddenProof" (prop) "P" false)
!(holds "a data field separates two variables" (collapse (variables "Pack")))
!(unsettled "the field itself has eta" (collapse (variables "Blank")))
!(unsettled "the field itself is a proof" (collapse (variables "Evidence")))
(= (project $family $i $head $levels)
   (known (Proj ($family) $i (App (Const ($head "mk") $levels) (Const ("Other" "mk") ())))))
!(answers "the actual constructor" (collapse (kernel:observe (project "Pack" 0 "Pack" ())))
  (known (Const ("Other" "mk") ())))
!(refused "a projection at a different constructor"
  (collapse (kernel:observe-head (project "Pack" 0 "Blank" ()))))
!(refused "a projection at different levels"
  (collapse (kernel:observe-head (project "Pack" 0 "Pack" (Zero)))))
!(refused "a projection beyond the last field"
  (collapse (kernel:observe-head (project "Pack" 1 "Pack" ()))))
!(refused "a projection on an unapplied constructor"
  (collapse (kernel:observe-head (known (Proj ("Pack") 0 (Const ("Pack" "mk") ()))))))
!(refused "a projection on an overapplied constructor"
  (collapse (kernel:observe-head
    (known (Proj ("Pack") 0 (App (App (Const ("Pack" "mk") ()) (c "p")) (c "q")))))))
(= (rebuilt $fresh $first)
   (let* (($s (kernel:name ("Pack"))) ($a (known (c "Pack"))) ($x (kernel:node (Local 0 $a)))
          ($arg (if $fresh (kernel:node (Local 1 (known (c "Other"))))
                    (kernel:do (FieldOf $s $x) 0)))
          ($mk (kernel:node (App (known (Const ("Pack" "mk") ())) $arg))))
     (if $first (kernel:separate $a $mk $x) (kernel:separate $a $x $mk))))
!(holds "left constructor with a fresh field" (collapse (rebuilt true true)))
!(holds "right constructor with a fresh field" (collapse (rebuilt true false)))
!(unsettled "left constructor with the variable's field" (collapse (rebuilt false true)))
!(unsettled "right constructor with the variable's field" (collapse (rebuilt false false)))
(= (projection-policy $family $observed $field)
   (let* (($s (kernel:name ($observed))) ($a (known (c $family))) ($x (kernel:node (Local 0 $a))))
     (kernel:field-clash $s 0 $x (known (c $field)))))
!(holds "a projection from a different family"
  (collapse (projection-policy "Pack" "Blank" "Other")))
!(answers "a data structure can expose data"
  (collapse (projection-policy "Pack" "Pack" "Other")) false)
!(holds "a historical proposition cannot expose data"
  (collapse (projection-policy "HiddenData" "HiddenData" "A")))
!(answers "a historical proposition can expose a proof"
  (collapse (projection-policy "HiddenProof" "HiddenProof" "P")) false)
(= (prior-field $domain $codomain)
   (let* (($s (kernel:name ("R"))) ($x (kernel:node (Local 0 (known (c "R")))))
          ($t (known (Pi $domain (Pi $codomain (c "R"))))))
     (kernel:dependent-data $s $x 1 0 $t ())))
!(holds "a selected field depends on data" (collapse (prior-field (type) 0)))
!(answers "a selected field ignores the data" (collapse (prior-field (type) (c "P"))) false)
!(answers "dependence on a proof is allowed" (collapse (prior-field (c "P") (App (c "Q") 0))) false)
!(answers "a transparent head is not rigid" (collapse (kernel:fixed-head (kernel:name ("Alias")))) false)
!(answers "the same data variable twice"
  (collapse (let* (($t (kernel:node (Local 0 (known (type))))) ($x (kernel:node (Local 1 $t))))
              (kernel:separate-data $t $x $x))) false)
!(holds "a lambda and product must agree on the domain"
  (collapse (conflict "def" (Pi (type) (prop)) (Lam (prop) (c "P")))))
!(answers "a type is never apart from itself"
  (collapse (kernel:apart (known (c "Hidden")) (known (c "Hidden")))) false)
!(holds "incompatible product domains even when the bodies also differ"
  (collapse (kernel:apart (known (Pi (type) 0)) (known (Pi (prop) (Pi 0 (prop)))))))
!(holds "different product universes with the same body"
  (collapse (kernel:apart (known (Pi (prop) (prop))) (known (Pi (type) (prop))))))
!(holds "an inner binder can disagree under an identical outer domain"
  (collapse (kernel:apart (known (Pi (type) (Pi (prop) 1))) (known (Pi (type) (Pi (type) 1))))))
!(holds "different postulates as domains of functions"
  (collapse (kernel:apart (known (Pi (c "P") (prop))) (known (Pi (c "A") (prop))))))
!(answers "compare bodies only after matching the domains"
  (collapse (kernel:apart (known (Pi (type) 0))
                          (known (Pi (Sort (Max Zero (Succ Zero))) (Pi 0 (prop)))))) false)
!(answers "equivalent universes in product domains"
  (collapse (kernel:apart (known (Pi (type) 0)) (known (Pi (Sort (Succ (IMax (Succ Zero) Zero))) 0)))) false)
!(answers "an alias in a product domain supplies no separation"
  (collapse (kernel:apart (known (Pi (c "Alias") (prop))) (known (Pi (c "A") (prop))))) false)
!(assume ("F") 0 (Pi (c "Other") (type)))
!(assume ("G") 0 (Pi (c "Other") (type)))
(= (arguments $name $second)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($f (known (c "F"))) ($g (known (c $name))) ($z (if $second $y $x)))
     (kernel:apart-spines $f ($x) $g ($z))))
!(holds "distinct arguments at the same head" (collapse (arguments "F" true)))
!(answers "the same arguments at the same head" (collapse (arguments "F" false)) false)
!(answers "a different head needs a separate decision" (collapse (arguments "G" true)) false)
; The final domain is read from the exact prefix. The postulated
; carrier A has a positive sort and no elimination or eta rule.
(= (index-assumption $n $t) (assume ($n) 0 $t))
!(answers "first index" (collapse (index-assumption "leftIndex" (c "A"))) Accepted)
!(answers "second index" (collapse (index-assumption "rightIndex" (c "A"))) Accepted)
!(answers "family at A" (collapse (index-assumption "indexFamily" (Pi (c "A") (type)))) Accepted)
!(answers "family at a proof" (collapse (index-assumption "proofFamily" (Pi (c "P") (type)))) Accepted)
!(answers "an ordinary function" (collapse (index-assumption "notFamily" (Pi (c "A") (c "A")))) Accepted)
!(answers "a family with a dependent index domain"
   (collapse (index-assumption "vary" (Pi (type) (Pi 0 (type))))) Accepted)
!(answers "a defined family that ignores its index"
   (collapse (give "def" ("ignore") 0 (Pi (c "A") (type)) (Lam (c "A") (c "A")))) Accepted)
!(answers "a hidden value is not a postulate"
   (collapse (give "opaque" ("hiddenIndex") 0 (c "A") (c "leftIndex"))) Accepted)
(= (two-indices $f $x $y)
   (kernel:distinct-indices (known (App $f (c $x))) (known (App $f (c $y)))))
!(holds "two assumed indices at the same family"
   (collapse (two-indices (c "indexFamily") "leftIndex" "rightIndex")))
!(holds "the earlier argument instantiates the domain"
   (collapse (two-indices (App (c "vary") (c "A")) "leftIndex" "rightIndex")))
!(holds "a family in the local context"
   (collapse (let $f (kernel:node (Local 0 (known (Pi (c "A") (type)))))
               (kernel:distinct-indices (kernel:node (App $f (known (c "leftIndex"))))
                                         (kernel:node (App $f (known (c "rightIndex"))))))))
!(answers "a repeated index cannot separate"
   (collapse (two-indices (c "indexFamily") "leftIndex" "leftIndex")) false)
!(answers "the index is observed before comparison"
   (collapse (kernel:distinct-indices
     (known (App (c "indexFamily") (App (Lam (c "A") 0) (c "leftIndex"))))
     (known (App (c "indexFamily") (c "leftIndex"))))) false)
!(unsettled "the prefix cannot disregard an earlier argument"
   (collapse (kernel:distinct-indices
     (known (App (App (c "vary") (c "Alias")) (c "leftIndex")))
     (known (App (App (c "vary") (c "A")) (c "rightIndex"))))))
!(unsettled "a proof as the index cannot distinguish two types"
   (collapse (two-indices (c "proofFamily") "p" "q")))
!(unsettled "a function returning data is not a type family"
   (collapse (two-indices (c "notFamily") "leftIndex" "rightIndex")))
!(unsettled "a definition can ignore the difference"
   (collapse (two-indices (c "ignore") "leftIndex" "rightIndex")))
!(unsettled "an opaque term needs a separate argument"
   (collapse (two-indices (c "indexFamily") "leftIndex" "hiddenIndex")))
!(unsettled "a declared term still needs the actual domain"
   (collapse (two-indices (c "indexFamily") "leftIndex" "p")))
!(answers "a family over an opaque type"
   (collapse (index-assumption "opaqueFamily" (Pi (c "Hidden") (type)))) Accepted)
!(answers "a variable at an opaque type" (collapse (index-assumption "opaqueOne" (c "Hidden"))) Accepted)
!(answers "another at the same type" (collapse (index-assumption "opaqueTwo" (c "Hidden"))) Accepted)
!(unsettled "the carrier needs its own postulate"
   (collapse (two-indices (c "opaqueFamily") "opaqueOne" "opaqueTwo")))
!(answers "an assumed index can have a type alias"
   (collapse (index-assumption "namedIndex" (c "Alias"))) Accepted)
!(unsettled "the exposed index is still checked at its written type"
   (collapse (two-indices (c "indexFamily") "namedIndex" "rightIndex")))
!(answers "a second type alias" (collapse (give "def" ("AliasAgain") 0 (type) (c "Alias"))) Accepted)
!(answers "an index with a conversion at its declaration"
   (collapse (let* (($p (typed () (c "leftIndex")))
                    ($i (step (Equation (name ("Alias")) 0 ())))
                    ($j (step (Equation (name ("AliasAgain")) 0 ())))
                    ($q (step (Conv (step (Symm (step (Trans $j $i)))) $p))))
               (claim ("convertedIndex") 0 (c "AliasAgain") (c "leftIndex") $q))) Accepted)
!(unsettled "the original index type must also reach the domain"
   (collapse (two-indices (c "indexFamily") "convertedIndex" "rightIndex")))
!(answers "a level-polymorphic carrier"
   (collapse (assume ("carrier") 1 (Sort (Succ (Param 0))))) Accepted)
(= (carrier $l) (Const ("carrier") ($l)))
!(answers "its instance in the family"
   (collapse (index-assumption "atLevel" (Pi (carrier Zero) (type)))) Accepted)
!(answers "a parameterized first index"
   (collapse (assume ("paramFirst") 1 (carrier (Param 0)))) Accepted)
!(answers "a parameterized second index"
   (collapse (assume ("paramSecond") 1 (carrier (Param 0)))) Accepted)
(= (instantiated $l)
   (kernel:distinct-indices
     (known (App (c "atLevel") (Const ("paramFirst") (Zero))))
     (known (App (c "atLevel") (Const ("paramSecond") ($l))))))
!(holds "both actual universe instances agree" (collapse (instantiated Zero)))
!(unsettled "one actual universe differs" (collapse (instantiated (Succ Zero))))

; The two types are compared under f, g, G and x. Under y the
; fresh binders are y, x, G, g, f in order of increasing index.
(= (eta-claim $i)
   (let* (($t (Pi (type) (type))) ($family (Pi $t (type))) ($input (App 0 2))
          ($expanded (Lam (type) (App $i 0))))
     (conflict "def" (Pi $t (Pi $t (Pi $family (Pi $input (App 1 $expanded)))))
                     (Lam $t (Lam $t (Lam $family (Lam $input 0)))))))
!(holds "G f cannot supply G (fun y => g y) at different local functions" (collapse (eta-claim 3)))
!(unsettled "G f can supply G (fun y => f y)" (collapse (eta-claim 4)))
(= (function-arguments $domain $left $right)
   (let* (($g (kernel:node (Local 2 (known (Pi $domain (type))))))
          ($x (kernel:node (Local 0 (known $left)))) ($y (kernel:node (Local 1 (known $right)))))
     (kernel:distinct-indices (kernel:node (App $g $x)) (kernel:node (App $g $y)))))
(= (function-type $body) (Pi (type) $body))
(= (with-result $t) (function-arguments (function-type $t) (function-type $t) (function-type $t)))
!(holds "two sort-valued functions" (collapse (with-result (type))))
!(holds "two predicate variables" (collapse (with-result (prop))))
!(unsettled "a function returning a proof" (collapse (with-result (c "P"))))
!(unsettled "a function returning a record with eta" (collapse (with-result (c "One"))))
!(unsettled "the result must expose a sort" (collapse (with-result (c "Other"))))
!(unsettled "the first function uses a different domain"
   (collapse (function-arguments (function-type (type)) (Pi (prop) (type)) (function-type (type)))))
!(unsettled "the second function uses a different domain"
   (collapse (function-arguments (function-type (type)) (function-type (type)) (Pi (prop) (type)))))

; Raw constructor records must preserve the owner and the common
; parameters, including their positions below the field binders.
(= (listed $owner $says $np $nf $result $levels $arg)
   (let* (($c (kernel:name ($owner))) ($d (kernel:name ($says))) ($k (kernel:name ($owner "mk")))
          ($u (known (Pi (type) (type)))) ($v (known (Pi (type) (Pi 0 (App (Const ($result) $levels) $arg)))))
          ($ty (Type $c (Constant $c () $u) ($k) (Says ($c) 1 0 0 false false)))
          ($decl (Ctor $k (Constant $k () $v) $v $nf (Says $d 0 $np))))
     (let true (kernel:do (ListedCtor 1 ($ty) ($decl)) (Listed 0 $k $c 0)) true)))
!(holds "a constructor returns its family" (collapse (listed "R" "R" 1 1 "R" () 1)))
!(refused "the constructor owner differs" (collapse (listed "R" "U" 1 1 "R" () 1)))
!(refused "the parameter count differs" (collapse (listed "R" "R" 0 1 "R" () 1)))
!(refused "the field count differs" (collapse (listed "R" "R" 1 2 "R" () 1)))
!(refused "the result family differs" (collapse (listed "R" "R" 1 1 "U" () 1)))
!(refused "the result has another level" (collapse (listed "R" "R" 1 1 "R" (Zero) 1)))
!(refused "the result uses a field as a parameter" (collapse (listed "R" "R" 1 1 "R" () 0)))
!(refused "a family cannot use the auxiliary prefix"
  (collapse (listed "_nested" "_nested" 1 1 "_nested" () 1)))
!(refused "the result of a recursor needs its index" (collapse (motive-record 0 (u) false 1 (App 4 0))))
!(answers "a data type cannot license K"
  (collapse (kernel:sort-permits (type) 1 1 (Features false true false false true))) false)
!(answers "a data type cannot claim impredicativity"
  (collapse (kernel:sort-permits (type) 1 1 (Features true false false false false))) false)
!(answers "large elimination of a proposition needs permission"
  (collapse (kernel:sort-permits (prop) 1 1 (Features false false false false true))) false)
!(holds "K can permit elimination of a singleton proposition"
  (collapse (kernel:sort-permits (prop) 1 1 (Features false true false false true))))
(= (as-written $params $domain)
   (let* (($x (kernel:node (Local 0 (known (type))))) ($t (known (Pi $domain (type))))
          ($record (Type 4 (Constant 4 $params $t) () (Says (4) 1 0 0 false false)))
          ((Family $_h $_e 0 $_l) (kernel:do (VisibleFamily () ($x)) (Pair 1 $record))))
     true))
!(holds "a visible parameter telescope" (collapse (as-written () (type))))
!(refused "parameter agreement needs its own typing evidence" (collapse (as-written () (prop))))
!(refused "another universe parameter list" (collapse (as-written ((Param 0)) (type))))

; In a function comparison the argument must be fresh for both
; functions. If it reuses the captured variable these would look equal.
(= (fresh-argument $left)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 0 $a)))
          ($fixed (kernel:node (Lam $a $x))) ($id (known (Lam (c "Other") 0)))
          ($t (kernel:node (Pi $a $a))))
     (if $left (kernel:separate $t $fixed $id) (kernel:separate $t $id $fixed))))
!(holds "a capture on the left" (collapse (fresh-argument true)))
!(holds "a capture on the right" (collapse (fresh-argument false)))
!(unsettled "two copies of the identity"
  (collapse (separates (Pi (c "Other") (c "Other")) (Lam (c "Other") 0) (Lam (c "Other") 0))))

; A proposed observation of an opaque application does not expose
; its argument, even when the function has the constructor's type.
!(assume ("opaquePack") 0 (Pi (c "Other") (c "Pack")))
(= (opaque-field $first)
   (let* (($a (known (c "Pack"))) ($v (kernel:node (Local 0 $a)))
          ($x (kernel:node (Local 1 (known (c "Other")))))
          ($y (kernel:node (App (known (c "opaquePack")) $x))))
     (if $first (kernel:separate $a $v $y) (kernel:separate $a $y $v))))
!(unsettled "an opaque application on the right" (collapse (opaque-field true)))
!(unsettled "an opaque application on the left" (collapse (opaque-field false)))
!(unsettled "the same constructor application twice"
  (collapse (separates (c "Pack")
     (App (Const ("Pack" "mk") ()) (Const ("Other" "mk") ()))
     (App (Const ("Pack" "mk") ()) (Const ("Other" "mk") ())))))
(= (same-on-right $domain $repeat)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($z (kernel:node (Local 2 $a))) ($next (kernel:node (Pi (known (c $domain)) $a))))
     (kernel:diagonal $next $a $x $y ($z) ((if $repeat $y $x)))))
!(holds "the right diagonal also separates" (collapse (same-on-right "Other" true)))
!(unsettled "two unrelated pairs" (collapse (same-on-right "Other" false)))
!(unsettled "successive arguments have different domains" (collapse (same-on-right "A" true)))
; The largest free index belongs to a parameter strictly before
; the family variables. The final target and bound fields do not count.
(= (usage $np $n $argument $function)
   (let* (($a (known (type))) ($x (kernel:node (Local $n $a)))
          ($member (kernel:node (Local $np $a)))
          ($domain (if $argument (kernel:node (App (known (c "Hidden")) $x)) $x))
          ($field (if $function (kernel:node (Pi $a $domain)) $domain))
          ($rest (kernel:node (Pi (kernel:node (Bound 0)) $member))))
     (kernel:field-flags $np (kernel:node (Pi $field $rest)) (Occurs false false))))
!(answers "a family's parameter" (collapse (usage 1 0 false false)) (Occurs false false))
!(answers "a higher parameter under a binder" (collapse (usage 2 1 true true)) (Occurs false false))
!(answers "the first type former" (collapse (usage 1 1 false false)) (Occurs true false))
!(answers "an auxiliary type as an argument" (collapse (usage 1 2 true false)) (Occurs true false))
!(answers "a function into the second type former" (collapse (usage 1 2 false true)) (Occurs true true))
(= (block-flag $used $arrow $permission)
   (Type 5 body () (Says (5) 1 0 0 $used (if $permission (Features false false false false true) $arrow))))
(= (check-flags $used $arrow $permission)
   (let* (($a (known (type))) ($b (kernel:node (Local 1 $a)))
          ($g (kernel:node (Pi $a $b))) ($t (kernel:node (Pi $g $b))) ($z (kernel:node (Pi $a $b)))
          ($ts ((block-flag true true $permission) (block-flag $used $arrow $permission))))
     (kernel:impossible-flags 1 $ts ((Constructor 0 head 1 $t ()) (Constructor 1 other 1 $z ())))))
!(answers "a product from an earlier constructor counts" (collapse (check-flags true true false)) false)
!(holds "a later type denies a function occurrence" (collapse (check-flags true false false)))
!(holds "a later type denies recursion" (collapse (check-flags false true false)))
!(answers "the newer permission carries no historical second bit" (collapse (check-flags true false true)) false)
!(holds "the newer permission still reports recursion" (collapse (check-flags false false true)))

; Inversion can read a field type without granting permission to use it.
(= (receiver $owner $levels)
   (kernel:node (Local 0 (known (Const ($owner) $levels)))))
(= (at-record $name $i $owner $levels)
   (kernel:projection-domain (kernel:name ($name)) $i (receiver $owner $levels)))
!(answers "the field type of a neutral"
   (collapse (at-record "Pack" 0 "Pack" ())) (Projection (Succ Zero) (known (c "Other"))))
!(refused "the domain belongs to another structure" (collapse (at-record "Blank" 0 "Pack" ())))
!(refused "the domain at another universe arity" (collapse (at-record "Pack" 0 "Pack" (Zero))))
!(refused "the constructor has only one binder" (collapse (at-record "Pack" 1 "Pack" ())))
(= (excludes-field $name)
   (kernel:proof-projection (kernel:name ($name)) 0 (receiver $name ())))
!(holds "a historical proof cannot reveal a data field" (collapse (excludes-field "HiddenData")))
!(refused "the same argument at Type gives no contradiction" (collapse (excludes-field "Pack")))
!(kernel:select Declared)
!(refused "this argument is specific to historical projections" (collapse (excludes-field "HiddenData")))
!(remove-atom &kernel:file (At "features" 0 Declared))

; A structural observation consumes one actual field, at the exact
; parameter and universe arities, before continuing through its type.
!(record-type "Fixed" (type) "Other" (Features false false true false true))
!(answers "a field at a data type without eta"
   (collapse (kernel:record-observation () (known (c "Pack")) Both)) true)
!(refused "the observation revisits its own type"
   (collapse (kernel:record-observation ((known (c "Pack"))) (known (c "Pack")) Both)))
!(refused "arity of the record's levels"
   (collapse (kernel:record-observation () (known (Const ("Pack") (Zero))) Both)))
!(refused "arity of the record's parameters"
   (collapse (kernel:record-observation () (known (App (c "Pack") (c "Other"))) Both)))
!(refused "eta is disabled at the root of the observation"
   (collapse (kernel:record-observation () (known (c "Fixed")) Both)))
!(refused "a field type must be independent of earlier fields"
   (collapse (kernel:observe-domain () (known (Pi 0 (c "Other"))) 1 Both)))
!(answers "a function can expose data after application"
   (collapse (kernel:exposes-data () (known (Pi (c "A") (c "Other"))))) true)
!(refused "a proof that returns a proof cannot expose data"
   (collapse (kernel:exposes-data () (known (Pi (c "P") (c "P"))))))
!(answers "even a malformed eta permission blocks the no-rebuild argument"
   (collapse (kernel:no-rebuild (Features false false false true false) 0 1)) false)

(= (eta-args $name $symbol $position)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local $position $a)))
          ($f (known (Const ("Pack" "mk") ()))) ($i (Symbol (kernel:name ($symbol "mk")))))
     (kernel:observe-field (known (c $name)) $i $f ($x) $i $f ($y))))
!(holds "a constructor exposes genuinely different fields" (collapse (eta-args "Pack" "Pack" 1)))
!(answers "equal fields cannot separate two constructor applications"
   (collapse (eta-args "Pack" "Pack" 0)) false)
!(answers "a different symbol does not identify this constructor"
   (collapse (eta-args "Pack" "Blank" 1)) false)
!(refused "fields do not license an eta step on a fixed record"
   (collapse (eta-args "Fixed" "Fixed" 1)))

(= (arguments-at $kind $dependent $same)
   (let* (($a (known (c $kind))) ($b (known (c "Other")))
          ($x (kernel:node (Local 0 $a))) ($y (if $same $x (kernel:node (Local 1 $a))))
          ($v (kernel:node (Local 2 $b))) ($w (kernel:node (Local 3 $b)))
          ($rest (kernel:node (Pi $b (if $dependent (kernel:node (Bound 1)) $b)))))
     (kernel:apart-args (kernel:node (Pi $a $rest)) ($x $v) ($y $w))))
!(holds "a rigid first argument separates before the result changes"
   (collapse (arguments-at "Other" true false)))
!(answers "later arguments require one instantiated telescope"
   (collapse (arguments-at "One" true false)) false)
!(holds "matching instantiated telescopes expose the next field"
   (collapse (arguments-at "One" true true)))
!(holds "a constant tail does not mention its first argument"
   (collapse (arguments-at "One" false false)))
; The same argument repeated on the right can separate the two
; spines only when there is a reason to distinguish its counterparts.
!(answers "a repeated proof is identical before any observation"
   (collapse (separates (c "P") (c "p") (c "p"))) false)
!(answers "a repeated right argument cannot distinguish two units"
   (collapse
     (let* (($a (known (c "One"))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
            ($v (kernel:node (Local 2 $a))) ($q (kernel:node (Pi $a $a))))
       (kernel:diagonal $q $a $x $y ($v) ($y)))) false)
!(answers "a telescope ending at this field offers no observations"
   (collapse (kernel:observe-domains () (known (Pi (c "Other") (c "Pack"))) 0 Both)) false)
!(refused "a field in Prop cannot distinguish neutrals"
   (collapse (kernel:exposes-data () (known (c "HiddenProof")))))

; A second occurrence still leaves the earlier product in the sum.
!(answers "a later plain recursion keeps the earlier arrow"
   (collapse (let* (($a (known (type))) ($x (kernel:node (Local 1 $a))) ($next (kernel:node (Pi $x $x))))
               (kernel:field-flags 1 $next (Occurs true true)))) (Occurs true true))

; Open the indexed record as a raw fixture. No well-formed record
; has both eta and an index.
(= (indexed-eta)
   (let* (($s (kernel:name ("IxRec"))) ($k (kernel:name ("IxRec" "mk")))
          ($kind (known (Pi (c "Other") (type)))) ($t (known (Pi (c "Other") (c "IxRec")))))
     (kernel:declare ((Constant $s () $kind) (Constant $k () $t)
                      (Inductive $s (Says ($s) 0 1 0 false (record-eta)) ($k))))))
!(indexed-eta)
!(refused "an index blocks eta comparison"
   (collapse (eta-args "IxRec" "IxRec" 1)))
!(refused "an index blocks the record observation"
   (collapse (kernel:record-observation () (known (c "IxRec")) Both)))
; An earlier projection checks whether it would export data
; from a proof. Under explicit features the declaration owns the
; permission, so the historical argument cannot refute it.
(= (historical-field)
   (kernel:family-clash (kernel:name ("HiddenData")) 0 (receiver "HiddenData" ()) (known (c "A"))))
!(holds "a proof cannot supply data in the historical family" (collapse (historical-field)))
!(kernel:select Declared)
!(refused "the local argument only applies in historical mode"
   (collapse (kernel:proof-to-data (receiver "HiddenData" ()) (known (c "A")))))
!(answers "the family argument only applies in historical mode" (collapse (historical-field)) false)
!(answers "an explicit opaque declaration requires its safety bit"
   (collapse (kernel:opaque-keys (JsonObject ()))) ((Key "isUnsafe" (Only false))))
!(remove-atom &kernel:file (At "features" 0 Declared))
!(answers "a historical opaque declaration may omit its safety bit"
   (collapse (kernel:opaque-keys (JsonObject ()))) ())

; Additional fields are selected against the remaining suffix,
; even if an earlier dependent field could not be inspected.
(= (two-observations)
   (let* (($p (known (Pi (c "P") (Pi (c "Other") (c "Pack")))))
          ($x (receiver "Other" ())) ($proof (known (c "p"))))
     (kernel:observe-domains () $p 2 (FieldsOf ($x $proof)))))
!(holds "reach the data field after a proof field" (collapse (two-observations)))

; Opening the same product on the left and right must choose a
; variable fresh for the union of both supports.
(= (separate-products $first)
   (let* (($a (known (c "Other"))) ($f (known (c "Family"))) ($x (kernel:node (Local 0 $a)))
          ($y (kernel:node (Bound 0)))
          ($outer (kernel:node (Pi $a (kernel:node (App $f $x)))))
          ($inner (kernel:node (Pi $a (kernel:node (App $f $y))))))
     (if $first (kernel:apart $outer $inner) (kernel:apart $inner $outer))))
!(kernel:do Add (Constant (kernel:name ("Family")) () (known (Pi (c "Other") (type)))))
!(kernel:do Add (Inductive (kernel:name ("Family")) (Says ((kernel:name ("Family"))) 1 0 0 false false) ()))
!(holds "fresh for the left product" (collapse (separate-products true)))
!(holds "fresh for the right product" (collapse (separate-products false)))
; Both functions are closed. Their common type mentions a local
; through a beta-redex. Opening the comparison must step over it.
(= (type-support)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 37 $a)))
          ($result (kernel:node (App (kernel:node (Lam $a $a)) $x)))
          ($t (kernel:node (Pi $a $result))) ($id (known (Lam (c "Other") 0)))
          ($fixed (known (Lam (c "Other") (Const ("Other" "mk") ()))))
          (() (collapse (match &kernel:nodes (Node Local 38 $a $_e) true)))
          (true (kernel:separate $t $fixed $id)))
     (match &kernel:nodes (Node Local 38 $a $fresh) (kernel:marks $fresh))))
!(answers "the type contributes to the fresh level"
   (collapse (type-support)) (Marks 0 39 false false))

; Even in an inconsistent local table, a duplicate entry is not
; positive evidence for the rigidity of a postulate.
(= (duplicate-assumption)
   (let* (($id (kernel:name ("Duplicate")))
          ($_first (kernel:do Add (Assumption $id)))
          ($_second (kernel:do Add (Assumption $id))))
     (kernel:rigid-family $id)))
!(refused "a postulate needs one entry" (collapse (duplicate-assumption)))

; A type parameter and two dependent type families in one scope.
; The arguments p and q prove the same proposition.
(= (local-families $choice)
   (let* (($a (kernel:node (Local 0 (known (type)))))
          ($family (known (Pi (c "P") (type))))
          ($f (kernel:node (Local 1 $family)))
          ($g (kernel:node (Local 2 $family)))
          ($fx (kernel:node (App $f (known (c "p")))))
          ($fy (kernel:node (App $f (known (c "q")))))
          ($gx (kernel:node (App $g (known (c "p")))))
          ($proof (kernel:node (Local 3 (known (c "P")))))
          ($other (kernel:node (Local 4 (known (c "P"))))))
     (case $choice
       ((Left (kernel:apart $a $fx))
        (Right (kernel:apart $fx $a))
        (Two (kernel:apart $gx $fx))
        (Same (kernel:apart $fx $fy))
        (Proof (kernel:local-type-clash $proof $other))
        (Partial (kernel:local-type-clash $f $a))
        (Extra (kernel:local-type (kernel:node (App $fx $proof))))
        (Alias (kernel:local-type-clash (known (c "Alias")) $fx))
        (InductiveLeft (kernel:apart (known (c "Other")) $fx))
        (InductiveRight (kernel:apart $fx (known (c "Other"))))
        (Family (kernel:apart $fx (known (App (c "Family") (Const ("Other" "mk") ())))))
        (Short (kernel:local-type-clash $fx (known (c "Family"))))
        (Over (kernel:local-type-clash (known (App (c "Other") (c "p"))) $fx))
        (Bare (kernel:apart $f (known (c "Other"))))
        (NotType (kernel:apart (known (c "Other")) $proof))
        (Arity (kernel:local-type $fx))))))
!(holds "a parameter and a local type application" (collapse (local-families Left)))
!(holds "a local type application and a parameter" (collapse (local-families Right)))
!(holds "different family parameters on the same proof" (collapse (local-families Two)))
!(unsettled "one local family applied to two proofs" (collapse (local-families Same)))
!(refused "a proof is not a family" (collapse (local-families Proof)))
!(refused "a partially applied family has a product as type" (collapse (local-families Partial)))
!(refused "no access beyond the family binders" (collapse (local-families Extra)))
!(refused "an alias has no local type head" (collapse (local-families Alias)))
!(answers "the index of the saturated family" (collapse (local-families Arity)) 1)

!(holds "inductive type and a saturated local family" (collapse (local-families InductiveLeft)))
!(holds "saturated local family and an inductive type" (collapse (local-families InductiveRight)))
!(holds "both families can take arguments" (collapse (local-families Family)))
!(answers "a partial inductive family is still a function" (collapse (local-families Short)) false)
!(answers "too many arguments to the inductive family" (collapse (local-families Over)) false)
!(unsettled "a partial local family is still a function" (collapse (local-families Bare)))
!(unsettled "a local proof supplies no type head" (collapse (local-families NotType)))
!(answers "indices count toward the arity"
   (collapse (kernel:inductive-head (known (App (c "IxRec") (Const ("Other" "mk") ()))))) true)
!(answers "an index may still be missing" (collapse (kernel:inductive-head (known (c "IxRec")))) false)

; Application fails only on a witnessed non-product. A leading type
; argument can create a product, and locals must already be opened.
(= (type-head $u)
   (let* (($a (known (c "Other"))) ($k (known (type)))
          ($f (kernel:node (Local 1 (kernel:node (Pi $a $k))))))
     (kernel:node (App $f $u))))
!(holds "a saturated local type family is not a product"
   (collapse (kernel:nonfunction (type-head (receiver "Other" ())))))
!(refused "the binder has not been opened"
   (collapse (kernel:nonfunction (type-head (kernel:node (Bound 0))))))
!(refused "a value at the family has no known type obstruction"
   (collapse (kernel:nonfunction (receiver "Other" ()))))
!(refused "a product after substitution"
   (collapse (kernel:nonfunction (known (Pi (c "A") (c "A"))))))
!(refused "a reducible name has no rigid obstruction"
   (collapse (kernel:nonfunction (known (c "Alias")))))

(= (other-value $s) (kernel:node (Local 1 (known (c $s)))))
(= (open-field $s) (kernel:do (FieldOf (kernel:name ($s)) (receiver $s ())) 0))
!(answers "a local carries a visible data field"
   (collapse (kernel:local-projection (open-field "Pack"))) (known (c "Other")))
!(refused "the receiver is a constructor"
   (collapse (kernel:local-projection (project "Pack" 0 "Pack" ()))))
!(refused "a proof receiver cannot supply this observation"
   (collapse (kernel:local-projection (open-field "HiddenData"))))
!(record-type "NoProj" (type) "Other" (Features false false false false true))
!(refused "the declaration bars projections"
   (collapse (kernel:local-projection (open-field "NoProj"))))
!(holds "a projected field against an independent value"
   (collapse (kernel:eliminator-apart (known (c "Other")) (open-field "Pack")
                                     (kernel:node (Local 1 (known (c "Other")))))))
!(kernel:do Add (Constant (kernel:name ("pendingField")) () (known (c "Other"))))
(= (projected-against-name)
   (kernel:eliminator-apart (known (c "Other")) (open-field "Pack") (known (c "pendingField"))))
!(refused "a fixed name alone cannot supply an independent postulate"
   (collapse (projected-against-name)))
!(kernel:do Add (Assumption (kernel:name ("pendingField"))))
!(holds "a typed postulate against a projected variable"
   (collapse (projected-against-name)))
!(refused "a projection at a different result type"
   (collapse (kernel:eliminator-apart (known (c "A")) (open-field "Pack") (other-value "A"))))
!(refused "the independent value needs the same type"
   (collapse (kernel:eliminator-apart (known (c "Other")) (open-field "Pack") (other-value "A"))))
!(refused "a projection into a unit can agree with any local"
   (collapse (kernel:eliminator-apart (known (c "One")) (open-field "Blank") (other-value "One"))))
!(refused "a proof field cannot disagree with a second proof"
   (collapse (kernel:eliminator-apart (known (c "P")) (open-field "Evidence") (other-value "P"))))
!(answers "a proposition can be observed through a predicate"
   (collapse (kernel:exposes-data () (known (Pi (c "A") (prop))))) true)
!(refused "a value at a proposition is a proof"
   (collapse (kernel:exposes-data () (known (Pi (c "A") (c "P"))))))

(= (calls-at $owner $first $second)
   (let* (($d (known (c "Other"))) ($x (kernel:node (Local 0 $d))) ($y (kernel:node (Local 1 $d)))
          ($f (kernel:node (Local 2 (kernel:node (Pi $d (known (c $first)))))))
          ($g (kernel:node (Local 3 (kernel:node (Pi $d (known (c $second))))))))
     (kernel:observe-field (known (c $owner)) (Variable 2) $f ($x)
                              (if (== $first $second) (Variable 2) (Variable 3))
                              (if (== $first $second) $f $g) ($y))))
!(holds "the same neutral call has an observable field"
   (collapse (calls-at "Pack" "Pack" "Pack")))
!(answers "the call can return a record of proofs"
   (collapse (calls-at "Evidence" "Evidence" "Evidence")) false)
!(refused "the left call has the wrong result" (collapse (calls-at "Pack" "Blank" "Pack")))
!(refused "the right call has the wrong result" (collapse (calls-at "Pack" "Pack" "Blank")))
!(refused "a field at another domain"
   (collapse (kernel:visible-field (known (c "Other")) ((receiver "A" ())) 1)))

; The parameter is the last entry in the reversed constructor spine.
(= (typed-pack)
   (let* (($s (kernel:name ("TypedPack"))) ($k (kernel:name ("TypedPack" "mk")))
          ($u (known (Pi (type) (type)))) ($t (known (Pi (type) (Pi 0 (App (c "TypedPack") 1))))))
     (kernel:declare ((Constant $s () $u) (Constant $k () $t)
                      (Inductive $s (Says ($s) 1 0 0 false (record-eta)) ($k))))))
!(typed-pack)
(= (constructor-observation $name $param)
   (let* (($a (known (App (c "TypedPack") (c "Other")))) ($p (known (c "Other")))
          ($mk (Const (kernel:name ("TypedPack" "mk")) ())) ($x (receiver "Other" ())))
     (kernel:observe-constructor $a $mk ($p) 1 1 (known (Const ($name "mk") ())) ($x (known (c $param))))))
!(holds "the selected field has the instantiated domain"
   (collapse (constructor-observation "TypedPack" "Other")))
!(refused "another constructor with the same argument"
   (collapse (constructor-observation "Pack" "Other")))
!(refused "the constructor parameter changed"
   (collapse (constructor-observation "TypedPack" "A")))

; Inverting a family application recovers a sort without typing
; its argument. Both calls below have that sort. Only the first
; binder's actual domain can make it a function of the next one.
!(answers "a proposition indexed by data"
   (collapse (assume ("AtData") 0 (Pi (c "Other") (prop)))) Accepted)
(= (dependent-call $fn $in-domain)
   (let* (($target (App (c "AtData") (App 1 0)))
          ($tail (if $in-domain (Pi $target (c "P")) $target)))
     (known (Pi (type) (Pi $fn (Pi 1 $tail))))))
(= (call-sort $fn)
   (let (Sort $l) (kernel:form (kernel:required (dependent-call $fn false)))
     (kernel:same-level $l Zero)))
!(holds "a valid dependent statement has a known sort"
   (collapse (call-sort (Pi 0 (c "Other")))))
!(holds "the bad argument also has a known outer sort" (collapse (call-sort 0)))
!(holds "the conclusion calls a value of arbitrary type"
   (collapse (kernel:bad-type "thm" (dependent-call 0 false))))
!(holds "an inner binder domain calls a value of arbitrary type"
   (collapse (kernel:bad-type "thm" (dependent-call 0 true))))
!(answers "the function consumes the preceding type parameter"
   (collapse (kernel:bad-type "thm" (dependent-call (Pi 0 (c "Other")) false))) false)
!(answers "an application in an inner domain is well typed"
   (collapse (kernel:bad-type "thm" (dependent-call (Pi 0 (c "Other")) true))) false)
!(answers "a transparent alias of a function"
   (collapse (give "def" ("DataEndo") 0 (Sort (IMax (Succ Zero) (Succ Zero)))
                   (Pi (c "Other") (c "Other")))) Accepted)
!(answers "a reducible domain can expose a function"
   (collapse (kernel:bad-type "thm" (known (Pi (c "DataEndo")
                (Pi (c "Other") (App (c "AtData") (App 1 0))))))) false)
; The product walk only opens an actual closed, let-free body.
(= (raw-call $tail)
   (kernel:bad-argument (known (Pi (App (c "Other") (c "Other")) $tail))))
!(refused "the enclosing binder has not been opened" (collapse (raw-call 1)))
!(refused "a valued let still needs substitution"
   (collapse (raw-call (Let (type) (c "Other") 0))))

!(summary refutations)
