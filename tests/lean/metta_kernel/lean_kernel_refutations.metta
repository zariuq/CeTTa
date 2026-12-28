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
!(answers "a transparent alias" (collapse (give "def" ("Alias") 0 (type) (c "A"))) Accepted)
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
!(answers "compare bodies only after matching the domains"
  (collapse (kernel:apart (known (Pi (type) 0)) (known (Pi (prop) (Pi 0 (prop)))))) false)
!(assume ("F") 0 (Pi (c "Other") (type)))
!(assume ("G") 0 (Pi (c "Other") (type)))
(= (arguments $name $second)
   (let* (($a (known (c "Other"))) ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($f (known (c "F"))) ($g (known (c $name))) ($z (if $second $y $x)))
     (kernel:apart-spines $f ($x) $g ($z))))
!(holds "distinct arguments at the same head" (collapse (arguments "F" true)))
!(answers "the same arguments at the same head" (collapse (arguments "F" false)) false)
!(answers "a different head needs a separate decision" (collapse (arguments "G" true)) false)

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
!(summary refutations)
