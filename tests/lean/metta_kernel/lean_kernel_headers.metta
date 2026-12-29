; Isolate the static part of inductive admission. None of these
; synthetic records supplies evidence for the later typing questions.
!(import! &self "lean_kernel_writer.metta")
!(start)
(= (type) (Sort (Succ Zero)))
(= (prop) (Sort Zero))
(= (T) (kernel:name ("T")))
(= (mk) (kernel:name ("T" "mk")))
(= (rec-name) (kernel:name ("T" "rec")))
(= (target) (Const ("T") ()))
(= (small) (Features false false false false false))
(= (k-small) (Features false true false false false))

; A header collision can occur even if every equation is well formed.
(= (records $k $occupied)
   (let* (($c (T)) ($r (rec-name)) ($a (known (type))) ($e (known (target)))
          ($t (Type $c (Constant $c () $a) ($k) (Says ($c) 0 0 0 false (small))))
          ($u (Ctor $k (Constant $k () $e) $e 0 (Says $c 0 0)))
          ($v (known (Pi (type) (Pi (type) (Pi (target) (App 2 0))))))
          ($rec (Recursor $r (Text () $v) () (Says ($c) 0 1 1 0 false)))
          ($fact (Constant $occupied () $a)) ($_start (kernel:do Add $fact))
          ($read (collapse (kernel:block-records ($t) ($u) ($rec))))
          ($_end (remove-atom &kernel:constants $fact)))
     $read))
(= (fresh) (kernel:name ("Older")))
!(holds "all names distinct and fresh" (records (mk) (fresh)))
!(refused "the constructor has the name of the type" (records (T) (fresh)))
!(refused "the constructor has the name of the recursor" (records (rec-name) (fresh)))
!(refused "the type already exists" (records (mk) (T)))
!(refused "the constructor already exists" (records (mk) (mk)))
!(refused "the recursor already exists" (records (mk) (rec-name)))
!(answers "the empty name has no reserved component" (collapse (kernel:auxiliary-name 0)) false)
!(holds "only the leading component is reserved"
   (collapse (kernel:auxiliary-name (kernel:name ("_nested" "T")))))
!(answers "an inner occurrence is ordinary"
   (collapse (kernel:auxiliary-name (kernel:name ("T" "_nested")))) false)
; The reader guards the written type of a family or constructor.
; These are references, independent of the name of the declaration.
(= (block-type $e)
   (let (Signature $_constant $_op) (kernel:block-signature (T) () (known $e)) true))
(= (aux-ref) (Const ("_nested" "T") ()))
!(refused "a reserved family in a domain"
   (collapse (block-type (Pi (aux-ref) (type)))))
!(refused "a reserved family under a binder"
   (collapse (block-type (Pi (type) (App 0 (aux-ref))))))
!(refused "a reserved projection owner"
   (collapse (block-type (Proj ("_nested") 0 (target)))))
!(refused "a discarded let still names its type"
   (collapse (block-type (Let (aux-ref) (type) (type)))))
!(refused "a discarded let still names its value"
   (collapse (block-type (Let (type) (aux-ref) (type)))))
!(holds "an inner component does not reserve a type"
   (collapse (block-type (Const ("T" "_nested") ()))))
!(holds "a similar component is distinct"
   (collapse (block-type (Const ("_nestedX") ()))))
!(holds "the same ordinary type in both branches"
   (collapse (block-type (Pi (target) (target)))))

(= (rule $parts $nf $body)
   (JsonObject ((JsonPair "ctor" (name $parts)) (JsonPair "nfields" $nf) (JsonPair "rhs" (term $body)))))
(= (shared $a $body)
   (let* (($t (known (Pi (type) (Pi (type) (type)))))
          ($e (rule ("T" "mk") 0 (Lam $a (Lam (type) $body)))))
     (let true (kernel:do (SharedHeader 2 1 $t) $e) true)))
!(holds "the branch refers to the only minor" (collapse (shared (type) 0)))
!(refused "an earlier argument has the right arity but is no minor" (collapse (shared (type) 1)))
!(refused "the recursor and clause start at different domains" (collapse (shared (prop) 0)))
!(holds "a branch at the first binder"
   (collapse (kernel:minor-arity (known (Pi (type) (type))) 1 0 (known 0))))
!(refused "no binder before the first"
   (collapse (kernel:minor-arity (known (Pi (type) (type))) 1 0 (known 1))))
!(refused "a field variable is not a minor"
   (collapse (kernel:minor-arity (known (Pi (type) (Pi (type) (type)))) 1 1 (known 0))))

(= (inspect-rule $name $fields $result)
   (let* (($c (T)) ($k (mk)) ($t (known (Pi (type) (target))))
          ($ctor (Ctor $k (Constant $k () $t) $t 1 (Says $c 0 0)))
          ($body (Lam (type) (Lam (type) (Lam (type) $result))))
          ($r (rule $name $fields $body)))
     (let true (kernel:do (RuleHeader ($ctor) ($k) 0 1 1 ((rec-name))) (Pair $k $r)) true)))
!(holds "the actual constructor applied to its field"
   (collapse (inspect-rule ("T" "mk") 1 (App 1 0))))
!(refused "another constructor in its place"
   (collapse (inspect-rule ("T" "other") 1 (App 1 0))))
!(refused "the equation claims two fields"
   (collapse (inspect-rule ("T" "mk") 2 (App 1 0))))
!(refused "the head selects another minor"
   (collapse (inspect-rule ("T" "mk") 1 (App 2 0))))
!(refused "the minor argument must be the field"
   (collapse (inspect-rule ("T" "mk") 1 (App 1 1))))
!(refused "an extra application is not a recursive call"
   (collapse (inspect-rule ("T" "mk") 1 (App (App 1 0) (target)))))
!(refused "an unrelated recursor cannot be invoked"
   (collapse (inspect-rule ("T" "mk") 1 (App (App 1 0) (Const ("U" "rec") ())))))

(= (primary $header $info $sort $first $levels $ne $nf $k)
   (let* ((($np $ni $nested $nr $nm) $header) ($c (T)) ($ctor (mk))
          ($a (known (if (== $np 0) $sort (Pi (type) $sort))))
          ($p (if $ne ((Param 0)) ()))
          ($ty (Type $c (Constant $c $p $a) ($ctor) (Says ($c) $np $ni $nested false $info)))
          ($e (known (Pi $first (type))))
          ($r (Recursor (rec-name) (Text $levels $e) () (Says ($c) $np 1 $nm $nr $k)))
          ($d (Ctor $ctor (Constant $ctor $p $a) $a $nf (Says $c 0 $np))))
     (let true (kernel:do (Primary ($d) ($r) 1 $info ($ctor)) $ty) true)))
(= (ordinary $h) (primary $h (small) (type) (type) () false 0 false))
!(holds "the recursor header matches" (collapse (ordinary (0 0 0 0 1))))
!(refused "the recursor has another number of indices" (collapse (ordinary (0 0 0 1 1))))
!(refused "a minor too many on an ordinary type" (collapse (ordinary (0 0 0 0 2))))
!(holds "a container can supply no extra minors" (collapse (ordinary (0 0 1 0 1))))
!(holds "a container can supply an extra minor" (collapse (ordinary (0 0 1 0 2))))
!(refused "too few minors for the primary constructors" (collapse (ordinary (0 0 1 0 0))))
!(refused "a recursor at a different parameter"
   (collapse (primary (1 0 0 0 1) (small) (type) (prop) () false 0 false)))
!(refused "a data type cannot use K"
   (collapse (primary (0 0 0 0 1) (k-small) (type) (type) () false 0 true)))
!(holds "K at a singleton proposition"
   (collapse (primary (0 0 0 0 1) (k-small) (prop) (type) () false 0 true)))
!(refused "K at a constructor with a field"
   (collapse (primary (0 0 0 0 1) (k-small) (prop) (type) () false 1 true)))
!(holds "a nonempty universe parameter list"
   (collapse (primary (0 0 0 0 1) (small) (type) (type) (u) true 0 false)))
!(refused "an extra recursor universe on a small type"
   (collapse (primary (0 0 0 0 1) (small) (type) (type) (u) false 0 false)))

; No fields have been opened at an indexed family until its entire
; product is consumed. In particular its codomain has to be a sort.
(= (result-at $type)
   (let* (($t (known $type)) ($h (kernel:node (Local 0 $t)))
          ($view (Reading (Put -1 () ()) Zero ((Family $h $t 0 Zero)))))
     (kernel:indices $view () 0 () $h)))
!(answers "a fully supplied result" (collapse (result-at (type))) ())
!(refused "a missing index" (collapse (result-at (Pi (type) (type)))))
; In an empty historical family there are no rules to reveal
; a mistaken elimination target. Check the header itself.
(= (old-empty $levels)
   (let* (($c (T)) ($u (known (prop))) ($t (Type $c (Constant $c () $u) () (Says ($c) 0 0 0 false false)))
          ($r (Recursor (rec-name) (Text $levels $u) () (Says ($c) 0 1 0 0 false))))
     (kernel:do (Primary () ($r) 1 false ()) $t)))
!(holds "the empty older type eliminates into data" (collapse (old-empty (u))))
!(refused "the older empty type cannot hide large elimination" (collapse (old-empty ())))
!(answers "a nullary proposition also requires the higher universe"
   (collapse (kernel:historical-permissions (known (prop)) 1 ((Ctor k t e 0 header)) true true)) false)
!(answers "a strictly ordered field prefix"
   (collapse (kernel:field-prefix 2 ((known 1) (known 0) more))) (more))
!(refused "skipping to the last field" (collapse (kernel:field-prefix 2 ((known 0)))))
(= (listed-fields $nf)
   (let* (($c (T)) ($k (mk)) ($t (known (type))) ($p (known (Pi (type) (target))))
          ($ty (Type $c (Constant $c () $t) ($k) (Says ($c) 0 0 0 false false)))
          ($d (Ctor $k (Constant $k () $p) $p $nf (Says $c 0 0))))
     (kernel:do (ListedCtor 0 ($ty) ($d)) (Listed 0 $k $c 0))))
!(holds "one field, no parameters" (collapse (listed-fields 1)))
!(refused "a field was omitted from a nullary header" (collapse (listed-fields 0)))
(= (unshown-data $t)
   (kernel:do HiddenData (Ctor 1 c (known $t) 1 (Says 2 0 1))))
!(holds "a parameter does not hide a later data field"
   (collapse (unshown-data (Pi (type) (Pi (type) (target))))))
!(answers "a let needs its separate evidence"
   (collapse (unshown-data (Pi (type) (Pi (type) (Let (type) (prop) (target)))))) false)

; A parameter belongs to every type and constructor in the block.
(= (parameter-test $type $ctor)
   (let* (($t (known (Pi (type) (prop)))) ($u (known (Pi $type (prop)))) ($v (known (Pi $ctor (target))))
          ($one (Type 1 (Constant 1 () $t) (3) (Says (1 2) 1 0 0 false false)))
          ($two (Type 2 (Constant 2 () $u) () (Says (1 2) 1 0 0 false false)))
          ($d (Ctor 3 (Constant 3 () $v) $v 0 (Says 1 0 1))))
     (kernel:oversize ($one $two) ($d))))
!(answers "one shared parameter" (collapse (parameter-test (type) (type))) false)
!(holds "a different parameter on the second type" (collapse (parameter-test (prop) (type))))
!(holds "a different parameter on a constructor" (collapse (parameter-test (type) (prop))))
!(answers "the next binder after the parameters belongs to the field"
   (collapse (kernel:other-domain 1 (known (Pi (type) (Pi (type) (type))))
                                      (known (Pi (type) (Pi (prop) (type)))))) false)
!(holds "a level above the ceiling after the parameter"
   (collapse (kernel:do (Wide 1 Zero) (Ctor 1 c (known (Pi (type) (Pi (prop) (target)))) 1 (Says 2 0 1)))))
!(answers "a closed header reveals its index count and universe"
   (collapse (kernel:container-shape (known (Pi (type) (prop))))) (ContainerShape 0 1 Zero))
!(refused "a loose variable prevents classifying the header"
   (collapse (kernel:container-shape (known (Pi 0 (prop))))))
!(refused "classifying an unexpanded let is deferred"
   (collapse (kernel:container-shape (known (Pi (Let (type) (prop) (prop)) (prop))))))
(= (level-test $np)
   (let* (($owner (kernel:name ("Nested"))) ($ctor (kernel:name ("Nested" "mk")))
          ($u (known (type))) ($p (kernel:node (Local 0 $u))) ($q (kernel:node (Pi $p $u)))
          ($info (Inductive $owner (Says ($owner) 0 1 0 false false) ($ctor)))
          ($t (Constant $owner () $q)) ($_add (kernel:each Add ($info $t)))
          ($answer (kernel:do (BadContainer $np (Succ Zero) false) (known (Const ("Nested") ()))))
          ($_ind (remove-atom &kernel:inductives $info)) ($_type (remove-atom &kernel:constants $t)))
     $answer))
!(answers "the last parameter is in scope" (collapse (level-test 1)) false)
!(holds "a family variable is outside the block parameters" (collapse (level-test 0)))
!(summary headers)
