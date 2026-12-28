; Declarations: names, theorems, axioms, and the claims of lets.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (A) (Const ("A") ()))
(= (a) (Const ("a") ()))
(= (b) (Const ("b") ()))
(= (P) (Const ("P") ()))
(= (p) (Const ("p") ()))
(= (line $e) (typed () $e))
!(assume ("A") 0 (Sort (Succ Zero)))
!(assume ("a") 0 (A))
!(assume ("b") 0 (A))
!(assume ("P") 0 (Sort Zero))
!(assume ("p") 0 (P))
!(answers "a name for a" (collapse (give "def" ("a2") 0 (A) (a))) Accepted)
!(answers "a name for A" (collapse (give "def" ("E") 0 (Sort (Succ Zero)) (A))) Accepted)
!(answers "a name for P" (collapse (give "def" ("Q") 0 (Sort Zero) (P))) Accepted)
(= (a2-is-a) (step (Equation (name ("a2")) 0 ())))
(= (E-is-A) (step (Equation (name ("E")) 0 ())))
(= (Q-is-P) (step (Equation (name ("Q")) 0 ())))

; A head observation follows a returned argument, which is a strict
; subterm. It may stop at another exposed head without normalizing it.
!(answers "the returned argument is observed"
  (collapse (kernel:observe (known (App (Lam (A) 0) (Const ("a2") ()))))) (known (a)))
!(answers "a different result is exposed once"
  (collapse (kernel:observe (known (App (Lam (A) (Const ("a2") ())) (b))))) (known (Const ("a2") ())))

; The kernel hears nothing new before a goal is proved. A test that has no right proof gives
; the goal up.
(= (give-up) (change-state! &kernel:asked Nothing))
; WRONG shall be refused for the goal of a record, and RIGHT accepted afterwards.
(= (tried $goal $wrong $right)
   (let* (($_goal $goal) ($found (collapse (kernel:hear $wrong))) ($verdict (collapse (kernel:hear $right)))
          ($_ (give-up)))
     (if (== $found ()) $verdict wrong-proof-accepted)))
(= (wrong $title $goal $wrong $right $answer) (verdict $title (== (tried $goal $wrong $right) ($answer))))
(= (hopeless $title $goal $wrong)
   (let* (($_goal $goal) ($found (collapse (kernel:hear $wrong))) ($_ (give-up))) (verdict $title (== $found ()))))

; ---- Names.
!(refused "a name that is taken" (collapse (axiom-record ("A") 0 (P))))
!(refused "a definition with a name that is taken" (collapse (value-record "def" ("a") 0 (A) (b))))
!(refused "a name of the quotient" (collapse (axiom-record ("Quot" "mk") 0 (P))))
!(refused "another one" (collapse (value-record "def" ("Quot") 0 (A) (a))))
; Even a pending goal placed past the reader has no right to publish these names.
(= (pending-axiom $name) (kernel:ask (Axiom (Constant (kernel:name $name) () (known (P))) ())))
(= (pending-def $name $value)
   (kernel:ask (Value "def" (Constant (kernel:name $name) () (known (A))) (known $value) ())))
!(hopeless "occupied name at publication" (pending-axiom ("A")) (Proof (line (P)) () ()))
!(hopeless "occupied definition at publication" (pending-def ("a") (b)) (Proof (line (A)) (line (b)) ()))
!(hopeless "reserved axiom at publication" (pending-axiom ("Quot" "mk")) (Proof (line (P)) () ()))
!(hopeless "reserved definition at publication" (pending-def ("Quot") (a)) (Proof (line (A)) (line (a)) ()))
!(answers "a name that only looks like it" (collapse (assume ("Quot" "other") 0 (A))) Accepted)

; Even with a well-formed goal, its assumption must cite the same name.
(= (axiom-permission $other)
   (let* (($id (kernel:name ("P"))) ($goal (Constant $id () (known (Sort Zero)))))
     (kernel:permission "standard" (Axiom $goal ()) (cons $goal (cons (Assumption $other) ())))))
!(answers "a policy decline identifies the pending axiom"
  (collapse (axiom-permission (kernel:name ("P")))) (Barred (kernel:name ("P"))))
!(refused "a policy decline cannot cite a different assumption"
  (collapse (axiom-permission (kernel:name ("A")))))

; ---- Kinds that are not read.
(= (fields $c $more)
   (let* (($n (name ($c))) ($i (term (A))) ($j (term (a))))
     (cons (JsonPair "levelParams" (JsonArray ())) (cons (JsonPair "name" $n) (cons (JsonPair "type" $i)
       (cons (JsonPair "value" $j) $more))))))
!(refused "an unsafe definition" (collapse (declare "def" (fields "k1" ((JsonPair "safety" "unsafe"))))))
!(refused "a partial definition" (collapse (declare "def" (fields "k1" ((JsonPair "safety" "partial"))))))
!(refused "an unsafe opaque constant" (collapse (declare "opaque" (fields "k1" ((JsonPair "isUnsafe" true))))))
!(refused "a kind that is none" (collapse (declare "lemma" (fields "k1" ()))))
!(refused "an unsafe axiom"
  (collapse (let* (($n (name ("k1"))) ($i (term (A))))
              (declare "axiom" ((JsonPair "isUnsafe" true) (JsonPair "levelParams" (JsonArray ())) (JsonPair "name" $n)
                                (JsonPair "type" $i))))))

; ---- Theorems. The first line is for the statement.
(= (thm $c) (value-record "thm" ($c) 0 (P) (p)))
(= (right-thm) (Proof (line (P)) (line (p)) ()))
!(wrong "a theorem without a line for its statement" (thm "t1") (Proof () (line (p)) ()) (right-thm) Accepted)
!(wrong "with a line for another statement" (thm "t2") (Proof (line (Const ("Q") ())) (line (p)) ()) (right-thm) Accepted)
!(wrong "with an equation to it" (thm "t3") (Proof (Q-is-P) (line (p)) ()) (right-thm) Accepted)
!(answers "with an equation from it"
  (collapse (let $_goal (thm "t4") (kernel:hear (Proof (step (Symm (Q-is-P))) (line (p)) ())))) Accepted)
!(hopeless "a theorem about data" (value-record "thm" ("t5") 0 (A) (a)) (Proof (line (A)) (line (a)) ()))
!(answers "an implication, whose sort is written otherwise"
  (collapse (give "thm" ("t6") 0 (Pi (P) (P)) (Lam (P) 0))) Accepted)

; A line c = c : T through a function of a variable for a proof of P: it rests on this variable.
(= (through $i $n)
   (let* (($h (step (Var $n (line (P))))) ($k (step (Beta ($h) $i ($h))))) (step (Trans (step (Symm $k)) $k))))
; An inductive family is reconstructed from a closed line whose type
; exposes a sort. Both near misses below are genuine derivations.
(= (formation-candidate $parameters $xs $type $i)
   (let* (($c (kernel:name ("Candidate"))) ($s (known $type))
          ($t (Type $c (Constant $c $parameters $s) () ())))
     (kernel:do (OwnFamily () $xs) (Pair (size-atom $xs) (Pair $t $i)))))
(= (type-candidate $i) (formation-candidate () () (Sort Zero) $i))
(= (candidate-at $type)
   (let* (($x (kernel:node (Local 0 (known $type)))) ($family (Pi (P) (Sort Zero))))
     (formation-candidate () ($x) $family (line $family))))
(= (unevaluated-sort)
   (let* (($u (line (Sort (Succ Zero)))) ($x (step (Var 0 (line (P)))))
          ($j (step (Beta ($x) $u ((line (p)))))))
     (step (Conv (step (Symm $j)) (line (Sort Zero))))))
!(holds "a closed family in a sort"
   (collapse (let (Family $_h $_t 0 Zero) (type-candidate (line (Sort Zero))) true)))
!(refused "a family must use the block universe parameters"
   (collapse (formation-candidate ((Param 0)) () (Sort Zero) (line (Sort Zero)))))
!(refused "a formation line refers to the written type"
   (collapse (formation-candidate () () (Sort (Succ Zero)) (line (Sort Zero)))))
!(holds "a parameter matches the stated domain"
   (collapse (let (Family $_h $_t 0 Zero) (candidate-at (P)) true)))
!(refused "substitution cannot silently change the parameter domain"
   (collapse (candidate-at (A))))
!(refused "the formation line of a family must be closed"
   (collapse (type-candidate (through (line (Sort Zero)) 0))))
!(holds "a convertible sort can be exposed by a separate step"
   (collapse (let (Proved () $_t $_r $k) (kernel:line (unevaluated-sort))
               (let (App $_f $_x) (kernel:form $k) true))))
!(refused "a family must present its sort before reconstruction"
   (collapse (type-candidate (unevaluated-sort))))

!(wrong "a statement that rests on an assumption" (thm "t7") (Proof (through (line (P)) 0) (line (p)) ()) (right-thm) Accepted)
!(wrong "a proof that rests on an assumption" (thm "t8") (Proof (line (P)) (through (line (p)) 0) ()) (right-thm) Accepted)

!(wrong "a value at another name of its type" (value-record "def" ("t9") 0 (A) (a))
  (Proof (line (A)) (step (Conv (step (Symm (E-is-A))) (line (a)))) ()) (Proof (line (A)) (line (a)) ()) Accepted)

; ---- The declared type of every value is a type.
(= (a-value $kind $c) (value-record $kind ($c) 0 (A) (a)))
(= (right-value) (Proof (line (A)) (line (a)) ()))
!(wrong "a definition without a line for its type" (a-value "def" "s1") (Proof () (line (a)) ()) (right-value) Accepted)
!(wrong "an opaque constant without one" (a-value "opaque" "s2") (Proof () (line (a)) ()) (right-value) Accepted)
!(wrong "with a line for another type" (a-value "def" "s3") (Proof (line (P)) (line (a)) ()) (right-value) Accepted)
!(wrong "with an equation to its type" (a-value "def" "s4") (Proof (E-is-A) (line (a)) ()) (right-value) Accepted)
!(wrong "with a line that rests on an assumption" (a-value "def" "s5") (Proof (through (line (A)) 0) (line (a)) ()) (right-value) Accepted)
!(answers "with an equation from its type"
  (collapse (let $_goal (a-value "def" "s6") (kernel:hear (Proof (step (Symm (E-is-A))) (line (a)) ())))) Accepted)
!(hopeless "a definition whose declared type is an element" (value-record "def" ("s7") 0 (a) (a)) (Proof (line (a)) (line (a)) ()))
!(hopeless "a definition whose declared type is a function" (value-record "def" ("s8") 0 (Lam (A) 0) (a))
  (Proof (line (Lam (A) 0)) (line (a)) ()))
!(hopeless "a definition whose declared type reduces to a type, with a line for that"
  (value-record "def" ("s9") 0 (App (Lam (Sort (Succ Zero)) 0) (A)) (a)) (Proof (line (A)) (line (a)) ()))

; ---- Axioms.
(= (axiom $c) (axiom-record ($c) 0 (A)))
(= (right-axiom) (Proof (line (A)) () ()))
!(wrong "an axiom without a line" (axiom "c1") (Proof () () ()) (right-axiom) Accepted)
!(wrong "an axiom with a line for another type" (axiom "c2") (Proof (line (P)) () ()) (right-axiom) Accepted)
!(hopeless "an axiom that is no type" (axiom-record ("c3") 0 (a)) (Proof (line (a)) () ()))

; ---- Lets. (Let A V B) is let x : A := V in B.
(= (with-let $c) (value-record "def" ($c) 0 (A) (Let (A) (a) 0)))
(= (proof $ks) (Proof (line (A)) (line (a)) $ks))
!(wrong "a let without a line for its value" (with-let "l1") (proof ()) (proof ((line (a)))) Accepted)
!(wrong "a let in a second declaration" (with-let "l2") (proof ()) (proof ((line (a)))) Accepted)
!(wrong "a let with a line for another value" (with-let "l3") (proof ((line (b)))) (proof ((line (a)))) Accepted)
!(wrong "a let with a line too many" (with-let "l4") (proof ((line (a)) (line (a)))) (proof ((line (a)))) Accepted)
!(wrong "with an equation to it" (with-let "l5") (proof ((a2-is-a))) (proof ((line (a)))) Accepted)
!(answers "with an equation from it" (collapse (let $_goal (with-let "l6") (kernel:hear (proof ((step (Symm (a2-is-a)))))))) Accepted)
!(wrong "with its value at another name of the type" (with-let "l7")
  (proof ((step (Conv (step (Symm (E-is-A))) (line (a)))))) (proof ((line (a)))) Accepted)
!(wrong "with a line that rests on an assumption" (with-let "l8") (proof ((through (line (a)) 0))) (proof ((line (a)))) Accepted)
!(hopeless "a let of a wrong type, whose variable is not used"
  (value-record "def" ("l9") 0 (A) (Let (A) (p) (a))) (proof ((line (p)))))
; Below a binder the line may rest on the variable of the binder, and on no other.
(= (x-line) (step (Var 0 (line (A)))))
(= (function $c) (value-record "def" ($c) 0 (Pi (A) (A)) (Lam (A) (Let (A) 0 0))))
(= (function-proof $k) (Proof (line (Pi (A) (A))) (line (Lam (A) 0)) ($k)))
!(wrong "a let below a binder, with a further assumption" (function "m1") (function-proof (through (x-line) 1))
  (function-proof (x-line)) Accepted)
; It may also rest on a variable around the let that the value and the type do not mention:
; here x around (let y : A := a in x), where a = a is proved by way of (fun z => a) x. A let
; that mentions no variable at all is read without those around it.
(= (by-way-of $i $x)
   (let* (($z (step (Var 90 (line (A))))) ($k (step (Beta ($z) $i ($x))))) (step (Trans (step (Symm $k)) $k))))
(= (around $c) (value-record "def" ($c) 0 (Pi (A) (A)) (Lam (A) (Let (A) (a) 1))))
!(answers "a line that rests on a variable around the let"
  (collapse (let* (($_goal (around "m4")) ($k (by-way-of (line (a)) (x-line)))) (kernel:hear (Proof (line (Pi (A) (A))) (line (Lam (A) 0)) ($k))))) Accepted)
(= (by-itself $c) (value-record "def" ($c) 0 (Pi (A) (A)) (Lam (A) (Let (A) (a) 0))))
!(wrong "the same for a let without variables" (by-itself "m6")
  (Proof (line (Pi (A) (A))) (line (Lam (A) (a))) ((by-way-of (line (a)) (x-line))))
  (Proof (line (Pi (A) (A))) (line (Lam (A) (a))) ((line (a)))) Accepted)
!(wrong "the same for a let that is not below the variable" (with-let "m5") (proof ((by-way-of (line (a)) (x-line)))) (proof ((line (a)))) Accepted)
!(wrong "a let in the type of an axiom" (axiom-record ("m2") 0 (Let (Sort (Succ Zero)) (A) 0)) (Proof (line (A)) () ())
  (Proof (line (A)) () ((line (A)))) Accepted)
!(wrong "a let in the type of a let" (value-record "def" ("m3") 0 (A) (Let (Let (Sort (Succ Zero)) (A) 0) (a) 0))
  (proof ((line (a)))) (proof ((line (a)) (line (A)))) Accepted)

; Parameter, motive and minor types are shared between the
; recursor signature and every computation equation.
(= (common-domain $n $a $b) (kernel:shared-binders $n (known $a) (known $b)))
!(answers "a shared dependent prefix"
   (collapse (common-domain 2 (Pi (A) (Pi 0 (A))) (Lam (A) (Lam 0 0)))) true)
!(answers "an altered second domain"
   (collapse (common-domain 2 (Pi (A) (Pi 0 (A))) (Lam (A) (Lam (P) 0)))) false)
!(answers "field domains are outside the prefix"
   (collapse (common-domain 1 (Pi (A) (Pi 0 (A))) (Lam (A) (Lam (P) 0)))) true)
!(answers "an auxiliary rule selects a minor under the fields"
   (collapse (kernel:selects-minor (known (App 2 0)) 2 3)) true)
!(answers "a field is not a minor" (collapse (kernel:selects-minor (known 1) 2 3)) false)
!(answers "a motive is not a minor" (collapse (kernel:selects-minor (known 5) 2 3)) false)
!(refused "a global cannot replace a minor"
   (collapse (kernel:selects-minor (known (App (a) 2)) 2 3)))

(= (minor-inputs $body)
   (kernel:minor-arity (known (Pi (A) (Pi (Pi (A) (Pi (A) (A))) (A)))) 2 1 (known $body)))
!(answers "a field and its recursive hypothesis" (collapse (minor-inputs (App (App 1 0) 0))) true)
!(answers "a missing recursive hypothesis" (collapse (minor-inputs (App 1 0))) false)
!(answers "an extra recursive hypothesis" (collapse (minor-inputs (App (App (App 1 0) 0) 0))) false)

; Repeating h x x at type A. The untouched tail still refers to
; the seed and the last value, including underneath an abstraction.
!(answers "a binary operation" (collapse (assume ("h") 0 (Pi (A) (Pi (A) (A))))) Accepted)
(= (apply-h $x $y) (App (App (Const ("h") ()) $x) $y))
(= (twice $x) (apply-h $x $x))
(= (repeat-four $body)
   (Let (A) (a)
     (Let (A) (twice 0)
       (Let (A) (twice 0)
         (Let (A) (twice 0)
           (Let (A) (twice 0) $body))))))
(= (fourth) (twice (twice (twice (twice (a))))))
(= (opened-tail $body)
   (let $_ (kernel:forget-lets)
     (kernel:expanded () (known (repeat-four $body)))))
!(answers "the last value and the seed"
   (collapse (opened-tail (apply-h 0 4))) (known (apply-h (fourth) (a))))
!(answers "an open claim and the two initial values"
   (collapse (size-atom (get-state &kernel:claims))) 3)
(= (first-line) (line (twice (a))))
(= (step-line) (line (Lam (A) (twice 0))))
!(holds "the typed step can be substituted three times"
   (collapse (proves (step (Repeated 3 (first-line) (step-line))) (fourth) (fourth) (A))))
!(answers "a shorter run with the same seed and step"
   (collapse (let $_ (kernel:forget-lets)
     (kernel:expanded () (known (Let (A) (a)
       (Let (A) (twice 0) (Let (A) (twice 0) (Let (A) (twice 0) 0))))))))
   (known (twice (twice (twice (a))))))
!(holds "the second length has its own evidence"
   (collapse (proves (step (Repeated 2 (first-line) (step-line)))
                     (twice (twice (twice (a)))) (twice (twice (twice (a)))) (A))))
!(holds "the first length still denotes its original result"
   (collapse (proves (step (Repeated 3 (first-line) (step-line))) (fourth) (fourth) (A))))
!(refused "the actual number of applications matters"
   (collapse (step (Repeated 4 (first-line) (step-line)))))
!(refused "a huge unobserved count does not start substitution"
   (collapse (step (Repeated 18446744073709551616 (first-line) (step-line)))))
!(refused "the seed differs" (collapse (step (Repeated 3 (line (a)) (step-line)))))
!(refused "the body differs" (collapse (step (Repeated 3 (first-line) (line (Lam (A) 0))))))
!(answers "an intermediate use keeps its own binding"
   (collapse (opened-tail 1)) (known (twice (twice (twice (a))))))
!(answers "a local binder is not an index into the chain"
   (collapse (opened-tail (Lam (A) (apply-h 0 (apply-h 1 5)))))
   (known (Lam (A) (apply-h 0 (apply-h (fourth) (a))))))
!(answers "a local binder cannot hide an intermediate use"
   (collapse (opened-tail (Lam (A) (apply-h 0 2))))
   (known (Lam (A) (apply-h 0 (twice (twice (twice (a))))))))
!(refused "an index outside the chain and the seed" (collapse (opened-tail 5)))
!(refused "a changed inner type is not the common step"
   (collapse (let* (($t (kernel:node (Typed (known (A)) (known (twice 0)))))
                    ($body (known (Let (A) (twice 0) (Let (P) (twice 0) 0)))))
               (kernel:repeat () $t $body (known (a))))))
!(refused "a changed inner value is not the common step"
   (collapse (let* (($t (kernel:node (Typed (known (A)) (known (twice 0)))))
                    ($body (known (Let (A) (twice 0) (Let (A) 0 0)))))
               (kernel:repeat () $t $body (known (a))))))

(= (run-claim $name $swap)
   (let* (($_decl (value-record "def" ($name) 0 (A) (repeat-four 0)))
          ($i (first-line)) ($j (step-line)) ($last (step (Repeated 3 $i $j)))
          ($ks (if $swap ($i $j (line (a))) ($j $i (line (a)))))
          ($seen (collapse (kernel:hear (Proof (line (A)) $last $ks))))
          ($_reset (give-up)))
     $seen))
!(answers "a repeated declaration has all its proofs" (collapse (run-claim "applied" false)) (Accepted))
!(answers "swapping the seed and step claims cannot publish" (collapse (run-claim "forged" true)) ())
!(holds "the failed declaration is still fresh" (collapse (kernel:do Fresh (kernel:name ("forged")))))
!(refused "a seed depending on a different local assumption"
  (collapse (step (Repeated 3 (through (first-line) 0) (step-line)))))
!(refused "an open step cannot type a closed iteration"
  (collapse (step (Repeated 3 (first-line) (through (step-line) 0)))))
!(answers "a function from A to P does not give a closed step at A"
   (collapse (kernel:diagonal-type (known (A)) (known (Pi (A) (P))) ((known 0)))) false)
!(refused "a dependent domain cannot be treated as constant"
   (collapse (kernel:diagonal-type (known (A)) (known (Pi (A) (Pi 0 (A)))) ((known 0) (known 0)))))
; A malformed outer let must be rejected before collecting any claims.
!(holds "a loose outer term cannot install a let obligation"
   (collapse (let* (($_empty (kernel:forget-lets))
                    (() (collapse (kernel:expanded () (known (Let (A) (a) 1))))))
               (== (get-state &kernel:claims) ()))))
!(refused "the first repeated binding must match as well"
   (collapse (let* (($t (kernel:node (Typed (known (A)) (known (twice 0)))))
                    ($body (known (Let (A) 0 (Let (A) (twice 0) 0)))))
               (kernel:repeat () $t $body (known (a))))))
(= (repeat-at $type $value $seed)
   (let* (($typed (kernel:node (Typed (known $type) (known $value))))
          ($body (known (Let $type $value (Let $type $value 0)))))
     (kernel:repeat () $typed $body $seed)))
!(refused "a seed with a free local cannot be iterated in the empty context"
   (collapse (repeat-at (A) (twice 0) (kernel:node (Local 0 (known (A)))))))
!(refused "a constant is not an application of the step to its argument"
   (collapse (repeat-at (A) (a) (known (a)))))
!(refused "a beta redex is outside the constant-head shortcut"
   (collapse (repeat-at (A) (App (Lam (A) 0) 0) (known (a)))))
!(refused "only diagonal applications may share the open step"
   (collapse (repeat-at (A) (apply-h (a) 0) (known (a)))))
!(refused "another loose variable is not the immediately preceding value"
   (collapse (kernel:diagonal-type (known (A)) (known (Pi (A) (A))) ((known 1)))))
!(answers "a changed binding terminates a run before the residual let"
   (collapse (let* (($t (kernel:node (Typed (known (A)) (known (twice 0)))))
                    ($body (known (Let (A) (a) 0))))
               (kernel:run $t $body 2)))
   (Run 2 (known (Let (A) (a) 0))))

; The cached iteration is keyed by a term and its seed. A conversion
; of a line can leave both terms unchanged but change a claimed type.
(= (converted-iteration $which)
   (let* (($alias (step (Symm (E-is-A)))) ($t (line (A))) ($v (step (Var 0 $t)))
          ($source (if (== $which Result) $t $alias))
          ($target (if (== $which Domain) $t $alias))
          ($change (step (Bind Pi $v $source $target)))
          ($j (step (Conv $change (step-line))))
          ($i (if (== $which Abstraction) (step (Conv $alias (first-line))) (first-line))))
     (step (Repeated 3 $i $j))))
!(refused "the source of the step must have the seed type"
          (collapse (converted-iteration Domain)))
!(refused "the step must preserve the seed type" (collapse (converted-iteration Result)))
!(refused "the lambda's own domain still matters after conversion"
          (collapse (converted-iteration Abstraction)))

; Exercise the closure guard even with an unexpanded candidate domain
; at the boundary of the local inverse-type table.
(= (pending-domain)
   (let* (($a (Let (A) (a) (A))) ($c (kernel:name ("pending")))
          ($shape (known (Pi $a $a))) ($pending (Constant $c () $shape))
          ($_put (kernel:do Add $pending))
          ($got (collapse (repeat-at $a (App (Const ("pending") ()) 0) (known (a)))))
          ($_drop (remove-atom &kernel:constants $pending)))
     $got))
!(refused "an unexpanded step domain cannot be cached as closed" (pending-domain))

; The two earlier editions expose the proof. The newest publishes
; only the type. The producer can still compare two proofs of P.
(= (typed-proof $c)
   (let $body (Const ($c) ()) (proves (line $body) $body $body (P))))
(= (revealed $c)
   (proves (step (Equation (name ($c)) 0 ())) (Const ($c) ()) (p) (P)))
!(holds "a historical theorem has an equation" (collapse (revealed "t1")))
!(kernel:select Intermediate)
!(answers "a 4.37 proof is checked" (collapse (give "thm" ("middle") 0 (P) (p))) Accepted)
!(holds "an intermediate theorem has an equation" (collapse (revealed "middle")))
!(kernel:select Declared)
!(answers "a 4.38 proof is checked" (collapse (give "thm" ("latest") 0 (P) (p))) Accepted)
!(holds "the revised theorem still has a type" (collapse (typed-proof "latest")))
!(refused "the revised theorem has no unfolding step"
  (collapse (step (Equation (name ("latest")) 0 ()))))
!(answers "a definition with a proof as its value" (collapse (give "def" ("exposed") 0 (P) (p))) Accepted)
!(holds "the definition can still be unfolded" (collapse (revealed "exposed")))
!(answers "an opaque proof is checked" (collapse (give "opaque" ("concealed") 0 (P) (p))) Accepted)
!(refused "an opaque proof stays hidden"
  (collapse (step (Equation (name ("concealed")) 0 ()))))

!(summary declarations)
