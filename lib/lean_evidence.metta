; The search for proofs about Lean expressions. A Lam or Pi body is a function of its
; bound term. A variable is a step of the proof that carries its level and its type, so
; a judgment is about terms alone and needs no telescope.
;
; Inference returns (Typed type proof). A proof is the address of a step, and steps are
; data: nothing is written here. A writer gives them to a reader, lean_search.metta to the
; kernel of lean_kernel.metta and lean_packets.metta to one that reads packets. Nothing
; counts before the reader has checked it. A writer supplies the following operations:
;   (writer:substitute LAW INPUTS)       a specialization of an open equation
;   (writer:line SCOPE PREMISE)          the number of the line for a premise in a scope,
;                                        which is printed if there is none yet
;   (writer:tables)                      its tables about terms and steps
;   (writer:joint-projections)          whether it can check a guard on two open levels
;   (writer:formation T BUDGET)          the proof that it wants that T is a type, or ()
;   (writer:lets US REFS CLAIMS BUDGET)  the proofs about the lets in the expressions REFS,
;                                        where CLAIMS is what it knows about them
!(import! &self "lean_arithmetic.metta")
!(import! &self "proof/Levels.metta")
!(import! &self "lean_sequences.metta")
!(import! &self "proof/BinderReads.metta")

; ---- Lists. Apply a function to every element, first to last.
(= (lean:each $f $xs)
   (if (== $xs ()) ()
       (let* ((($x $others) (decons-atom $xs)) ($y ($f $x)) ($ys (lean:each $f $others)))
         (cons-atom $y $ys))))

(= (lean:every $f $xs)
   (if (== $xs ()) true
       (let* ((($x $others) (decons-atom $xs)) (true ($f $x))) (lean:every $f $others))))

; ---- Tables. Each proof table has its own space. The numeric column
; gives the host an index into compound keys. A match always uses the
; complete key, including every argument and the binding context.
; Readings are bidirectional: their key is an address already, so the
; extra index is on the value for reverse lookup.
(= (lean:get $table $key)
   (let $space (get-state $table)
     (if (== $table &lean:readings)
         (match $space (Entry $_slot $key $data) $data)
         (let $slot (term_hash $key) (match $space (Entry $slot $key $data) $data)))))

(= (lean:add $table $key $data)
   (let* (($space (get-state $table)) ($slot (term_hash (if (== $table &lean:readings) $data $key))))
     (add-atom $space (Entry $slot $key $data))))

(= (lean:drop $table $key $data)
   (let $space (get-state $table) (remove-atom $space (Entry $_slot $key $data))))

; Write a key that has no entry yet.
(= (lean:put $table $key $data)
   (let () (collapse (lean:get $table $key)) (lean:add $table $key $data)))

(= (lean:renew $tables)
   (if (== $tables ()) true
       (let* ((($table $others) (decons-atom $tables)) ($space (new-space))
              ($_ (change-state! $table $space)))
         (lean:renew $others))))

; Most tables remember a function: the entry of a key holds (lean:make TABLE KEY),
; which is computed when it is first asked for. Without a result there is no entry.
(= (lean:the $table $key)
   (case (collapse (lean:get $table $key))
     ((($known) $known)
      (() (let* (($new (lean:make $table $key)) ($_ (lean:add $table $key $new))) $new)))))

; The tables of a proof: its terms, its steps and the questions it has answered, and
; those where the writer keeps something about a term or a step. A fact outlives its
; declaration, since constants are never withdrawn and a step names everything it
; depends on.
(= (lean:proof-tables)
   (&lean:readings &lean:forms &lean:replaced &lean:addresses
    &lean:steps &lean:answers &lean:refused &lean:examples &lean:instances
    &lean:signatures &lean:values &lean:uses &lean:enumerations &lean:readbacks
    &lean:sequences &lean:has-slots &lean:samples &lean:operators &lean:short-steps &lean:numerals))

; These are private scratch tables. A fresh space gives the next proof a
; new address, but rows of the old one may outlive that address. Release
; them only when the writer has finished translating all its references.
(= (lean:release-tables $tables)
   (if (== $tables ()) true
       (let* ((($table $others) (decons-atom $tables)) ($space (get-state $table))
              ($_ (remove-atom $space (Entry $_slot $_key $_value))))
         (lean:release-tables $others))))

(= (lean:recycle $tables)
   (let $_ (lean:release-tables $tables) (lean:renew $tables)))

(= (lean:reset-proof)
   (let* (($_terms (lean:release-tables (lean:proof-tables)))
          ($_writer (lean:release-tables (writer:tables))))
     (lean:new-proof)))

(= (lean:new-proof)
   (let* (($_core (lean:renew (lean:proof-tables))) ($_writer (lean:renew (writer:tables)))
          ($_observe (change-state! &lean:observing false)) ($_group (change-state! &lean:grouping false)))
     (change-state! &lean:next 0)))

; One supply of numbers serves the terms and the steps.
(= (lean:number)
   (let* (($n (get-state &lean:next)) ($after (+ $n 1)) ($_ (change-state! &lean:next $after)))
     $n))

; ---- Terms. A suspended term is an expression together with the values it reads
; and nothing else. It is written once and named by a number. So equal readings
; are one term, and a key that mentions terms stays small however much they share.
; The other field of a name is the support of the term, the first level above all
; its variables.
(= (lean:suspend $code $env)
   (let* (($k (lean:supports $env)) ($space (get-state &lean:readings))
          ($id (lean:reading-number $space (Of $code $env))))
     (Delayed $k $id)))

; The same reading supplies both its code at an address and its
; address given the code and all the inputs.
(= (lean:reading-number $space $value)
   (let $slot (term_hash $value)
     (case (collapse (match $space (Entry $slot $key $value) $key))
       ((($known) $known)
        (() (let* (($id (lean:number)) ($_ (add-atom $space (Entry $slot $id $value)))) $id))))))

; What a term looks like. Each is opened once.
(= (lean:force $e)
   (case $e
     (((Delayed $_k $_id) (lean:the &lean:forms $e))
      ($_ $e))))

(= (lean:make &lean:forms (Delayed $_k $id))
   (let (Of $code $env) (lean:get &lean:readings $id)
     (lean:force (lean:open-term $code $env))))

; The type of a function whose body has the type T at X, a variable of level N. The
; program makes this product itself, so it is named without a reading to open.
(= (lean:function-type $a (Local $n $_step) $t)
   (lean:product $n (Pi $a (|-> ($x) (lean:replace $n ($x) $t)))))

(= (lean:product $k $form)
   (let* (($id (lean:number)) ($term (Delayed $k $id)) ($_r (lean:add &lean:readings $id $form))
          ($_f (lean:add &lean:forms $term $form)))
     $term))

(= (lean:support $e)
   (case $e
     (((Delayed $k $_id) $k)
      ((Local $i $_step) (+ $i 1))
      ((App $f $x) (max (lean:support $f) (lean:support $x)))
      ((Proj $_r $_i $s) (lean:support $s))
      ($_ 0))))

(= (lean:supports $xs)
   (if (== $xs ()) 0
       (let ($x $more) (decons-atom $xs) (max (lean:support $x) (lean:supports $more)))))

; Two terms are identical when they are one expression, however each is written.
; Their parts are compared as questions, so a shared part is compared once.
; Open aliases before tabling an identity question. Distinct outer
; constructors cannot be a syntactic match. An application with an
; identical function or an identical argument has just one open part.
(= (lean:identical $a $b)
   (if (== $a $b) true
       (let* (($left (lean:force $a)) ($right (lean:force $b)))
         (if (== $left $right) true
             (case (Pair $left $right)
               (((Pair (App $f $x) (App $g $y))
                 (if (== $f $g) (lean:compare-tail $f $x $y)
                     (if (== $x $y) (lean:identical $f $g)
                         (if (lean:same-shape $f $g 4) (lean:ask (Identical $a $b)) false))))
                ((Pair (Lam $_a $_u) (Lam $_b $_v)) (lean:ask (Identical $a $b)))
                ((Pair (Pi $_c $_m) (Pi $_d $_n)) (lean:ask (Identical $a $b)))
                ((Pair (Proj $r $i $p) (Proj $r $i $q)) (lean:identical $p $q))
                ($_ false)))))))

; A repeated unary context can ask about every suffix of a pair.
; Share the suffix only while the same function continues on both
; sides. A leaf or a change of head keeps the direct comparison.
(= (lean:compare-tail $f $x $y)
   (case (Pair (lean:force $x) (lean:force $y))
     (((Pair (App $f $_left) (App $f $_right)) (lean:ask (Identical $x $y)))
      ($_ (lean:identical $x $y)))))

; A different head at the same depth rules out a syntactic match.
; Keep the inspection bounded even for very long applications.
(= (lean:same-shape $a $b $k)
   (if (or (== $a $b) (== $k 0)) true
       (let* (($left (lean:force $a)) ($right (lean:force $b)))
         (if (== $left $right) true
             (case (Pair $left $right)
               (((Pair (App $f $_x) (App $g $_y)) (lean:same-shape $f $g (- $k 1)))
                ((Pair (Lam $_a $_u) (Lam $_b $_v)) true)
                ((Pair (Pi $_c $_m) (Pi $_d $_n)) true)
                ((Pair (Proj $r $i $_p) (Proj $r $i $_q)) true)
                ($_ false)))))))

; Both bodies are opened at one stand-in for a variable, at a level N that neither
; term mentions. No step assumes it, since nothing is proved about it.
(= (lean:identical-parts $n $a $b)
   (if (== $a $b) true
       (case (Pair $a $b)
         (((Pair (Proj $r $i $p) (Proj $s $j $q))
           (if (and (== $r $s) (== $i $j)) (lean:identical $p $q) false))
          ((Pair (App $f $x) (App $h $y))
           (if (lean:identical $f $h) (lean:identical $x $y) false))
          ((Pair (Lam $c $p) (Lam $d $q)) (lean:identical-under $n $c $d $p $q))
          ((Pair (Pi $c $p) (Pi $d $q)) (lean:identical-under $n $c $d $p $q))
          ($_ false)))))

(= (lean:identical-under $n $c $d $p $q)
   (if (lean:identical $c $d) (let $x (Local $n ()) (lean:identical ($p $x) ($q $x))) false))

; Replace the variables from level N on, all at once. Anything below that level
; stays as it is. Under a binder the argument joins the replacement, which leaves
; that argument untouched even if it is open.
(= (lean:replace $n $xs $e)
   (case $e
     (((Local $i $_step) (if (< $i $n) $e (index-atom $xs (- $i $n))))
      ((Delayed $k $id) (if (<= $k $n) $e (lean:the &lean:replaced (Put $n $xs $id))))
      ((App $f $x) (App (lean:replace $n $xs $f) (lean:replace $n $xs $x)))
      ((Proj $r $i $s) (Proj $r $i (lean:replace $n $xs $s)))
      ($_ $e))))

(= (lean:make &lean:replaced (Put $n $xs $id))
   (case (lean:get &lean:readings $id)
     (((Of $code $env) (lean:suspend $code (lean:replace-all $n $xs $env)))
      ((Pi $a $b)
       (lean:product (max $n (lean:supports $xs))
         (Pi (lean:replace $n $xs $a)
             (|-> ($x) (lean:replace $n (append $xs ($x))
                         ($b (Local (+ $n (size-atom $xs)) ())))))))
      ((Lam $a $b)
       (lean:product (max $n (lean:supports $xs))
         (Lam (lean:replace $n $xs $a)
             (|-> ($x) (lean:replace $n (append $xs ($x))
                         ($b (Local (+ $n (size-atom $xs)) ()))))))))))

(= (lean:replace-all $n $xs $es)
   (if (== $es ()) ()
       (let* ((($e $others) (decons-atom $es)) ($new (lean:replace $n $xs $e))
              ($rest (lean:replace-all $n $xs $others)))
         (cons-atom $new $rest))))

; ---- Steps. A step holds a rule with its data, and its premises. It is found by its
; content while searching and by its address afterwards. A premise is the address of a
; step, or (Under XS P), the step P below binders for the variables XS, innermost first.
; The rules with their premises are
;   (Assume N A)          a variable of level N and type A
;   ("SortEq" U V)        the sorts of two equal levels
;   ("ConstEq" C US VS)   the constant C at equal levels
;   ("DefEq" C K US)      a definition C and its value, with K = (), or the rule of the
;                         recursor C for the constructor K
;   ("App")               the function, the argument
;   ("Lam") ("Pi")        the domain, the body
;   ("Symm") ("Trans")    the equation, or both
;   ("Conv")              the equation between the types, what has the first of them
;   ("Betas")             the body of a function below all its binders, its arguments
;   ("Substitute")        an open equation and its actual arguments in the direct format
;   ("Eta")               the function
;   ("ProofIrrel")        the proposition, its two proofs
;   ("ProjEq" I)          the type of the structure, the structure, the types of those
;                         earlier fields that must be propositions, the type of the field
;   ("ProjBeta")          the projection, the field, the arguments of the constructor
;   ("StructEta")         the element, the constructor applied to its projections
;   ("NatLit" N) ("StrLit" S)         a literal
;   ("NatExpand" N) ("StrExpand" S)   a literal and its constructor form
;   ("NatOp" F NS)        an operation on the numbers NS: the laws of its family
;   ("Family" KIND KEYS)  laws: what proves each clause that has a key, the last one first
; Leaf addresses include the variables. Keep them separately, so a
; writer can still refer to the same variable while issuing its domain.
(= (lean:save $rule $premises)
   (if (== $premises ())
       (lean:the &lean:short-steps (Step $rule ()))
       (lean:the &lean:addresses (Step $rule $premises))))

(= (lean:make &lean:short-steps $step) (lean:make &lean:addresses $step))

(= (lean:make &lean:addresses $step)
   (let* (($address (lean:number)) ($_ (lean:add &lean:steps $address $step))) $address))

; A variable is the step that assumes it. Open a binder at the first level
; its scopes do not mention. Equal scopes then open to equal terms,
; wherever they occur.
(= (lean:variable $n $a) (Local $n (lean:save (Assume $n $a) ())))

(= (lean:type-of (Local $_n $address))
   (let (Step (Assume $_m $a) $_premises) (lean:get &lean:steps $address) $a))

; ---- Lines. A writer prints the steps that an answer rests on, each once and after its
; premises, with the next free number.
(= (lean:lines $scope $premises)
   (if (== $premises ()) ()
       (let* ((($p $others) (decons-atom $premises)) ($i (writer:line $scope $p))
              ($is (lean:lines $scope $others)))
         (cons-atom $i $is))))

(= (lean:print $line)
   (let* (($n (get-state &lean:line)) ($after (+ $n 1)) ($_next (change-state! &lean:line $after))
          ($_line (lean:add &lean:lines $n $line)))
     $n))

; ---- Levels. A step keeps them as they are. Simplification guides the evaluator, and
; the reader decides about equivalence and scope on its own.
(= (lean:positive $u) (level:at-most (lean:succ (lean:zero)) $u))

(= (lean:level-eq $u $v) (if (== $u $v) true (level:same $u $v)))

(= (lean:levels-eq $ls $ms)
   (if (== $ls $ms) true
       (if (or (== $ls ()) (== $ms ())) false
           (and (lean:level-eq (car-atom $ls) (car-atom $ms))
                (lean:levels-eq (cdr-atom $ls) (cdr-atom $ms))))))

; ---- Questions. Each is decided once. Only answers are kept, so a failed search
; leaves no entry, including a failure at the work limit.
(= (lean:ask $question) (lean:the &lean:answers $question))

(= (lean:make &lean:answers $question)
   (let $_work (lean:charge 1) (lean:decide $question)))

(= (lean:decide $question)
   (case $question
     (((Identical $a $b)
       (lean:identical-parts (max (lean:support $a) (lean:support $b))
                             (lean:force $a) (lean:force $b)))
      ((TypeOf $a)
       (let $form (lean:force $a)
         (case $form
           (((App $f $x) (lean:infer-spine $f ($x) 15))
            ($_ (lean:congruent $a $a $form $form))))))
      ((Has $a $t) (lean:inhabits $a $t))
      ((Compare $a $b) (lean:convert $a $b))
      ((Unique $t) (lean:unique $t))
      ((Meet $a $b) (lean:meet $a $b))
      ((Unfold $a $b) (lean:unfold $a $b))
      ((Together $a $b) (lean:together $a $b))
      ((Offsets $a $b) (lean:offsets $a $b))
      ((Aligned $op $a $b) (lean:aligned $op $a $b))
      ((LookupLaws $fn $cons) (lean:lookup-laws $fn $cons))
      ((DataRoot $e $t) (lean:data-root $e $t))
      ((DataAt $e $vars $inputs $t $_mode)
       (let $plan (lean:ask (DataPlan $e $vars $t))
         (lean:data-run $plan $vars $inputs $t)))
      ((InspectPair $f $c $p $q $t) (lean:head-plan $f $c $p $q $t))
      ((FunctionEta $f $vars $t) (lean:function-eta (lean:infer $f) $vars $t))
      ((PrefixRule $f $open $n) (lean:combine-prefixes $f $open $n))
      ((DiagonalBody $f) (lean:data-diagonal $f))
      ((ClosedPair $f $x $y $t) (lean:closed-pair $f $x $y $t))
      ((SequenceAction $f $new $item $count) (lean:sequence-action $f $new $item $count))
      ((CutData $prefix $major $a $ctx $more $p $vars $t $c $v)
       (lean:cut-data $prefix $major $a $ctx $more $p $vars $t $c $v))
      ((DecisionTree $f $a $b $t) (lean:decision-tree $f $a $b $t))
      ((DecisionTerm $e $t $n) (lean:extract $e $t $n))
      ((FixedTest $e) (lean:fixed-test $e))
      ((ChoiceData $p $e $vs $t $i $ctor) (lean:data-choice $p $e $vs $t $i $ctor))
      ((ResolveData $e $i $lift $vs $xs $t) (lean:data-inspect $e $i $lift $vs $xs $t))
      ((DataPlan $e $vs $t) (lean:data-compact $e $vs $t))
      ((DataBody $f) (lean:data-body $f))
      ((DataCall $f $args) (lean:data-invoke $f $args))
      ((DataOp $op $family $x $y) (lean:data-op $op $family $x $y))
      ((DataCase $e $vs $t $i $ctor) (lean:data-case $e $vs $t $i $ctor))
      ((IndexProgram $function) (lean:index-program $function))
      ((Encode $target $e) (lean:encode $target $e))
      ((IntervalRules $fn) (lean:interval-rules $fn))
      ((IntervalPlan $fn $size) (lean:interval-plan $fn $size))
      ((Unary $size) (lean:unary $size))
      ((Interval $fn $m $pred $dec) (lean:interval $fn $m $pred $dec))
      ((Lookup $fn $xs $index $laws) (lean:lookup $fn $xs $index $laws))
      ((ListLength $f $ls $a) (lean:length-laws $f $ls $a))
      ((ListConcat $f $ls $a) (lean:concat-laws $f $ls $a))
      ((ExtendColumn $laws $xs $value) (lean:extend-column $laws $xs $value))
      ((RepeatedCell $laws $xs $y) (lean:repeated-cell $laws $xs $y))
      ((ListUpdate $f $ls $a) (lean:update-laws $f $ls $a))
      ((ListIndex $f $ls $a) (lean:index-laws $f $ls $a))
      ((FiniteJump $laws $xs $d $add) (lean:index-jump $laws $xs $d $add))
      ((FiniteRead $laws $xs $index) (lean:finite-read $laws $xs $index))
      ((FiniteBound $fn $cons $len) (lean:index-bound $fn $cons $len))
      ((LookupAt $fn $xs $j $laws) (lean:lookup-at $fn $xs $j $laws))
      ((JumpBy $fn $xs $distance $laws) (lean:jump $fn $xs $distance $laws))
      ((Double $family $distance) (lean:double $family $distance))
      ((Stair $family $distance) (lean:stair $family $distance))
      ((Parametric $fn $type $arg) (lean:parametric $fn $type $arg))
      ((Congruent $a $b) (lean:congruent $a $b (lean:force $a) (lean:force $b)))
      ((Stuck $a $b) (lean:stuck-eq $a $b))
      ((Reduce $e) (lean:contraction $e))
      ((Whnf $e) (lean:normalize $e))
      ((Reapply $a $b) (lean:reapply $a $b))
      ((Function $fn $count) (lean:open-function $fn $count))
      ((Rule $rec $ctor $rhs) (lean:open-rule $rec $ctor $rhs))
      ((Determined $e) (lean:has-closed-form $e))
      ((AccumulatorCode $code) (acc:inspect $code))
      ((AccumulatorNext $n) (acc:successor $n))
      ((AccumulatorPlan $fn $arity) (acc:plan $fn $arity))
      ((StrictRulesFor $f) (acc:laws $f))
      ((AccumulatorOp $op $family $a $b) (acc:operation $op $family $a $b))
      ((Compute $name $args) (lean:compute $name $args))
      ((Evaluate $a) (lean:evaluate $a))
      ((Family $kind) (lean:prove-family $kind)))))

; Every question is paid for out of one allowance. If it runs out, that is noted in
; place of the phase that it was spent on.
(= (lean:charge $cost)
   (let $left (get-state &lean:left)
     (if (>= $left $cost) (let $rest (- $left $cost) (change-state! &lean:left $rest))
         (let* (($_none (change-state! &lean:left 0))
                ($_why (change-state! &lean:phase "work-limit")))
           (empty)))))

; Ask a question that may have no answer. A refusal is remembered as well,
; but only until the next allowance. While an attempt goes on it counts as
; refused, so that it cannot rest on itself. If the work runs out there is no
; result, not even None, and nothing to remember.
(= (lean:try $question)
   (case (collapse (lean:get &lean:answers $question))
     ((($known) (Some $known))
      (() (case (collapse (lean:get &lean:refused $question))
            ((() (let $_ (lean:add &lean:refused $question ())
                   (case (collapse (lean:ask $question))
                     ((($answer) (Some $answer))
                      (() (if (> (get-state &lean:left) 0) None (lean:forget $question)))))))
             ($_ None)))))))

(= (lean:forget $question)
   (let $_ (lean:drop &lean:refused $question ())
     (empty)))

; The same with a share of the allowance. If that runs out, the question is
; Unsettled.
(= (lean:attempt $share $question)
   (let* (($left (get-state &lean:left)) (true (> $left 0)) ($phase (get-state &lean:phase))
          ($lent (min $share $left)) ($_lend (change-state! &lean:left $lent))
          ($answer (collapse (lean:try $question))) ($unused (get-state &lean:left))
          ($after (- $left (- $lent $unused))) ($_back (change-state! &lean:left $after))
          ($_phase (change-state! &lean:phase $phase)))
     (if (== $answer ()) Unsettled (car-atom $answer))))

; ---- Types and equations. Inference compares a term with itself.
; A leaf already carries its own typing. The assumption step of a
; variable, the declared type and universe instance of a constant, and
; the literal rules all give the corresponding lines directly.
(= (lean:infer $a)
   (let $form (lean:force $a)
     (case $form
       (((Local $_n $p) (Typed (lean:type-of $form) $p))
        ((Global $c $ls $t $_r) (Typed $t (lean:save ("ConstEq" $c $ls $ls) ())))
        ((NatValue $n) (Typed (lean:constant ("Nat") ()) (lean:save ("NatLit" $n) ())))
        ((ByteValue $xs) (lean:byte-literal $xs))
        ((StrValue $x) (Typed (lean:constant ("String") ()) (lean:save ("StrLit" $x) ())))
        ((Sort $u) (Typed (Sort (lean:succ $u)) (lean:save ("SortEq" $u $u) ())))
        ($_ (lean:ask (TypeOf $a)))))))

(= (lean:compare $a $b) (if (== $a $b) (lean:infer $a) (lean:ask (Compare $a $b))))

; Check a bounded application spine in one synthesis. A previously
; typed prefix can terminate the walk, and every argument still has
; its own typing line checked against the actual dependent domain.
(= (lean:infer-spine $f $xs $left)
   (if (== $left 0) (lean:apply-equation (lean:infer $f) $xs)
       (case (collapse (lean:get &lean:answers (TypeOf $f)))
         ((($typed) (lean:apply-equation $typed $xs))
          (() (case (lean:force $f)
                (((App $g $x) (lean:infer-spine $g (cons-atom $x $xs) (- $left 1)))
                 ($_ (lean:apply-equation (lean:infer $f) $xs)))))))))

; A stored specialization gives a proof directly, and synthesis
; settles an exact check. Only an expected product or a genuine
; conversion may require another search.
(= (lean:check $a $t)
   (case (lean:force $t)
     (((Pi $_d $_b) (lean:ask (Has $a $t)))
      ($_ (if (== (collapse (lean:get &lean:instances (Has $a $t))) ())
              (let (Typed $s $p) (lean:infer $a)
                (if (lean:identical $s $t) (Typed $t $p) (lean:ask (Has $a $t))))
              (lean:ask (Has $a $t)))))))

; The proof of a body at fresh variables already types its arguments.
; Keep these lines for the corresponding applications of that function.
; Only specialize closed functions at closed arguments here. Otherwise a
; cached subterm may retain the context of an input it does not mention.
; The constructor of a Beta step checks the supplied variables and every
; actual input. Its right endpoint is the requested instance.
(= (lean:argument-lines $e $p $n)
   (case (lean:get &lean:steps $p)
     (((Step ("App") ($i $j))
       (let* (((App $f $x) (lean:force $e)) ($rest (lean:argument-lines $f $i $n)))
         (if (<= (lean:support $x) $n) $rest
             (let (Typed (Pi $a $_b) $_q) (lean:head (lean:infer $f))
               (cons-atom (Checked $x $a $j) $rest)))))
      ((Step ("Conv") ($_type $q)) (lean:argument-lines $e $q $n))
      ($_ ()))))

(= (lean:remember-arguments $checks $n $images $vars $inputs)
   (if (== $checks ()) true
       (let* ((($check $more) (decons-atom $checks)) ((Checked $arg $a $p) $check)
              ($x (lean:replace $n $images $arg)) ($t (lean:replace $n $images $a))
              ($_keep (collapse (lean:put &lean:instances (Has $x $t) (Specialized $vars $p $inputs)))))
         (lean:remember-arguments $more $n $images $vars $inputs))))

(= (lean:inhabits $a $t)
   (case (collapse (lean:get &lean:instances (Has $a $t)))
     ((((Specialized $xs $p $inputs))
       (Typed $t (lean:subtype $xs $p $inputs)))
      (() (lean:inhabits-direct $a $t)))))

; An expected product gives the type to use beneath the binder. This
; avoids constructing a second product and comparing the two later.
(= (lean:inhabits-direct $a $t)
   (case (Pair (lean:force $a) (lean:force $t))
     (((Pair (Lam $dom $body) (Pi $want $codomain))
       (if (lean:identical $dom $want)
           (let* (($p (lean:as-type $dom))
                  ($x (lean:variable (max (lean:support $a) (lean:support $t)) $dom))
                  ((Typed $_type $q) (lean:check ($body $x) ($codomain $x))))
             (Typed $t (lean:save ("Lam") ($p (Under ($x) $q)))))
           (lean:fit (lean:infer $a) $t)))
      ($_ (lean:fit (lean:infer $a) $t)))))

; The proof that a term is a type.
(= (lean:as-type $a) (let (Typed (Sort $_u) $p) (lean:head (lean:infer $a)) $p))

; Transport the actual typing along a proved conversion. Both endpoints
; can be different from their normal forms.
(= (lean:fit (Typed $a $p) $t)
   (if (lean:identical $a $t) (Typed $t $p)
       (let (Typed (Sort $_u) $q) (lean:head (lean:ask (Meet $a $t)))
         (Typed $t (lean:save ("Conv") ($q $p))))))

; Join a = b and b = c in the type of the first equation.
(= (lean:join (Typed $t $p) $next)
   (let (Typed $_t $q) (lean:fit $next $t) (Typed $t (lean:save ("Trans") ($p $q)))))

(= (lean:backwards (Typed $t $p)) (Typed $t (lean:save ("Symm") ($p))))

; (Reduced W T P) is the equation P from some term to W, in the type T of that term.
; From a = w and w = v to a = v.
(= (lean:go-on (Reduced $_w $t $p) (Reduced $v $s $q))
   (let (Typed $_t $r) (lean:join (Typed $t $p) (Typed $s $q)) (Reduced $v $t $r)))

; Reduce a type only when the caller looks at its head. No descent under an
; unrelated binder is needed for that.
(= (lean:exposed (Typed $a $p))
   (if (== (lean:motion $a) Stuck) (Typed $a $p)
       (let* (((Reduced $w $t $q) (lean:ask (Whnf $a)))
              ((Typed (Sort $_u) $r) (lean:head (Typed $t $q))))
         (Typed $w (lean:save ("Conv") ($r $p))))))

(= (lean:head (Typed $a $p))
   (let $form (lean:force $a)
     (case $form
       (((Pi $_d $_b) (Typed $form $p))
        ((Sort $_u) (Typed $form $p))
        ($_ (let (Typed $t $q) (lean:exposed (Typed $a $p)) (Typed (lean:force $t) $q)))))))

; ---- Evaluation. A reduction is one equation from its first term to its last,
; shared by every term whose type or value it exposes. The rest of it is a
; question of its own. Stop at a literal, which stays compact until a comparison
; asks for its constructors.
; Two calls to the same higher-order function can close over different
; values and still agree. A template number only proposes a candidate.
; Prove congruence, including the arguments under their binders, and
; transport the earlier result to the current type. Failed or expensive
; comparisons fall back to evaluation of the new call.
(= (lean:normalize $e)
   (case $e
     (((Delayed 0 $id)
       (case (lean:get &lean:readings $id)
         (((Of $code $env)
           (if (== $env ()) (lean:normalize-head $e)
               (lean:reuse-call $e $code)))
          ($_ (lean:normalize-head $e)))))
      ($_ (lean:normalize-head $e)))))

(= (lean:reuse-call $e $code)
   (case (collapse (lean:get &lean:examples $code))
     ((($prev)
       (case (lean:attempt 1024 (Reapply $e $prev))
         (((Some $answer) $answer)
          ($_ (lean:normalize-head $e)))))
      (() (let* (($result (lean:normalize-head $e))
                 ($_save (collapse (lean:remember-call $e $code))))
            $result)))))

; A useful pair is a predicate and its decision procedure. Require
; the second function's type to mention the first. Two independent
; case branches frequently share a domain even when the data being
; eliminated differ, so comparing whole eliminators can repeat work.
(= (lean:remember-call $e $code)
   (let* (((App $f $x) (lean:force $e)) ((Delayed 0 $id) $x)
          ((Of $_template $env) (lean:get &lean:readings $id)) (false (== $env ()))
          ((Lam $a $_b) (lean:force $x)) ((App $g $y) (lean:force $f))
          ((Lam $a $_d) (lean:force $y))
          ((Spine $_fn (Global $_name $_ls $t $_r) $args) (lean:spine $g ()))
          ((Pi $_u $b) (lean:force (lean:at $t $args)))
          ((Pi $domain $_rest) (lean:force ($b (Local 0 ()))))
          (true (> (lean:support $domain) 0)))
     (lean:put &lean:examples $code $e)))

(= (lean:reapply $e $prev)
   (let* ((true (lean:same-definition $e $prev))
          ((Typed $t $p) (lean:congruent $e $prev (lean:force $e) (lean:force $prev))))
     (lean:go-on (Reduced $prev $t $p) (lean:ask (Whnf $prev)))))

(= (lean:normalize-head $e)
   (let* (((Reduced $v $t $p) (lean:first-step $e)) ($motion (lean:motion $v)))
     (if (or (== $motion Stuck) (== $motion Literal)) (Reduced $v $t $p)
         (lean:go-on (Reduced $v $t $p) (lean:ask (Whnf $v))))))

; Weak-head evaluation starts with a single contraction. Record its
; equation along with the normal form for direct one-step clients.
(= (lean:first-step $e)
   (case (collapse (lean:get &lean:answers (Reduce $e)))
     ((($step) $step)
      (() (let* (($new (lean:contraction $e))
                 ($_keep (collapse (lean:put &lean:answers (Reduce $e) $new))))
            $new)))))

; One reduction of a term. A definition is replaced by its value, which stays
; suspended. A theorem or an opaque constant has a type and no equation.
(= (lean:reduce $e) (lean:ask (Reduce $e)))

(= (lean:contraction $e)
   (case (lean:force $e)
     (((Global $c $ls $t (Definition $_h $v))
       (Reduced $v $t (lean:save ("DefEq" $c () $ls) ())))
      ((NatValue $n) (lean:expand-number $n))
      ((StrValue $s) (if (lean:features) (empty) (lean:expand-string $s)))
      ((Proj $tn $i $s) (lean:project $tn $i $s))
      ((App $_f $_x)
       (let (Spine $f $head $args) (lean:spine $e ()) (lean:contract $f $head $args)))
      ($_ (empty)))))

; The reader computes the same expansion.
(= (lean:expand-number $n)
   (let* (($t (lean:constant ("Nat") ())) ($v (lean:successor-form $n)))
     (Reduced $v $t (lean:save ("NatExpand" $n) ()))))

; Lists of octets are kept in input order. The proof reader also
; constructs these applications and checks the concrete declaration types.
(= (lean:values $items)
   (foldl-atom (reverse $items) () $rest $item (cons-atom $item $rest)))

(= (lean:byte-data $xs)
   (let* (($byte (lean:constant ("UInt8") ()))
          ($of (lean:constant ("UInt8" "ofNat") ()))
          ($nil (App (lean:constant ("List" "nil") ((lean:zero))) $byte))
          ($cons (App (lean:constant ("List" "cons") ((lean:zero))) $byte))
          ($list (foldl-atom (reverse $xs) $nil $tail $n (App (App $cons (App $of (NatValue $n))) $tail)))
          ($array (lean:constant ("Array" "mk") ((lean:zero)))))
     (App (App $array $byte) $list)))

(= (lean:packed $xs)
   (let (Declared () $_t (FamilyOf ($wrap))) (lean:get &lean:constants ("ByteArray"))
     (App (lean:constant $wrap ()) (lean:byte-data $xs))))

(= (lean:byte-literal $xs)
   (let* ((true (lean:features)) ($t (lean:constant ("ByteArray") ()))
          ((Typed $_t $p) (lean:check (lean:packed $xs) $t)))
     (Typed $t (lean:save ("Octets" $xs) ($p)))))

(= (lean:byte-view $xs $s)
   (let* (((Typed $t $p) (lean:infer (Proj ("ByteArray") 0 $s))) ($data (lean:byte-data $xs))
          ((Typed $_t $q) (lean:check $data $t)))
     (Reduced $data $t (lean:save ("ByteData") ($p $q)))))

; Every projection of text onto its bytes is accompanied by a check
; of the same field of the string constructed from the character list.
(= (lean:text-view $text $s)
   (let* ((true (lean:features)) ($xs (lean:values (str:byte-values $text)))
          ((Typed $t $p) (lean:infer (Proj ("String") 0 $s)))
          ((Typed $_t $q) (lean:check (ByteValue $xs) $t))
          ((Reduced $written $_string $_step) (lean:expand-string $text))
          ($field (Proj ("String") 0 $written))
          ((Typed $_a $r) (lean:fit (lean:compare $field (lean:packed $xs)) $t)))
     (Reduced (ByteValue $xs) $t (lean:save ("TextData") ($p $q $r)))))

; A string is its list of characters, built from the last one. The code points are
; Unicode scalar values, so a multibyte character contributes exactly one cons.
(= (lean:expand-string $s)
   (let* (($char (lean:constant ("Char") ())) ($t (lean:constant ("String") ()))
          ($nil (App (lean:constant ("List" "nil") ((lean:zero))) $char))
          ($cons (App (lean:constant ("List" "cons") ((lean:zero))) $char))
          ($list (foldl-atom (reverse (str:codepoint-values $s)) $nil $tail $n
                   (App (App $cons (lean:character $n)) $tail)))
          ($of-list (lean:constant ("String" "ofList") ())))
     (Reduced (App $of-list $list) $t (lean:save ("StrExpand" $s) ()))))

(= (lean:character $n)
   (let* ((true (< $n 1114112)) (true (or (< $n 55296) (> $n 57343))))
     (App (lean:constant ("Char" "ofNat") ()) (NatValue $n))))

; The function of an application as a term, what it looks like, and the arguments.
(= (lean:spine $e $args)
   (let $form (lean:force $e)
     (case $form
       (((App $f $x) (lean:spine $f (cons-atom $x $args)))
        ($_ (Spine $e $form $args))))))

(= (lean:apps $f $xs)
   (if (== $xs ()) $f
       (let ($x $others) (decons-atom $xs) (lean:apps (App $f $x) $others))))

(= (lean:split $n $xs)
   (if (== $n 0) (Split () $xs)
       (let* ((($x $rest) (decons-atom $xs)) ($m (- $n 1))
              ((Split $front $tail) (lean:split $m $rest)))
         (Split (cons-atom $x $front) $tail))))

; The first reduction of a function applied to arguments.
(= (lean:contract $f $head $args)
   (case $head
     (((Lam $_a $_b) (lean:beta $f $args))
      ((Global $_name $_us $_t (Recursor $n $i $_form))
       (let* (($m (+ 1 (+ $n $i))) ((Split $front $others) (lean:split $m $args)))
         (lean:applied (lean:recurse $head $front) $others)))
      ((Global ("Nat" $name) () $_t (Definition $_h $_v))
       (if (lean:is-operation $name $args)
           (case (lean:try (Compute $name $args))
             (((Some $found) $found)
              (None (lean:applied (lean:reduce $f) $args))))
           (lean:applied (lean:reduce $f) $args)))
      ((Global $_c $_levels $type (Definition $_height $_value))
       (lean:table-call $f $type $args))
      ($_ (lean:applied (lean:reduce $f) $args)))))

; From f = h to f a1 .. an = h a1 .. an, and on from there if h is a lambda.
(= (lean:applied (Reduced $h $t $p) $args)
   (if (== $args ()) (Reduced $h $t $p)
       (let (Typed $s $q) (lean:apply-equation (Typed $t $p) $args)
         (case (lean:force $h)
           (((Lam $_a $_b)
             (case (collapse (lean:go-on (Reduced $h $s $q) (lean:beta $h $args)))
               (((cons $result ()) $result)
                (() (lean:under-product $h (Typed $t $p) $args)))))
            ($_ (Reduced (lean:apps $h $args) $s $q)))))))

; An open body can check against the given codomain even when
; computing its inferred type after substitution gets stuck. Perform
; the conversion while the variable is fresh, then specialize the
; checked equality by ordinary application and beta.
(= (lean:under-product $h (Typed $t $p) $args)
   (let* (((Lam $domain $body) (lean:force $h))
          ((Typed (Pi $a $b) $r) (lean:head (Typed $t $p)))
          (true (lean:identical $domain $a))
          (($x $more) (decons-atom $args))
          ((Typed $_a $arg) (lean:check $x $a))
          ($n (max (lean:support $x) (max (lean:support $h) (lean:support $t))))
          ($v (lean:variable $n $a))
          ((Typed $_b $checked) (lean:check ($body $v) ($b $v)))
          ($law (lean:save ("Betas") ((Under ($v) $checked) $arg)))
          ($app (lean:save ("App") ($r $arg)))
          ($step (lean:save ("Trans") ($app $law))))
     (lean:applied (Reduced ($body $x) ($b $x) $step) $more)))

(= (lean:apply-equation $typed $args)
   (if (== $args ()) $typed
       (let* ((($x $others) (decons-atom $args))
              ((Typed (Pi $a $b) $p) (lean:head $typed)))
         (case (collapse (lean:independent $a $b $x $others))
           (((cons (Second $y $d $e) ())
             (let* (((Typed $_d $r) (lean:check $y $d))
                    ((Typed $_a $q) (lean:check $x $a))
                    ($f (lean:save ("App") ($p $q))))
               (Typed ($e $y) (lean:save ("App") ($f $r)))))
            (() (let (Typed $_a $q) (lean:check $x $a)
                  (lean:apply-equation (Typed ($b $x) (lean:save ("App") ($p $q))) $others))))))))

; A pair of independently typed abstractions can be checked in either
; order. Try the second one before normalizing through the first and
; still issue both applications in their original order.
(= (lean:independent $a $b $x $others)
   (let* (((cons $y ()) $others)
          ((Lam $_dom $_body) (lean:force $x))
          ((Lam $_dom2 $_body2) (lean:force $y))
          (false (lean:uses-variable $a $b))
          ((Pi $d $e) (lean:force ($b $x))))
     (Second $y $d $e)))

; Alternating abstractions and applications. Keep the redexes in their
; original scopes, and type the inner body once. All arguments are read
; in the scope of the preceding binders.
(= (lean:beta $fn $args)
   (if (== (size-atom $args) 1)
       (let* (($arg (car-atom $args)) ((Lam $a $b) (lean:force $fn))
              ($base (max (lean:support $fn) (lean:support $arg)))
              ($start (+ $base 1)) ($x (lean:variable $start $a)) ($body ($b $x)))
         (if (lean:is-redex $body)
             (lean:chain $base $start $x $a $body $arg)
             (lean:beta-spine $fn $args)))
       (lean:beta-spine $fn $args)))

(= (lean:is-redex $term)
   (case (lean:force $term)
     (((App $f $_arg) (case (lean:force $f) (((Lam $_a $_b) true) ($_ false))))
      ($_ false))))

(= (lean:chain $base $start $x $a $body $arg)
   (let* (((Chain $rows $leaf $images $free) (lean:collect $start $start () $x $a $body $arg))
          ((Typed $t $p) (lean:infer $leaf))
          ($w (lean:replace $start $images $leaf)) ($type (lean:replace $start $images $t))
          ($found (if (and (> (size-atom $rows) 8) (<= (lean:support $t) $base))
                      (collapse (lean:balance $base $free $rows $leaf $t)) ()))
          ($proof (case $found ((($q) $q) (() (lean:contract-chain $rows $p))))))
     (Reduced $w $type $proof)))

(= (lean:collect $start $n $images $x $a $body $arg)
   (let* (($_work (lean:charge 1)) ($dom (lean:as-type $a))
          ((Typed $_a $input) (lean:check $arg $a))
          ($image (lean:replace $start $images $arg)) ($more (append $images ($image)))
          ($row (Redex $x $dom $input $arg)) ($next (+ $n 1)))
     (if (lean:is-redex $body)
         (let* (((App $fn $v) (lean:force $body)) ((Lam $d $e) (lean:force $fn))
                ($y (lean:variable $next $d))
                ((Chain $rows $leaf $all $free) (lean:collect $start $next $more $y $d ($e $y) $v)))
           (Chain (cons-atom $row $rows) $leaf $all $free))
         (Chain ($row) $body $more $next))))

; Lift the body equation under the binder, apply it, then contract
; its right side. This works even for dependent arguments and domains.
(= (lean:contract-chain $rows $p)
   (if (== $rows ()) $p
       (let* ((($row $more) (decons-atom $rows)) ((Redex $x $_d $input $_v) $row)
              ($q (lean:contract-chain $more $p)) ($app (lean:lift-redex $row $q))
              ($back (lean:save ("Symm") ($q))) ($other (lean:save ("Trans") ($back $q)))
              ($step (lean:save ("Betas") ((Under ($x) $other) $input))))
         (lean:save ("Trans") ($app $step)))))

(= (lean:lift-redex (Redex $x $dom $input $_v) $p)
   (let $lift (lean:save ("Lam") ($dom (Under ($x) $p)))
     (lean:save ("App") ($lift $input))))

; Suppose the body is f1 (f2 ... (fn z)), each fi an endomorphism
; depending on just xi, the variable of redex i. A middle cut separates
; the functions before it from the ones after. The latter can be proved
; with an arbitrary outer function Q, then specialized at the former.
; This avoids a full traversal of the whole open body for every beta.
(= (lean:balance $base $free $rows $leaf $t)
   (let* (((Pieces $pieces $end) (lean:pieces $base $rows $leaf $t $free))
          ($type (lean:as-type $t)) ($slot (lean:variable $free $t))
          ($q (lean:variable $base (lean:function-type $t $slot $t)))
          ((Folded $proof $_result) (lean:fold-chain $pieces Top $end $q $slot $type)))
     $proof))

; Each piece has the original redex and two typings of its function,
; first at the variable, then at the actual argument.
(= (lean:pieces $base $rows $leaf $t $free)
   (if (== $rows ())
       (let* ((true (<= (lean:support $leaf) $base)) ((Typed $_t $p) (lean:check $leaf $t)))
         (Pieces () $p))
       (let* ((($row $more) (decons-atom $rows)) ((Redex $x $_dom $_input $arg) $row)
              ((Local $n $_step) $x) (true (<= (lean:support $arg) $base))
              (true (<= (lean:support (lean:type-of $x)) $base))
              ((App $f $inner) (lean:force $leaf))
              (true (<= (lean:support $f) (+ $n 1)))
              ($g (lean:replace $n ($arg) $f)) (true (<= (lean:support $g) $base))
              ((Typed (Pi $a $b) $i) (lean:head (lean:infer $f)))
              (true (lean:identical $a $t)) (true (lean:identical ($b (Local $free ())) $t))
              ((Typed (Pi $_a $_b) $j) (lean:head (lean:infer $g)))
              ((Pieces $rest $end) (lean:pieces $base $more $inner $t $free)))
         (Pieces (cons-atom (Piece $row $i $j) $rest) $end))))

; A derivation under an optional outer function, and the typing of
; the result at the actual arguments before that function is applied.
(= (lean:fold-chain $pieces $outer $end $q $slot $type)
   (let $_work (lean:charge 1)
     (if (== (size-atom $pieces) 1)
         (let* (((Piece $row $f $g) (car-atom $pieces)) ((Redex $x $_d $input $_arg) $row)
                ($body (lean:outer $outer (lean:save ("App") ($f $end))))
                ($p (lean:save ("Betas") ((Under ($x) $body) $input))))
           (Folded $p (lean:save ("App") ($g $end))))
         (let* (($n (integer:shift-right (size-atom $pieces) 1))
                ((Split $left $right) (lean:split $n $pieces))
                ((Folded $inside $value) (lean:fold-chain $right $q $end $q $slot $type))
                ((Local $_m $var) $slot)
                ($body (lean:outer $outer (lean:wrap $left $var)))
                ($fn (lean:save ("Lam") ($type (Under ($slot) $body))))
                ($middle (lean:specialize (Under ($q) $inside) ($fn)))
                ($arg (lean:wrap $right $end))
                ($from (lean:save ("Betas") ((Under ($slot) $body) $arg)))
                ($to (lean:save ("Betas") ((Under ($slot) $body) $value)))
                ($start (lean:lift-rows $right (lean:save ("Symm") ($from))))
                ($finish (lean:save ("Trans") ($middle $to)))
                ($lift (lean:lift-rows $left (lean:save ("Trans") ($start $finish))))
                ((Folded $outside $result) (lean:fold-chain $left $outer $value $q $slot $type)))
           (Folded (lean:save ("Trans") ($lift $outside)) $result)))))

(= (lean:outer $outer $p)
   (case $outer ((Top $p) ((Local $_n $f) (lean:save ("App") ($f $p))))))

(= (lean:wrap $pieces $p)
   (if (== $pieces ()) $p
       (let* ((($piece $more) (decons-atom $pieces)) ((Piece $_row $f $_g) $piece)
              ($q (lean:wrap $more $p)))
         (lean:save ("App") ($f $q)))))

(= (lean:lift-rows $pieces $p)
   (if (== $pieces ()) $p
       (let* ((($piece $more) (decons-atom $pieces)) ((Piece $row $_f $_g) $piece)
              ($q (lean:lift-rows $more $p)))
         (lean:lift-redex $row $q))))

; Type a function once under fresh variables for all of its uses.
(= (lean:beta-spine $fn $args)
   (let* (($m (size-atom $args))
          ((Opened $n $typing $type $checks) (lean:ask (Function $fn $m)))
          ((Split $xs $others) (lean:split $n $args))
          ((Along $value $inputs) (lean:along $fn $xs))
          ($t (lean:replace (lean:support $fn) $xs $type))
          ($p (lean:save ("Betas") (cons-atom $typing $inputs)))
          ((Under $vars $_body) $typing)
          ($_ready (if (and (== (lean:support $fn) 0) (== (lean:supports $xs) 0))
                       (lean:remember-arguments $checks 0 $xs $vars $inputs) true)))
     (lean:applied (Reduced $value $t $p) $others)))

(= (lean:open-function $fn $count)
   (let* (($n (lean:support $fn))
          ((Binders $xs $body) (lean:open-binders $fn $n $count ()))
          ((Typed $t $p) (lean:infer $body)))
     (Opened (size-atom $xs) (Under $xs $p) $t (lean:argument-lines $body $p $n))))

; Open up to COUNT binders at the levels from N on. XS are the variables so far,
; innermost first. The domain of each must be a type.
(= (lean:open-binders $e $n $count $xs)
   (if (== $count 0) (Binders $xs $e)
       (case (collapse (lean:binder $e))
         ((((Binder $a $b))
           (let* (($_p (lean:as-type $a)) ($x (lean:variable $n $a))
                  ($next (+ $n 1)) ($left (- $count 1)))
             (lean:open-binders ($b $x) $next $left (cons-atom $x $xs))))
          (() (Binders $xs $e))))))

(= (lean:binder $e)
   (case (lean:force $e)
     (((Lam $a $b) (Binder $a $b))
      ((Pi $a $b) (Binder $a $b)))))

; The body of a function or a product at arguments, and their proofs.
(= (lean:along $e $args)
   (if (== $args ()) (Along $e ())
       (let* ((($x $others) (decons-atom $args)) ((Binder $a $b) (lean:binder $e))
              ((Typed $_a $p) (lean:check $x $a)) ((Along $rest $ps) (lean:along ($b $x) $others)))
         (Along $rest (cons-atom $p $ps)))))

; The same without any proof.
(= (lean:at $e $args)
   (if (== $args ()) $e
       (let* ((($x $others) (decons-atom $args)) ((Binder $_a $b) (lean:binder $e)))
         (lean:at ($b $x) $others))))

; ---- Recursors. A recursor is applied to parameters, motives and minor premises, N
; in all, then to indices and the major premise. Only the major premise needs
; evaluation, until it shows a constructor.
; An exposed constructor, a step on the major premise, and a possible
; change of representative are different observations. Both conversion
; and computation consult the same observation before asking for a proof.
(= (lean:recurse $rec $args)
   (let* (((Global $name $_ls $_t (Recursor $n $i $form)) $rec)
          ((Split $front $last) (lean:split (+ $n $i) $args)) ($major (car-atom $last)))
     (case (lean:major-view $name $form $major)
       (((Exposed $head $cargs $rhs)
         (let* (((Split $fixed $_indices) (lean:split $n $front)) ($subject (lean:apps $rec $args)))
           (lean:use-rule $subject $rec $rhs $fixed $head $cargs)))
        ((Under $_motion)
         (lean:change-argument (lean:apps $rec $front) $major (lean:ask (Whnf $major))))
        ((Try $method)
         (lean:change-argument (lean:apps $rec $front) $major
           (lean:other-form $method $rec $front $major)))))))

(= (lean:major-view $name $form $major)
   (case $form
     ((NoRules Blocked)
      ((AsGiven $large $shape)
       (let (Spine $_f $head $args) (lean:spine $major ())
         (case (lean:rule-for $name $head)
           ((($rhs) (if (lean:syntactic-head $major) (Exposed $head $args $rhs)
                       (lean:proof-view $large $shape)))
            (() (lean:proof-view $large $shape))))))
      ($_ (let (Spine $_f $head $args) (lean:spine $major ())
            (case (lean:rule-for $name $head)
              ((($rhs) (Exposed $head $args $rhs))
               (() (case (lean:motion-within $major)
                     ((Stuck (lean:neutral-view $head $form))
                      ($motion (Under $motion))))))))))))

; Opening a suspended template also substitutes lets. This operation
; must keep a let distinct from an already exposed constructor.
(= (lean:syntactic-head $e)
   (case (collapse (lean:head-let $e))
     ((() (case (lean:force $e)
            (((App $f $_x) (lean:syntactic-head $f)) ($_ true))))
      ($_ false))))

(= (lean:head-let (Delayed $_k $id))
   (let* (((Of $code $_env) (lean:get &lean:readings $id))
          ((Zeta $_value $_body) (lean:get &lean:expressions $code)))
     true))

(= (lean:proof-view $large $shape)
   (case $shape
     (((Only $_ctor $_np) (Try $shape))
      ((Single $_ctor $_np) (if $large (Try Record) Blocked))
      ($_ Blocked))))

(= (lean:neutral-view $head $form)
   (case $form
     ((None Blocked)
      (Quotient
       (case $head
         (((Global $_name $_ls $_type (Theorem $_us $_value))
           (if (lean:features) Blocked (Try Reveal)))
          ($_ Blocked))))
      ($_ (Try $form)))))

(= (lean:rule-for $recursor $head)
   (collapse (let (Global $name $_us $_t $_role) $head
               (lean:get &lean:clauses (At $recursor $name)))))

; From x = v to f x = f v.
(= (lean:change-argument $fn $x (Reduced $v $t $p))
   (let* (((Typed (Pi $a $b) $i) (lean:head (lean:infer $fn)))
          ((Typed $_a $j) (lean:fit (Typed $t $p) $a)))
     (Reduced (App $fn $v) ($b $x) (lean:save ("App") ($i $j)))))

; A rule is a closed equation between two functions, of the recursor's first N
; arguments and the fields of a constructor. It is typed once, and both functions
; are applied. If the parts of the subject are written otherwise than in the rule,
; prove them equal first.
(= (lean:use-rule $subject $rec $rhs $fixed $ctor $cargs)
   (let* (((Global $name $_us $_t (ConstructorOf $_family $np $_nf)) $ctor)
          ((Split $_params $fields) (lean:split $np $cargs)) ($xs (append $fixed $fields))
          ((Equation $law $function $left $type $by-left $by-right)
           (lean:ask (Rule $rec $name $rhs)))
          ((Along $value $inputs) (lean:along $function $xs))
          ($p (lean:save ("Betas") (cons-atom $by-left $inputs)))
          ($q (lean:save ("Betas") (cons-atom $by-right $inputs)))
          ($back (lean:save ("Symm") ($p))) ($across (lean:apply-law $law $inputs))
          ($onward (lean:save ("Trans") ($across $q))) ($r (lean:save ("Trans") ($back $onward)))
          ($a (lean:replace 0 $xs $left)) ($t (lean:replace 0 $xs $type)))
     (if (lean:identical $subject $a) (Reduced $value $t $r)
         (let* (($same (lean:congruent $subject $a (lean:force $subject) (lean:force $a)))
                ((Typed $s $j) (lean:join $same (Typed $t $r))))
           (Reduced $value $s $j)))))

(= (lean:apply-law $law $inputs)
   (if (== $inputs ()) $law
       (let ($p $others) (decons-atom $inputs)
         (lean:apply-law (lean:save ("App") ($law $p)) $others))))

(= (lean:open-rule $rec $ctor $rhs)
   (let* (((Global $name $ls $_t (Recursor $n $i $_form)) $rec)
          ((Declared $vars $_type $_role) (lean:get &lean:constants $name))
          ((Declared $_vs $_ct (ConstructorOf $_family $np $nf))
           (lean:get &lean:constants $ctor))
          ($function (lean:right-side $name $vars $ls $rhs)) ($all (+ $n $nf))
          ((Binders $xs $right) (lean:open-binders $function 0 $all ()))
          ((Split $fixed $fields) (lean:split $n (reverse $xs)))
          ($left (lean:left-side $rec $i $fixed $ctor $np $fields))
          ((Typed $t $p) (lean:infer $left)) ((Typed $_same $q) (lean:check $right $t))
          ($law (lean:save ("DefEq" $name $ctor $ls) ())))
     (Equation $law $function $left $t (Under $xs $p) (Under $xs $q))))

; The recursor at a constructor. Its type says what the major premise belongs to,
; and so the parameters and levels of the constructor, whatever the indices are. The
; type of the constructor says which indices they are.
(= (lean:left-side $rec $i $fixed $ctor $np $fields)
   (let* (((Global $_name $_ls $type $_role) $rec)
          ((Binder $family $_b) (lean:skip $i (lean:at $type $fixed)))
          ($major (lean:apps (lean:constructor-at $family $ctor $np) $fields))
          ((Typed $t $_p) (lean:infer $major)) ((Spine $_f $_h $all) (lean:spine $t ()))
          ((Split $_params $indices) (lean:split $np $all)))
     (lean:apps $rec (append (append $fixed $indices) ($major)))))

; Pass N binders, whose variables do not matter.
(= (lean:skip $n $e)
   (let (Binder $a $b) (lean:binder $e)
     (if (== $n 0) (Binder $a $b) (lean:skip (- $n 1) ($b (Sort (lean:zero)))))))

; A constructor applied to the parameters of a type that it can belong to.
(= (lean:constructor-at $t $ctor $np)
   (let* (((Spine $_f (Global $_tn $us $_ft $_role) $args) (lean:spine $t ()))
          ((Split $params $_indices) (lean:split $np $args)))
     (lean:apps (lean:constant $ctor $us) $params)))

(= (lean:declared-type $name $ls)
   (let (Global $_name $_ls $type $_role) (lean:force (lean:constant $name $ls)) $type))

; A stuck major premise can still be equal to a constructor, if its type has just
; one. Where rule K holds, the constructor without fields is the only candidate. An
; element of a structure is rebuilt from its projections.
(= (lean:other-form $method $rec $front $x)
   (case $method
     (((Only $ctor $np)
       (let* (((Typed $t $_p) (lean:exposed (lean:infer $x)))
              ($other (lean:constructor-at $t $ctor $np))
              ((Typed $s $q) (lean:compare $x $other)))
         (Reduced $other $s $q)))
      (Record (lean:expand $x))
      (Reveal (lean:unfold-theorem $x))
      ((Single $ctor $np)
       (case (lean:settled $x)
         ((Proof (if (lean:features) (empty)
                     (lean:representative $rec $ctor $np $front $x)))
          ($_ (lean:expand $x))))))))

; A proof in a family such as P i may hide all of its implementation.
; If the constructor's fields are indices, the type already supplies
; them. The new constructor application must independently type check
; at the original proposition before proof irrelevance can be used.
(= (lean:representative $rec $ctor $np $front $x)
   (case (collapse (lean:from-indices $ctor $x))
     ((($form) $form)
      (() (case (collapse (lean:expand $x))
            ((($record) $record)
             (() (lean:other-proof $rec $ctor $np $front $x))))))))

(= (lean:from-indices $ctor $x)
   (let* (($layout (lean:indexed-fields $ctor))
          ((Typed $at $_p) (lean:exposed (lean:infer $x)))
          ($form (lean:index-constructor $layout $at))
          ((Typed $s $q) (lean:irrelevant $x $form)))
     (Reduced $form $s $q)))

; Propose a constructor using only fields supplied by actual indices.
; Both the proof replacement and a closed counterexample still need
; typing evidence at the original domain.
(= (lean:indexed-fields $ctor)
   (let* (((Declared $_keys $_type (ConstructorOf $family $np $nf)) (lean:get &lean:constants $ctor))
          (true (> $nf 0)))
     (Indexed $ctor $family $np $nf)))

(= (lean:index-constructor (Indexed $ctor $family $np $nf) $at)
   (let* (((Spine $_f (Global $family $us $_t $_role) $args) (lean:spine $at ()))
          ((Split $params $indices) (lean:split $np $args))
          (true (>= (size-atom $indices) $nf))
          ($type (lean:at (lean:declared-type $ctor $us) $params))
          ($fields (lean:index-inputs $type $indices 0 $nf)))
     (lean:apps (lean:constant $ctor $us) (append $params $fields))))

(= (lean:index-inputs $type $indices $j $nf)
   (if (== $j $nf) ()
       (let* (($_work (lean:charge 1))
              (($place) (lean:index-of-field $type $j (size-atom $indices)))
              ($more (lean:index-inputs $type $indices (+ $j 1) $nf)))
         (cons-atom (index-atom $indices $place) $more))))

; A recursion on a proof, such as one of accessibility, is held up by a theorem,
; which has no equation. But any two proofs of a proposition are equal, so another one
; can take its place: one in constructor form, or the one that the theorem was proved
; with. That waits until the declaration has failed.
(= (lean:other-proof $rec $ctor $np $front $x)
   (case (get-state &lean:proofs)
     ((Rebuilt
       (case (collapse (lean:constructor-form $rec $ctor $np $front $x))
         ((($form) $form)
          ($_ (lean:unfold-theorem $x)))))
      (Unfolded (lean:unfold-theorem $x))
      ($_ (let $_wanted (change-state! &lean:proofs Wanted) (empty))))))

(= (lean:unfold-theorem $x)
   (let* (((Spine $_f $head $args) (lean:spine $x ()))
          ((Global $_c $_ls $_t (Theorem $us $value)) $head)
          ($y (lean:apps (lean:pending $us () $value) $args))
          ((Typed $t $p) (lean:irrelevant $x $y)))
     (Reduced $y $t $p)))

; The constructor form. A field of it is an index of the
; proposition, or a proof, and then the recursor itself yields it for a motive in
; Prop. If the proof has a normal form without variables, and nothing rests on an
; axiom or an opaque constant, the theorem has a constructor form as well and the
; recursion comes to an end. It can be long, and equal inputs usually decide a
; comparison without it. So it waits until the declaration has failed.
(= (lean:constructor-form $rec $ctor $np $front $x)
   (let* (((Global $name $ls $_t (Recursor $n $_i $_form)) $rec)
          (($u $us) (decons-atom $ls)) (false (== $u (lean:zero)))
          (true (lean:determined $x)) ((Split $_fixed $indices) (lean:split $n $front))
          ((Split $params $_others) (lean:split $np $front)) ($levels (cons-atom (lean:zero) $us))
          ($eliminator (lean:apps (lean:constant $name $levels) $params))
          ($type (lean:at (lean:declared-type $ctor $us) $params)) ($given (append $indices ($x)))
          ($form (lean:apps (lean:apps (lean:constant $ctor $us) $params)
                            (lean:field-values $eliminator $type $type 0 $given)))
          ((Typed $t $p) (lean:irrelevant $x $form)))
     (Reduced $form $t $p)))

; Whether a term has a normal form without variables. Evaluate it only as far as
; that takes.
(= (lean:determined $e)
   (if (== (lean:support $e) 0) true (lean:ask (Determined $e))))

(= (lean:has-closed-form $e)
   (let* (($w (if (== (lean:motion $e) Stuck) $e
                  (let (Reduced $v $_t $_p) (lean:ask (Whnf $e)) $v)))
          ((Spine $_f $head $args) (lean:spine $w ())))
     (case $head
       (((Global $_c $_ls $_type $_role) (lean:all-determined $args))
        ($_ false)))))

(= (lean:all-determined $es)
   (if (== $es ()) true
       (let ($e $others) (decons-atom $es)
         (if (lean:determined $e) (lean:all-determined $others) false))))

; The fields of a proof, from number J on. GIVEN lists the indices and the proof. TYPE
; is the type of the constructor at the parameters, and REST the part from J on.
(= (lean:field-values $eliminator $type $rest $j $given)
   (case (lean:force $rest)
     (((Pi $_a $b)
       (let* (($value (lean:field-value $eliminator $type $j $given)) ($next (+ $j 1))
              ($others (lean:field-values $eliminator $type ($b $value) $next $given)))
         (cons-atom $value $others)))
      ($_ ()))))

(= (lean:field-value $eliminator $type $j $given)
   (case (lean:index-of-field $type $j (- (size-atom $given) 1))
     ((($place) (index-atom $given $place))
      ($_ (let* (((Typed $t $_p) (lean:infer $eliminator)) ((Binder $motives $b) (lean:binder $t))
                 ($motive (lean:suspend (Over (FieldType $j)) ($motives $eliminator $type)))
                 ((Binder $minors $_c) (lean:binder ($b $motive)))
                 ($minor (lean:suspend (Over (Argument $j)) ($minors))))
            (lean:apps $eliminator (append ($motive $minor) $given)))))))

; Where field J stands among the indices of the type that a constructor makes, if
; it does. The fields stand for themselves.
(= (lean:index-of-field $type $j $count)
   (let* (($n (lean:support $type)) ((Spine $_f $_h $args) (lean:spine (lean:result $type $n) ()))
          ((Split $_params $indices) (lean:split (- (size-atom $args) $count) $args)))
     (collapse (proof:index $indices (Local (+ $n $j) ())))))

(= (lean:result $t $n)
   (case (lean:force $t)
     (((Pi $_a $b) (lean:result ($b (Local $n ())) (+ $n 1)))
      ($_ $t))))

(= (lean:field-type $eliminator $type $rest $i $j $given)
   (let (Binder $a $b) (lean:binder $rest)
     (if (== $i $j) $a
         (let $next ($b (lean:field-value $eliminator $type $i $given))
           (lean:field-type $eliminator $type $next (+ $i 1) $j $given)))))

; A function over all the arguments of a product. The first value is the product. The
; others are kept for the body, and the arguments join them.
(= (lean:open-over $body $env)
   (let ($product $kept) (decons-atom $env)
     (case (lean:force $product)
       (((Pi $a $b)
         (Lam $a
              (|-> ($x) (lean:suspend (Over $body) (cons-atom ($b $x) (append $kept ($x)))))))
        ($_ (case $body
              (((Argument $j) (index-atom $kept $j))
               ((FieldType $j)
                (let* (((Split $first $given) (lean:split 2 $kept)) ($type (index-atom $first 1)))
                  (lean:field-type (index-atom $first 0) $type $type 0 $j $given))))))))))

; ---- Projections. A guard relates the field universe to that of
; the receiver. A packet requiring an unconditional proof retains
; the stricter check and its original premise.
(= (lean:field-allowed $l $m)
   (if (writer:joint-projections)
       (lean:level-eq (lean:imax $m $l) (lean:max $m $l))
       (lean:level-eq $m (lean:zero))))

(= (lean:field-eq $tn $i $s $comparison)
   (let* (((Structure $ctor $np $ni $nf $_eta) (lean:get &lean:structures $tn)) (true (< $i $nf))
          ((Typed $t $r) (lean:exposed $comparison))
          ((Spine $_f (Global $tn $ls $former $_role) $args) (lean:spine $t ()))
          (true (== (size-atom $args) (+ $np $ni))) ((Sort $l) (lean:force (lean:at $former $args)))
          ((Typed $_sort $p) (lean:check $t (Sort $l))) ($guard (if (lean:features) false (not (lean:positive $l))))
          ((Split $params $_indices) (lean:split $np $args))
          ($fields (lean:at (lean:declared-type $ctor $ls) $params))
          ((Earlier $a $ps) (lean:earlier-fields $guard $l $tn $s 0 $i $fields))
          ((Typed (Sort $k) $q) (lean:head (lean:infer $a)))
          (true (if $guard (lean:field-allowed $l $k) true)))
     (Typed $a (lean:save ("ProjEq" $i) (append ($p $r) (append $ps ($q)))))))

; The type of field I and the sort evidence for its dependencies.
(= (lean:earlier-fields $guard $l $tn $s $j $i $rest)
   (let (Binder $a $b) (lean:binder $rest)
     (if (== $j $i) (Earlier $a ())
         (let* (($ps (if (and $guard (lean:uses-variable $a $b)) (lean:guarded-domain $l $a) ()))
                ($next (+ $j 1)) ($later ($b (Proj $tn $j $s)))
                ((Earlier $type $qs) (lean:earlier-fields $guard $l $tn $s $next $i $later)))
           (Earlier $type (append $ps $qs))))))

(= (lean:guarded-domain $l $a)
   (if (writer:joint-projections)
       (let* (((Typed (Sort $m) $p) (lean:head (lean:infer $a)))
              (true (lean:field-allowed $l $m)))
         ($p))
       (let (Typed $_t $p) (lean:check $a (Sort (lean:zero))) ($p))))

; Whether a body mentions its variable: its support rises when it is opened at a
; stand-in on the first level that is free. The reader checks the occurrence too.
(= (lean:uses-variable $a $b)
   (let $n (max (lean:support $a) (lean:support ($b (Sort (lean:zero)))))
     (== (lean:support ($b (Local $n ()))) (+ $n 1))))

(= (lean:project-direct $tn $i $s)
   (let* (((Structure $ctor $np $_ni $nf $_eta) (lean:get &lean:structures $tn))
          ((Spine $_f $head $args) (lean:spine $s ())))
     (case $head
       (((ByteValue $xs) (let 0 $i (lean:byte-view $xs $s)))
        ((StrValue $text)
         (if (lean:features) (let 0 $i (lean:text-view $text $s))
             (let* (((Reduced $written $t $p) (lean:expand-string $text))
                    ((Typed $a $q) (lean:field-eq $tn $i $s (Typed $t $p))))
               (Reduced (Proj $tn $i $written) $a $q))))
        ((Global $ctor $_us $ctype $_role)
         (let* ((true (== (size-atom $args) (+ $np $nf)))
                ((Typed $t $p) (lean:infer (Proj $tn $i $s))) ($v (index-atom $args (+ $np $i)))
                ((Typed $_v $q) (lean:check $v $t)) ((Along $_rest $ps) (lean:along $ctype $args)))
           (Reduced $v $t (lean:save ("ProjBeta") (append ($p $q) $ps)))))
        ($_ (let* (((Reduced $w $t $p) (lean:ask (Whnf $s)))
                   ((Typed $a $q) (lean:field-eq $tn $i $s (Typed $t $p))))
              (Reduced (Proj $tn $i $w) $a $q)))))))

; ---- Congruence. Two terms of one form are equal if their parts are. An
; application checks the argument against the domain only when it has exposed the
; type of the function, which gives the type of the whole.
; A nullary constructor or numeral at the end of an application can decide
; congruence before an expensive argument to its left. Ask the same
; typed comparison, since even different constructors can be proofs.
(= (lean:visit-last $x $y)
   (if (== $x $y) false
       (case (Pair (lean:force $x) (lean:force $y))
         (((Pair (Global $c $_ls $_t (ConstructorOf $tn 0 0)) (Global $d $_us $_u (ConstructorOf $tn 0 0)))
           (not (== $c $d)))
          ((Pair (NatValue $i) (NatValue $j)) (not (== $i $j)))
          ($_ false)))))

(= (lean:congruent $a $b $left $right)
   (case (Pair $left $right)
     (((Pair (Local $_n $step) (Local $_m $other))
       (let true (== $step $other) (Typed (lean:type-of $left) $step)))
      ((Pair (Sort $u) (Sort $v))
       (let true (lean:level-eq $u $v)
         (Typed (Sort (lean:succ $u)) (lean:save ("SortEq" $u $v) ()))))
      ((Pair (Global $c $ls $t $_r) (Global $d $ms $_t $_s))
       (let* ((true (== $c $d)) (true (lean:levels-eq $ls $ms)))
         (Typed $t (lean:save ("ConstEq" $c $ls $ms) ()))))
      ((Pair (NatValue $n) (NatValue $n))
       (Typed (lean:constant ("Nat") ()) (lean:save ("NatLit" $n) ())))
      ((Pair (ByteValue $xs) (ByteValue $xs)) (lean:byte-literal $xs))
      ((Pair (StrValue $s) (StrValue $s))
       (Typed (lean:constant ("String") ()) (lean:save ("StrLit" $s) ())))
      ((Pair (Proj $tn $i $x) (Proj $tn $i $y)) (lean:field-eq $tn $i $x (lean:compare $x $y)))
      ((Pair (App $f $x) (App $h $y))
       (let* (($_early (if (lean:visit-last $x $y) (lean:compare $x $y) true))
              ((Typed (Pi $c $d) $p) (lean:head (lean:functions-eq $f $h)))
              ((Typed $_c $q) (if (== $x $y) (lean:check $x $c)
                                  (lean:fit (lean:compare $x $y) $c))))
         (Typed ($d $x) (lean:save ("App") ($p $q)))))
      ((Pair (Lam $c $p) (Lam $d $q))
       (let* (((Below $x $_u $i $body) (lean:below $a $b $c $d $p $q)) ((Typed $t $j) $body))
         (Typed (lean:function-type $c $x $t) (lean:save ("Lam") ($i (Under ($x) $j))))))
      ((Pair (Pi $c $p) (Pi $d $q))
       (let* (((Below $x $u $i $body) (lean:below $a $b $c $d $p $q))
              ((Typed (Sort $v) $j) (lean:head $body)))
         (Typed (Sort (lean:imax $u $v)) (lean:save ("Pi") ($i (Under ($x) $j))))))
      ($_ (empty)))))

; The domains C and D of the binders A and B, and the bodies at a new variable.
(= (lean:below $a $b $c $d $p $q)
   (let* (((Typed (Sort $u) $i) (lean:head (lean:types-eq $c $d)))
          ($x (lean:variable (max (lean:support $a) (lean:support $b)) $c)))
     (Below $x $u $i (lean:compare ($p $x) ($q $x)))))

; The heads of two applications decide how they are compared. The function
; parts on the way to the heads follow, argument by argument.
(= (lean:functions-eq $f $h)
   (if (== $f $h) (lean:infer $f)
       (let* (($a (lean:force $f)) ($b (lean:force $h)))
         (case (Pair $a $b)
           (((Pair (App $_f $_x) (App $_h $_y)) (lean:congruent $f $h $a $b))
            ((Pair (Global $c $_ls $_t $_l) (Global $c $_ms $_u $_r))
             (lean:congruent $f $h $a $b))
            ($_ (lean:compare $f $h)))))))

; Eta. A function is the lambda that applies it, and an element of a
; structure is the constructor applied to its projections.
(= (lean:expand $x)
   (let (Typed $t $p) (lean:exposed (lean:infer $x))
     (case (lean:force $t)
       (((Pi $a $_b)
         (let* (((Typed $_t $q) (lean:backwards (Typed $t (lean:save ("Eta") ($p)))))
                ($lambda (lean:suspend Applied ($a $x))))
           (Reduced $lambda $t $q)))
        ($_ (lean:rebuild $x $t $p))))))

(= (lean:rebuild $x $t $p)
   (let* (((Spine $_f (Global $tn $_ls $_ft $_role) $_args) (lean:spine $t ()))
          ((Structure $ctor $np 0 $nf true) (lean:get &lean:structures $tn))
          ($rebuilt (lean:apps (lean:constructor-at $t $ctor $np) (lean:projections $tn $x $nf ())))
          ((Typed $_t $q) (lean:check $rebuilt $t)))
     (Reduced $rebuilt $t (lean:save ("StructEta") ($p $q)))))

(= (lean:projections $tn $s $n $rest)
   (if (== $n 0) $rest
       (let $k (- $n 1) (lean:projections $tn $s $k (cons-atom (Proj $tn $k $s) $rest)))))

; A lambda, or a constructor of a structure with all its arguments.
(= (lean:canonical $e)
   (case (lean:force $e)
     (((Lam $_a $_b) true)
      ((App $_f $_x)
       (let (Spine $_g $head $args) (lean:spine $e ())
         (case (collapse (let* (((Global $name $_ls $_t (ConstructorOf $tn $_p $_n)) $head)
                                ((Structure $name $np 0 $nf true) (lean:get &lean:structures $tn)))
                           (== (size-atom $args) (+ $np $nf))))
           (((true) true)
            ($_ false)))))
      ($_ false))))

; Compare partly applied constructors and recursors as functions
; at a fresh argument. A comparison of unrelated functions can use
; the same construction at a type where every pair agrees.
(= (lean:waits $e)
   (let (Spine $_f $head $args) (lean:spine $e ())
     (case $head
       (((Global $_ctor $_ls $_t (ConstructorOf $tn $np $nf))
         (if (< (size-atom $args) (+ $np $nf))
             (case (collapse (lean:get &lean:structures $tn))
               ((((Structure $_c $_p 0 $_fields true)) true) ($_ false)))
             false))
        ((Global $_r $_ls $_t (Recursor $n $i $mode))
         (if (and (lean:features) (<= (size-atom $args) (+ $n $i)))
             (lean:waits-for-major $mode) false))
        ($_ false)))))

(= (lean:waits-for-major $mode)
   (case $mode
     (((AsGiven $_large $shape) (lean:waits-for-major $shape))
      ((Only $_ctor $_np) true)
      ((Single $ctor $_np)
       (let (Declared $_keys $_t (ConstructorOf $tn $_params $_nf)) (lean:get &lean:constants $ctor)
         (case (collapse (lean:get &lean:structures $tn))
           ((((Structure $_c $_p 0 $_fields true)) true) ($_ false)))))
      ($_ false))))

; Both expansions are individual equations. The middle equation
; checks each part in order, and the final one is used backwards.
(= (lean:by-parts $a $b)
   (let* (((Reduced $x $s $p) (lean:expand $a))
          ((Reduced $y $t $q) (lean:expand $b))
          ((Some $middle) (lean:try (Congruent $x $y))))
     (lean:join (Typed $s $p) (lean:join $middle (lean:backwards (Typed $t $q))))))

; Prove x = y at two independent variables of the given type.
; Abstraction and two ordinary beta steps transport this equation
; to each requested pair, even when the arguments are open.
(= (lean:unique $t)
   (let* (($n (lean:support $t)) ($x (lean:variable $n $t)) ($y (lean:variable (+ $n 1) $t))
          ((Typed $_t $p) (lean:fit (lean:by-parts $x $y) $t)))
     (Under ($y $x) $p)))

; In a historical export two neutral applications can agree through
; the same eta constructor. Reconstruct the two sides at fresh locals,
; compare their fields and specialize only that checked equation.
(= (lean:from-unique $a $b)
   (let* (((Typed $t $p) (lean:exposed (lean:infer $a)))
          (true (if (lean:features) true (lean:eta-record $t)))
          ((Some $law) (lean:try (Unique $t))) ((Typed $_t $q) (lean:check $b $t)))
     (Typed $t (lean:specialize $law ($p $q)))))

; Only functions and records admitting eta can have a second comparison
; by expansion. For other types the enclosing comparison already records
; the result. Run congruence directly, without opening a second search
; and retaining every pending argument in the refusal table.
(= (lean:neutral-equality $a $b)
   (let (Typed $t $_p) (lean:exposed (lean:infer $a))
     (case (lean:force $t)
       (((Pi $_c $_d) (lean:expandable-equality $a $b))
        ($_ (if (lean:eta-record $t) (lean:expandable-equality $a $b)
                (lean:congruent $a $b (lean:force $a) (lean:force $b))))))))

(= (lean:eta-record $t)
   (case (lean:spine $t ())
     (((Spine $_f (Global $tn $_ls $_ft $_role) $_args)
       (case (collapse (lean:get &lean:structures $tn))
         ((((Structure $_c $_np 0 $_fields true)) true) ($_ false))))
      ($_ false))))

(= (lean:expandable-equality $a $b)
   (case (lean:try (Congruent $a $b))
     (((Some $equation) $equation)
      (None (if (or (lean:waits $a) (lean:waits $b))
                (lean:by-parts $a $b)
                (lean:from-unique $a $b))))))

; Neither side can move. If just one of them is canonical, write the other
; in the same form. Then compare part by part.
(= (lean:stuck-eq $a $b)
   (case (Pair (lean:canonical $a) (lean:canonical $b))
     (((Pair true false) (lean:backwards (lean:onward (lean:expand $b) $a)))
      ((Pair false true) (lean:onward (lean:expand $a) $b))
      ((Pair false false) (lean:neutral-equality $a $b))
      ($_ (lean:congruent $a $b (lean:force $a) (lean:force $b))))))

; ---- Conversion. If two terms are written alike, one reflexive derivation supplies
; both endpoints. Otherwise the type decides whether to look any further.
(= (lean:compare-direct $a $b)
   (if (lean:identical $a $b) (lean:infer $a)
       (case (lean:settled $a)
         ((Proof (lean:irrelevant $a $b))
          (Unit (lean:same-unit $a $b))
          ($_ (lean:meet $a $b))))))

; The type alone can settle a comparison. Two proofs of one proposition are
; equal, and so are two elements of a structure without fields.
(= (lean:settled $a)
   (case (lean:force $a)
     (((Sort $_u) Data)
      ((Pi $_a $_b) Data)
      ($_ (let* (((Typed $t $p) (lean:infer $a))
                 ((Typed (Sort $l) $_q) (lean:head (lean:infer $t))))
            (if (lean:level-eq $l (lean:zero)) Proof
                (let* (((Typed $s $_r) (lean:exposed (Typed $t $p)))
                       ((Spine $_f $head $_args) (lean:spine $s ())))
                  (case (collapse (let (Global $tn $_ls $_ft $_role) $head
                                    (lean:get &lean:structures $tn)))
                    ((((Structure $_ctor $_np 0 0 true)) Unit)
                     ($_ Data))))))))))

; Equal propositions are insufficient. Prove that the common type is
; in Prop and that each of the two terms inhabits it.
(= (lean:irrelevant $a $b)
   (let* (((Typed $t $i) (lean:infer $a)) ((Typed $_s $p) (lean:check $t (Sort (lean:zero))))
          ((Typed $_u $j) (lean:check $b $t)))
     (Typed $t (lean:save ("ProofIrrel") ($p $i $j)))))

; Both are the constructor.
(= (lean:same-unit $a $b)
   (let* (((Typed $t $p) (lean:exposed (lean:infer $a))) ((Typed $_t $q) (lean:check $b $t))
          ((Reduced $_c $_r $i) (lean:rebuild $a $t $p))
          ((Reduced $_d $_s $j) (lean:rebuild $b $t $q)))
     (lean:join (Typed $t $i) (lean:backwards (Typed $t $j)))))

; How a term can move. (Moves N): by itself, the higher N the sooner. Literal:
; by writing out one constructor, which waits until the other side of a
; comparison cannot move. Eta: only after a stuck element of a structure is
; rebuilt. Else Stuck. An application can saturate a recursor or supply an
; argument to a lambda. Otherwise it moves exactly when its head does,
; including a projection that returns a function. A projection does not wait
; for a definition on the other side: it may lead to that very definition, as
; x / y leads to Nat.div x y through its instance.
(= (lean:motion $e)
   (case (lean:force $e)
     (((Global $_c $_us $_t (Definition $height $_v)) (Moves $height))
      ((NatValue $_n) Literal)
      ((StrValue $_text) (if (lean:features) Stuck Literal))
      ((Proj $tn $_i $s)
       (let* (((Structure $ctor $_np $_ni $_nf $_eta) (lean:get &lean:structures $tn))
              ((Spine $_f $head $_args) (lean:spine $s ())))
         (case $head
           (((Global $ctor $_us $_t $_role) (lean:at-once))
            ((ByteValue $_xs) (if (== $_i 0) (lean:at-once) Stuck))
            ((StrValue $_text) (if (or (not (lean:features)) (== $_i 0)) (lean:at-once) Stuck))
            ($_ (case (lean:motion-within $s)
                  (((Moves $_h) (lean:at-once))
                   ($motion $motion))))))))
      ((App $_f $_x)
       (let (Spine $_g $head $args) (lean:spine $e ())
         (case $head
           (((Lam $_d $_b) (lean:at-once))
            ((Global $name $_ls $_type (Recursor $n $i $form))
             (let $m (+ $n $i)
               (if (> (size-atom $args) $m)
                   (lean:motion-of-major $e $name $form (index-atom $args $m)) Stuck)))
            ($_ (lean:motion $head))))))
      ($_ Stuck))))

; Computation comes before any definition is unfolded.
(= (lean:at-once) (Moves 1000001))

; A literal in a place that demands a constructor is written out at once.
(= (lean:motion-within $e)
   (let $motion (lean:motion $e) (if (== $motion Literal) (lean:at-once) $motion)))

(= (lean:motion-of-major $e $recursor $form $major)
   (case (lean:major-view $recursor $form $major)
     (((Exposed $_head $_args $_rhs) (lean:at-once))
      ((Under $motion) $motion)
      ((Try $method)
       (if (== (lean:try (Reduce $e)) None) Stuck
           (case $method (((Only $_c $_np) (lean:at-once)) ($_ Eta)))))
      (Blocked Stuck))))

; Go on from the equation a = w to a = b. The type is that of a, so it has
; been looked at.
(= (lean:onward (Reduced $w $t $p) $b)
   (if (lean:identical $w $b) (Typed $t $p)
       (lean:join (Typed $t $p) (lean:ask (Meet $w $b)))))

; Two terms of data. Two uses of one definition are equal if their arguments are,
; and if their values are. Usually the arguments show it quickly. But an argument
; that is not used can take very long to compare. So the values get a small share of
; the work before the arguments get all that is left.
(= (lean:meet $a $b)
   (if (lean:same-definition $a $b)
       (case (lean:attempt 16 (Congruent $a $b))
         (((Some $found) $found)
          (None (lean:unfold $a $b))
          (Unsettled
           (case (lean:after-congruence $a $b)
             (((Some $found) $found)
              ($_ (case (lean:try (Congruent $a $b))
                    (((Some $found) $found)
                     (None (lean:unfold $a $b))))))))))
       (lean:unfold $a $b)))

(= (lean:same-definition $a $b)
   (case (Pair (lean:spine $a ()) (lean:spine $b ()))
     (((Pair (Spine $_f (Global $c $_ls $_t (Definition $_h $_v)) $xs)
             (Spine $_g (Global $c $_ms $_u $_r) $ys))
       (== (size-atom $xs) (size-atom $ys)))
      ($_ false))))

; Choose the side to move deterministically, because trying every
; interleaving of reductions repeats the same comparisons. If both can move,
; the higher definition is unfolded, since it may lead to the other. If
; only one can, it goes as far as it gets.
(= (lean:unfold $a $b)
   (case (Pair (lean:motion $a) (lean:motion $b))
     (((Pair (Moves $m) (Moves $n))
       (if (< $m $n) (lean:backwards (lean:onward (lean:reduce $b) $a))
           (lean:onward (lean:reduce $a) $b)))
      ((Pair (Moves $_m) $_) (lean:onward (lean:ask (Whnf $a)) $b))
      ((Pair $_ (Moves $_n)) (lean:backwards (lean:onward (lean:ask (Whnf $b)) $a)))
      ((Pair Literal Literal) (empty))
      ((Pair Literal $_) (lean:onward (lean:reduce $a) $b))
      ((Pair $_ Literal) (lean:backwards (lean:onward (lean:reduce $b) $a)))
      ((Pair Stuck Stuck) (lean:stuck-eq $a $b))
      ((Pair $left $_)
       (case (lean:try (Stuck $a $b))
         (((Some $found) $found)
          (None (if (== $left Eta) (lean:onward (lean:reduce $a) $b)
                    (lean:backwards (lean:onward (lean:reduce $b) $a))))))))))

; A saturated projection, such as a method of an arithmetic instance,
; can expose the same operation as a direct call. Give this route a
; bounded share before attempting the arguments without a limit.
(= (lean:after-congruence $a $b)
   (case (collapse (lean:try-aligned $a $b))
     (((cons (Some $p) ()) (Some $p))
      ($_ (lean:alternate $a $b)))))

; Equal left-associated calls can follow the same operator for a long
; run. Seek one typed congruence for the whole run before considering
; a separate evaluation strategy at each prefix.
(= (lean:try-aligned $a $b)
   (let* (($left (get-state &lean:left)) (true (> $left 512))
          ((App $f $_x) (lean:force $a)) ((App $op $m) (lean:force $f))
          ((App $g $_y) (lean:force $b)) ((App $op $n) (lean:force $g))
          (false (== $m $n))
          (true (lean:continues $op $m $n)))
     (lean:attempt (integer:shift-right $left 1) (Aligned $op $a $b))))

(= (lean:continues $op $m $n)
   (case (Pair (lean:force $m) (lean:force $n))
     (((Pair (App $f $_x) (App $g $_y))
       (case (Pair (lean:force $f) (lean:force $g))
         (((Pair (App $op $_a) (App $op $_b)) true)
          ($_ false))))
      ($_ false))))

(= (lean:aligned $op $m $n)
   (let* (($_work (lean:charge 1))
          ((App $f $x) (lean:force $m)) ((App $op $a) (lean:force $f))
          ((App $g $y) (lean:force $n)) ((App $op $b) (lean:force $g))
          ((Typed (Pi $c $d) $p) (lean:head (lean:infer $op)))
          ($inner (if (== $a $b) (lean:infer $a)
                      (if (lean:continues $op $a $b) (lean:aligned $op $a $b)
                          (lean:compare $a $b))))
          ((Typed $_c $q) (lean:fit $inner $c))
          ((Typed (Pi $h $k) $r) (lean:head (Typed ($d $a) (lean:save ("App") ($p $q)))))
          ($tail (if (== $x $y) (lean:infer $x)
                     (if (lean:same-definition $x $y)
                         (case (lean:attempt 96 (Together $x $y))
                           (((Some $eq) $eq) ($_ (lean:compare $x $y))))
                         (lean:compare $x $y))))
          ((Typed $_h $s) (lean:fit $tail $h)))
     (Typed ($k $x) (lean:save ("App") ($r $s)))))

(= (lean:alternate $a $b)
   (case (lean:spine $a ())
     (((Spine $_f (Global ("Nat" "add") () $_t $_r) ($m $_y))
       (let (Spine $_h $_head ($n $_z)) (lean:spine $b ())
         (if (== $m $n) Unsettled
             (case (lean:attempt 4096 (Offsets $a $b))
               (((Some $p) (Some $p))
                ($_ (lean:attempt 64 (Unfold $a $b))))))))
      ((Spine $_g (Global $_name $_ls $_s (Definition $_height $value)) $args)
       (if (lean:method $value $args) (lean:attempt 4096 (Unfold $a $b))
           (case (lean:attempt 4096 (Together $a $b))
             (((Some $p) (Some $p))
              ($_ (lean:attempt 64 (Unfold $a $b))))))))))

; A forwarding definition can pass an expensive argument to another
; function which discards it. Contract both calls at the common head.
; Each contraction still supplies a typing for every argument. Stop as
; soon as the endpoints agree or the common definition is lost.
(= (lean:together $a $b)
   (let* (((Reduced $x $s $p) (lean:first-step $a))
          ((Reduced $y $t $q) (lean:first-step $b))
          ($left (if (lean:identical $x $y) (Typed $s $p)
                     (let true (lean:same-definition $x $y)
                       (lean:join (Typed $s $p) (lean:ask (Together $x $y)))))))
     (lean:join $left (lean:backwards (Typed $t $q)))))

(= (lean:method $value $args)
   (if (< (size-atom $args) 2) false
       (case (lean:force $value)
         (((Proj $_r $_i $_s) true)
          ((Lam $_a $body) (lean:method ($body (car-atom $args)) (cdr-atom $args)))
          ($_ false)))))

; Inputs come in application order, the bound variables innermost first.
(= (lean:specialize $law $inputs) (writer:substitute $law $inputs))

; Each specialization uses the same abstractions and the same two
; reflexive bodies. Keep them with the equation they are derived from.
(= (lean:make &lean:operators (Under $xs $p))
   (let* (($q (lean:save ("Symm") ($p)))
          ($l (lean:save ("Trans") ($p $q))) ($r (lean:save ("Trans") ($q $p))))
     (OpenLaw (Under $xs $l) (Under $xs $r) (lean:abstract-law $xs $p))))

(= (lean:abstract-law $xs $p)
   (if (== $xs ()) $p
       (let* ((($x $more) (decons-atom $xs)) ($d (lean:as-type (lean:type-of $x)))
              ($next (lean:save ("Lam") ($d (Under ($x) $p)))))
         (lean:abstract-law $more $next))))

; Two additions may start differently and still agree after cancelling
; a common numeric offset. Inspect the right arguments first. Each peeled
; successor is licensed by the actual open equation in this export.
(= (lean:offsets $a $b)
   (let* (((App $f $x) (lean:force $a)) ((App $_add $m) (lean:force $f))
          ((App $g $y) (lean:force $b)) ((App $_add2 $n) (lean:force $g))
          ($r (lean:ask (Evaluate $x))) ((Reduced (NatValue $i) $_u $_p) $r)
          ($s (lean:ask (Evaluate $y))) ((Reduced (NatValue $j) $_v $_q) $s)
          (false (== $i $j)) ($k (min $i $j)) (true (<= $k 64))
          ((Some (Licensed $family $_env)) (lean:try (Family add)))
          ((Step $_rule $laws) (lean:get &lean:steps $family))
          ($left (lean:change-argument $f $x $r)) ($right (lean:change-argument $g $y $s))
          ($p (lean:cancel-offset $laws $m $n $i $j $k))
          ((Typed $t $l) (lean:typed-reduction $left))
          ((Typed $u $h) (lean:typed-reduction $right)))
     (lean:join (Typed $t $l) (lean:join $p (lean:backwards (Typed $u $h))))))

(= (lean:typed-reduction (Reduced $_value $t $p)) (Typed $t $p))

(= (lean:cancel-offset $laws $m $n $i $j $k)
   (let* (($_work (lean:charge 1))
          ((Reduced $a $t $p) (lean:peel-offset $laws $m $i $k))
          ((Reduced $b $_u $q) (lean:peel-offset $laws $n $j $k))
          ($eq (if (== $k 0) (lean:compare $a $b)
                   (let* (($inner (lean:cancel-offset $laws $m $n (- $i 1) (- $j 1) (- $k 1)))
                          ((Typed $_t $h) (lean:fit $inner $t))
                          ((Typed $_s $f) (lean:infer (lean:constant ("Nat" "succ") ()))))
                     (Typed $t (lean:save ("App") ($f $h)))))))
     (lean:join (Typed $t $p) (lean:join $eq (lean:backwards (Typed $t $q))))))

(= (lean:peel-offset ($succ $zero) $m $i $k)
   (let* (($t (lean:constant ("Nat") ())) ($f (App (lean:constant ("Nat" "add") ()) $m))
          ($v (NatValue $i)) ((Typed $_tm $x) (lean:check $m $t)))
     (if (and (== $k 0) (> $i 0))
         (let* (($term (App $f $v)) ((Typed $_type $p) (lean:infer $term))) (Reduced $term $t $p))
         (let $open (lean:change-argument $f $v (lean:expand-number $i))
           (if (== $i 0) (lean:go-on $open (Reduced $m $t (lean:specialize $zero ($x))))
               (let* (($pred (NatValue (- $i 1))) ((Typed $_tn $y) (lean:check $pred $t))
                      ($next (App (lean:constant ("Nat" "succ") ()) (App $f $pred))))
                 (lean:go-on $open (Reduced $next $t (lean:specialize $succ ($x $y))))))))))

; A definition taking a constructor followed by a proposition often
; inspects only its first argument. Try its value at a fresh proposition,
; then specialize the whole reduction at once.
(= (lean:binary $f $t $x $y)
   (case (lean:force $y)
     (((Local $_n $_i) (lean:applied (lean:reduce $f) ($x $y)))
      ($_ (case (lean:force $x)
            (((Global $_c $_us $_type (ConstructorOf $_family 0 0))
              (case (lean:attempt 384 (Parametric $f $t $x))
                (((Some (Parametric $var $w $s $p))
                  (let* (((Typed $_u $q) (lean:check $y (Sort (lean:zero))))
                         ($v (lean:replace 0 ($y) $w)) ($ty (lean:replace 0 ($y) $s)))
                    (Reduced $v $ty (lean:specialize (Under ($var) $p) ($q)))))
                 ($_ (lean:applied (lean:reduce $f) ($x $y))))))
             ($_ (lean:applied (lean:reduce $f) ($x $y)))))))))

(= (lean:parametric $f $t $x)
   (let* ((0 (lean:support $x)) ((Pi $_a $b) (lean:force $t))
          ((Pi (Sort (lean:zero)) $_body) (lean:force ($b $x)))
          ($var (lean:variable 0 (Sort (lean:zero))))
          ((Reduced $w $s $p) (lean:ask (Whnf (App (App $f $x) $var)))))
     (Parametric $var $w $s $p)))

; A domain and an expected type must themselves inhabit sorts.
; Compare as types, without trying proof irrelevance on either type.
(= (lean:types-eq $a $b)
   (if (lean:identical $a $b) (lean:infer $a) (lean:ask (Meet $a $b))))

; A table is used through two equations, proved for an arbitrary
; head, tail and index. The head of the call need not be a primitive.
(= (lean:table-or-definition $f $type $args)
   (case (collapse (let* (($request (lean:lookup-shape $f $args))
                          ((Request $_fn $_xs $idx $_cons) $request) (0 (lean:support $idx))) $request))
     ((((Request $fn $xs $index $cons))
       (case (lean:attempt 8192 (LookupLaws $fn $cons))
         (((Some $laws)
           (case (lean:try (Lookup $fn $xs $index $laws))
             (((Some $answer) $answer)
              (None (lean:definition-call $f $type $args)))))
          ($_ (lean:definition-call $f $type $args)))))
      ($_ (lean:definition-call $f $type $args)))))

(= (lean:lookup-shape $f $args)
   (let* (($size (size-atom $args)) (true (>= $size 2))
          ($n (- $size 2)) ($xs (index-atom $args $n))
          ((CellOf $c $_head $_tail) (lean:table-cons $xs))
          ((Spine $_partial (Global $name $_ls $_t $_r) $_parameters) (lean:spine $c ()))
          (true (== $name ("List" "cons")))
          ((Split $front $_end) (lean:split $n $args))
          (0 (lean:support $xs)) (0 (lean:supports $front))
          ($index (index-atom $args (+ $n 1))))
     (Request (lean:apps $f $front) $xs $index $c)))

(= (lean:table-cons $xs)
   (let* (((App $f $tail) (lean:force $xs)) ((App $c $head) (lean:force $f)))
     (CellOf $c $head $tail)))

(= (lean:lookup-laws $fn $cons)
   (let* (((Typed (Pi $a $_b) $_cp) (lean:head (lean:infer $cons)))
          ((Typed (Pi $list $codomain) $_fp) (lean:head (lean:infer $fn)))
          ($x (lean:variable 0 $a)) ($xs (lean:variable 1 $list))
          ((Pi $domain $result) (lean:force ($codomain $xs)))
          ($nat (lean:constant ("Nat") ())) (true (lean:identical $domain $nat))
          ($k (lean:variable 2 $nat)) (true (lean:identical ($result $k) $a))
          ($cell (App (App $cons $x) $xs))
          ($select (App $fn $cell)) ($next (App (lean:constant ("Nat" "succ") ()) $k))
          ((Typed $_a $p) (lean:fit (lean:compare (App $select (NatValue 0)) $x) $a))
          ((Typed $_s $q) (lean:fit (lean:compare (App $select $next) (App (App $fn $xs) $k)) $a))
          ((Some (Licensed $add $_env)) (lean:try (Family add))))
     (Table $cons $a $list (Under ($xs $x) $p) (Under ($k $xs $x) $q) $add)))

(= (lean:lookup $fn $xs $index $laws)
   (let* (($eval (lean:ask (Evaluate $index))) ((Reduced (NatValue $j) $_t $_i) $eval)
          ($first (lean:change-argument (App $fn $xs) $index $eval))
          ($last (lean:ask (LookupAt $fn $xs $j $laws))))
     (lean:go-on $first $last)))

; Greedily drop an initial segment whose length is a power of two.
; For a fixed table every aligned segment is handled just once.
(= (lean:lookup-at $fn $xs $j $laws)
   (let (Table $cons $a $list $zero $_succ $add) $laws
     (if (== $j 0)
         (let* (((CellOf $c $head $tail) (lean:table-cons $xs)) (true (lean:identical $c $cons))
                ((Typed $_h $x) (lean:check $head $a)) ((Typed $_u $y) (lean:check $tail $list)))
           (Reduced $head $a (lean:specialize $zero ($x $y))))
         (let* (($d (integer:shift-left 1 (- (integer:bit-length $j) 1))) ($m (- $j $d))
                ((Jump $ys $law) (lean:ask (JumpBy $fn $xs $d $laws)))
                ((Typed $_t $i) (lean:infer (NatValue $m)))
                ($move (lean:specialize $law ($i)))
                ((Typed $_s $f) (lean:head (lean:infer (App $fn $xs))))
                ($sum (lean:save ("NatOp" "add" ($m $d)) ($add)))
                ($start (lean:save ("App") ($f (lean:save ("Symm") ($sum)))))
                ($prefix (lean:save ("Trans") ($start $move)))
                ((Reduced $v $_a $q) (lean:ask (LookupAt $fn $ys $m $laws))))
           (Reduced $v $a (lean:save ("Trans") ($prefix $q)))))))

; At an open index k the line for distance d states
;     f xs (k + d) = f (drop d xs) k.
; Compose adjacent equal distances by specializing the first at k + d.
(= (lean:jump $fn $xs $d $laws)
   (let* (((Table $cons $a $list $_zero $succ $add) $laws)
          ($nat (lean:constant ("Nat") ())) ($k (lean:variable 0 $nat))
          ((Typed $_t $f) (lean:head (lean:infer (App $fn $xs)))))
     (if (== $d 1)
         (let* (((CellOf $c $head $tail) (lean:table-cons $xs)) (true (lean:identical $c $cons))
                ((Typed $_h $x) (lean:check $head $a)) ((Typed $_u $y) (lean:check $tail $list))
                ((Typed $_i $z) (lean:infer $k))
                ($one (lean:ask (Stair $add 1))) ($offset (lean:save ("App") ($f $one)))
                ($step (lean:specialize $succ ($x $y $z))) ($p (lean:save ("Trans") ($offset $step))))
           (Jump $tail (Under ($k) $p)))
         (let* (($m (integer:shift-right $d 1))
                ((Jump $ys $first) (lean:ask (JumpBy $fn $xs $m $laws)))
                ((Jump $zs $second) (lean:ask (JumpBy $fn $ys $m $laws)))
                ((Under $_vars $q) $second)
                ((Doubled $split $index) (lean:ask (Double $add $m)))
                ($offset (lean:save ("App") ($f $split)))
                ($step (lean:specialize $first ($index))) ($p (lean:save ("Trans") ($step $q))))
           (Jump $zs (Under ($k) (lean:save ("Trans") ($offset $p))))))))

; Derive k + 2d = (k + d) + d once per distance, with k a fresh
; natural number. Neither addition nor table selection is trusted.
(= (lean:double $add $d)
   (let* (($k (lean:variable 0 (lean:constant ("Nat") ())))
          ($term (App (App (lean:constant ("Nat" "add") ()) $k) (NatValue $d)))
          ((Typed $_t $index) (lean:infer $term))
          ($whole (lean:ask (Stair $add (+ $d $d))))
          ($part (lean:ask (Stair $add $d)))
          ($outer (lean:specialize (Under ($k) $part) ($index)))
          ((Typed $_s $succ) (lean:infer (lean:constant ("Nat" "succ") ())))
          ($inner (lean:under-successors $succ $d $part))
          ($back (lean:save ("Symm") ((lean:save ("Trans") ($outer $inner))))))
     (Doubled (lean:save ("Trans") ($whole $back)) $index)))

(= (lean:under-successors $succ $d $p)
   (if (== $d 0) $p
       (let* (($_work (lean:charge 1)) ($q (lean:save ("App") ($succ $p))))
         (lean:under-successors $succ (- $d 1) $q))))

; The equation k + d = succ^d k at k, with the right side shared.
(= (lean:stair $add $d)
   (let* (((Step $_rule $laws) (lean:get &lean:steps $add))
          ($k (lean:variable 0 (lean:constant ("Nat") ())))
          ((Reduced $_w $_t $p) (lean:peel-offset $laws $k $d 1)))
     (if (== $d 0) $p
         (let* (($q (lean:ask (Stair $add (- $d 1))))
                ((Typed $_s $succ) (lean:infer (lean:constant ("Nat" "succ") ())))
                ($next (lean:save ("App") ($succ $q))))
           (lean:save ("Trans") ($p $next))))))

(= (lean:definition-call $f $type $args)
   (case $args
     ((($x $y) (lean:binary $f $type $x $y))
      ($_ (lean:applied (lean:reduce $f) $args)))))

; A bound variable becomes an argument to the function, in the same
; way that the variable of a product receives its argument.
(= (lean:abstract $x $body)
   (let* (((Local $n $_step) $x) ($a (lean:type-of $x)))
     (lean:product $n (Lam $a (|-> ($v) (lean:replace $n ($v) $body))))))

; A finite decision built from two decisions. The first is that for
; the shorter interval, the second is for its last point. Expose one
; layer at fresh variables and abstract the two decisions it consumes.
(= (lean:ball-step $c)
   (let* (($nat (lean:constant ("Nat") ())) ($k (lean:variable 0 $nat))
          ($n (App (lean:constant ("Nat" "succ") ()) $k))
          ((Typed (Pi $a $b) $_formed) (lean:head (lean:infer (App $c $n))))
          ($p (lean:variable 1 $a))
          ((Pi $u $_v) (lean:force ($b $p))) ($d (lean:variable 2 $u))
          ($e (lean:apps $c ($n $p $d)))
          ((Choice $f $args) (lean:ball-match $e $k $p 20))
          ($prev (index-atom $args 3)) ($right (index-atom $args 5))
          ((Spine $_f $_head $tail) (lean:spine $prev ())) (($pr $dr) $tail)
          ($short (lean:apps $c ($k $pr $dr)))
          ((Lam $dom $body) (lean:force $right)) ($x (lean:variable 5 $dom))
          ((Spine $h $_choice $inner) (lean:spine ($body $x) ()))
          ($last (index-atom $inner 3)) (true (<= (lean:support $last) 3))
          ((Typed $s $ps) (lean:infer $short)) ((Typed $t $pt) (lean:infer $last))
          ((App $_dec $sp) (lean:force $s)) ((App $_dec2 $tp) (lean:force $t))
          ($v (lean:variable 3 $s)) ($w (lean:variable 4 $t))
          ($rhs (lean:abstract $x (lean:with-branch $h $inner $w (index-atom $inner 5))))
          ($case (lean:with-branch $f $args $v $rhs))
          ($g (lean:abstract $v (lean:abstract $w (Proj ("Decidable") 0 $case))))
          ((Typed $_gtype $pg) (lean:infer $g))
          ($lhs (Proj ("Decidable") 0 $e)) ($rhs0 (App (App $g $short) $last))
          ((Typed $_ty $step) (lean:compare $lhs $rhs0))
          ($yes (lean:constant ("Bool" "true") ())) ($r (lean:constant ("Bool" "Reflects") ()))
          ($first (lean:variable 3 (App (App $r $yes) $sp)))
          ($second (lean:variable 4 (App (App $r $yes) $tp)))
          ($intro (lean:constant ("Decidable" "intro") ()))
          ($short-yes (lean:apps $intro ($sp $yes $first)))
          ($last-yes (lean:apps $intro ($tp $yes $second)))
          ((Typed $_out $success) (lean:compare (App (App $g $short-yes) $last-yes) $yes))
          ((Typed (Pi $pa $pb) $_c1) (lean:head (lean:infer (App $c $k))))
          ((Typed $_up $i) (lean:check $pr $pa))
          ((Pi $da $_db) (lean:force ($pb $pr)))
          ((Typed $_ud $j) (lean:check $dr $da))
          ((Typed $_sp $isp) (lean:check $sp (Sort (lean:zero))))
          ((Typed $_tp $itp) (lean:check $tp (Sort (lean:zero)))))
     (BallStep ($d $p $k) $step $pg ($second $first $d $p $k) $success
               $pr $dr $i $j $last $ps $pt $isp $itp)))

(= (lean:ball-match $e $k $p $fuel)
   (let (Spine $f $_head $args) (lean:spine $e ())
     (case $args
       ((($k $p $_m $_d $_l $_r) (Choice $f $args))
        ($_ (let* ((true (> $fuel 0)) ((Reduced $w $_t2 $_p) (lean:reduce $e)))
              (lean:ball-match $w $k $p (- $fuel 1))))))))

(= (lean:with-branch $f ($n $p $m $_d $left $_right) $v $r)
   (lean:apps $f ($n $p $m $v $left $r)))

(= (lean:ball-base $c)
   (let* (($n (lean:constant ("Nat" "zero") ()))
          ((Typed (Pi $a $b) $_formed) (lean:head (lean:infer (App $c $n))))
          ($p (lean:variable 0 $a))
          ((Pi $u $_v) (lean:force ($b $p))) ($d (lean:variable 1 $u))
          ($e (lean:apps $c ($n $p $d))) ($yes (lean:constant ("Bool" "true") ()))
          ((Typed $_t $q) (lean:compare (Proj ("Decidable") 0 $e) $yes)))
     (Under ($d $p) $q)))

(= (lean:decision-rules)
   (let* (($p (lean:variable 0 (Sort (lean:zero))))
          ($d (lean:variable 1 (App (lean:constant ("Decidable") ()) $p)))
          ((Reduced $_w $_t $eta) (lean:expand $d))
          ((Typed $_s $reflects) (lean:infer (Proj ("Decidable") 1 $d)))
          ((Typed $_u $intro) (lean:infer (lean:constant ("Decidable" "intro") ())))
          ((Typed $_v $form) (lean:infer (lean:constant ("Bool" "Reflects") ()))))
     (DecisionRules ($d $p) $eta $reflects $intro $form)))

; Obtain a typing of the right side of the specialized beta.
(= (lean:subtype $vars $p $inputs)
   (let* (($q (lean:save ("Betas") (cons-atom (Under $vars $p) $inputs)))
          ($back (lean:save ("Symm") ($q))))
     (lean:save ("Trans") ($back $q))))

; A proof that the Boolean field is true suffices. Apply the
; constructor to that equality and the second projection, then
; transport the reflection proof along the same Boolean equality.
(= (lean:dec-yes (DecisionRules $vars $eta $reflects $intro $form) $p $d $eq)
   (let* (($open (lean:specialize (Under $vars $eta) ($p $d)))
          ($proof (lean:subtype $vars $reflects ($p $d)))
          ($replace (lean:apply-law $intro ($p $eq $proof)))
          ($result (lean:save ("Trans") ($open $replace)))
          ($cast (lean:apply-law $form ($eq $p))))
     (Positive $result (lean:save ("Conv") ($cast $proof)))))

; Only propose an interval for a function taking a natural number
; and two functions of a natural number. Its equations decide whether
; it really is such a fold.
(= (lean:interval-call $s)
   (let* (((Spine $c (Global $_name $_ls $t (Definition $_h $_body)) $args) (lean:spine $s ()))
          (($n $p $d) $args) ($nat (lean:constant ("Nat") ()))
          ((Pi $nat $_a) (lean:force $t))
          ((Lam $nat $_b) (lean:force $p)) ((Lam $nat $_z) (lean:force $d)))
     (Call $c $n $p $d)))

(= (lean:project $tn $i $s)
   (if (and (== $tn ("Decidable")) (== $i 0))
       (if (== (lean:support $s) 0)
           (case (collapse (lean:interval-call $s))
             ((((Call $c $n $p $d))
               (case (lean:try (Interval $c $n $p $d))
                 (((Some $answer) $answer)
                  (None (lean:project-direct $tn $i $s)))))
              ($_ (lean:project-direct $tn $i $s))))
           (lean:project-direct $tn $i $s))
       (lean:project-direct $tn $i $s)))

; Make the bound explicit in constructors for a short interval.
; This lets each premise use the predecessor in the previous one.
; Large intervals and unsuccessful proposals use ordinary reduction.
(= (lean:interval $c $n $p $d)
   (let* (($eval (lean:ask (Evaluate $n))) ((Reduced (NatValue $size) $nat $_lit) $eval)
          (true (<= $size 128)) ((Some $rules) (lean:attempt 8192 (IntervalRules $c)))
          ($unary (lean:ask (Unary $size))) ((UnaryForm $m $_typed $to $_tail) $unary)
          ($change (lean:go-on $eval (Reduced $m $nat $to)))
          ((Reduced $_e $t $proof) (lean:applied (lean:change-argument $c $n $change) ($p $d)))
          ($s (lean:apps $c ($n $p $d)))
          ((Typed $bool $start) (lean:field-eq ("Decidable") 0 $s (Typed $t $proof)))
          ((Typed (Pi $a $b) $_formed) (lean:head (lean:infer (App $c $m))))
          ((Typed $_ps $i) (lean:check $p $a))
          ((Pi $u $_v) (lean:force ($b $p))) ((Typed $_ds $j) (lean:check $d $u))
          ($points (lean:ask (IntervalPlan $c $size)))
          ($program (lean:attempt 3072 (IndexProgram $d)))
          ($q (lean:in-interval $rules $unary (OverInterval $d ($i $j) $program) $points $i $j)))
     (Reduced (lean:constant ("Bool" "true") ()) $bool (lean:save ("Trans") ($start $q)))))

(= (lean:unary $size)
   (let (Reduced $e $_t $p) (lean:expand-number $size)
     (if (== $size 0)
         (let (Typed $_a $j) (lean:infer $e) (UnaryForm $e $j $p ()))
         (let* (($prev (lean:ask (Unary (- $size 1)))) ((UnaryForm $v $i $q $_tail) $prev)
                ($succ (lean:constant ("Nat" "succ") ())) ((Typed $_s $f) (lean:infer $succ))
                ($next (lean:save ("App") ($f $q))) ($typed (lean:save ("App") ($f $i))))
           (UnaryForm (App $succ $v) $typed (lean:save ("Trans") ($p $next)) $prev)))))

(= (lean:interval-rules $c)
   (IntervalRules (lean:ball-step $c) (lean:ball-base $c) (lean:decision-rules)))

; At each point specialize the two proved equations, transporting
; the value of the previous decision and the value at this index.
(= (lean:in-interval $rules $unary $run $points $i $j)
   (let* (($_work (lean:charge 1)) ((IntervalRules $step $base $eta) $rules)
          ((UnaryForm $_m $_typed $_proof $prev) $unary))
     (if (== $prev ()) (lean:specialize $base ($i $j))
         (let* (((UnaryForm $_k $index $_eq $_rest) $prev) (($point $more) (decons-atom $points)) ($inputs ($index $i $j))
                ((BallStep $vars $open $g $xs $success $pr $dr $ip $id $last $ps $pt $isp $itp) $step)
                ($pp (lean:subtype $vars $ip $inputs)) ($dd (lean:subtype $vars $id $inputs))
                ($short (lean:in-interval $rules $prev $run $more $pp $dd))
                ($end (lean:at-point $run $point))
                ((Positive $u $h) (lean:dec-yes $eta (lean:subtype $vars $isp $inputs)
                                                 (lean:subtype $vars $ps $inputs) $short))
                ((Positive $v $r) (lean:dec-yes $eta (lean:subtype $vars $itp $inputs)
                                                 (lean:subtype $vars $pt $inputs) $end))
                ($fn (lean:subtype $vars $g $inputs)) ($across (lean:apply-law $fn ($u $v)))
                ($from (lean:specialize (Under $vars $open) $inputs))
                ($to (lean:specialize (Under $xs $success) (append $inputs ($h $r))))
                ($right (lean:save ("Trans") ($across $to))))
           (lean:save ("Trans") ($from $right))))))

; The same interval can be traversed for many predicates. At two
; arbitrary functions P and D, derive each use of the restricted
; decision function from the corresponding use of D. The indices
; and their proofs are closed. The two functions are the only inputs.
(= (lean:interval-plan $c $size)
   (let* (($unary (lean:ask (Unary $size))) ((UnaryForm $n $_i $_j $_tail) $unary)
          ((Typed (Pi $a $b) $_formed) (lean:head (lean:infer (App $c $n))))
          ($p (lean:variable 0 $a)) ((Pi $u $_v) (lean:force ($b $p))) ($d (lean:variable 1 $u))
          ((IntervalRules $step $_base $_eta) (lean:ask (IntervalRules $c)))
          ((BallStep $_vars $_open $_g $_xs $_ok $pr $dr $_ip $_id $last $_ps $_pt $_isp $_itp) $step))
     (lean:plan-for $unary $p $d $pr $dr $last $d ($d $p))))

(= (lean:plan-for (UnaryForm $_m $_typed $_proof $prev) $p $d $pr $dr $last $origin $vars)
   (if (== $prev ()) ()
       (let* (((UnaryForm $k $_index $_eq $_rest) $prev) ($images ($k $p $d))
              ($arg (lean:replace 0 $images $last)) ($point (lean:at-origin $arg $origin $vars))
              ($next-p (lean:replace 0 $images $pr)) ($next-d (lean:replace 0 $images $dr))
              ($more (lean:plan-for $prev $next-p $next-d $pr $dr $last $origin $vars)))
         (cons-atom $point $more))))

(= (lean:at-origin $e $origin $vars)
   (case (lean:spine $e ())
     (((Spine $_f $origin $args)
       (let* ((2 (size-atom $args)) (0 (lean:supports $args))) (Point $args Direct)))
      ($_ (let* (((Reduced $w $t $p) (lean:ask (Whnf $e)))
                 ((Spine $_head $origin $xs) (lean:spine $w ()))
                 (2 (size-atom $xs)) (0 (lean:supports $xs))
                 ((Typed $_bool $q) (lean:field-eq ("Decidable") 0 $e (Typed $t $p))))
            (Point $xs (Under $vars $q)))))))

(= (lean:at-point (OverInterval $d $inputs $program) (Point $args $law))
   (let $p (lean:point-proof $program $d $args)
     (if (== $law Direct) $p
         (let $q (lean:specialize $law $inputs)
           (lean:save ("Trans") ($q $p))))))

; A decision may look at a numeric expression of the current index.
; Expose it under the two binders of that decision. Each exposed node
; has an equality from the original form. Every instance still needs
; the argument typings, the licensed computations and table equations.
(= (lean:index-program $d)
   (let* (((Binders $xs $_e) (lean:open-binders $d 0 2 ())) (($h $k) $xs)
          ($term (Proj ("Decidable") 0 (App (App $d $k) $h)))
          ((Encoded $expression $p) (lean:ask (Encode (lean:constant ("Bool") ()) $term))))
     (IndexProgram $expression (Under $xs $p))))

(= (lean:encode $t $e)
   (let $nat (lean:constant ("Nat") ())
     (if (and (== $t $nat) (== (lean:support $e) 0))
         (let (Reduced (NatValue $m) $_u $p) (lean:ask (Evaluate $e))
           (Encoded (Absolute $m) $p))
         (let (Spine $f $head $args) (lean:spine $e ())
           (case $head
             (((Local $slot $step)
               (let* ((() $args) (true (== $t $nat)) (true (== (lean:type-of $head) $nat)))
                 (Encoded (if (== $slot 0) IndexValue (DigitSlot $slot)) $step)))
              ((Global ("Nat" "succ") () $_ty $_role)
               (let* ((1 (size-atom $args)) (true (== $t $nat))
                      ((Encoded $code $q) (lean:ask (Encode $nat (car-atom $args))))
                      ((Typed $_ft $fn) (lean:infer $f)))
                 (Encoded (RaisedDigit $fn $code) (lean:save ("App") ($fn $q)))))
              ((Global ("Nat" $name) () $_t (Definition $_h $_v))
               (if (lean:is-operation $name $args)
                   (lean:encode-op $f $name $args $t $nat)
                   (lean:encode-next $t $e)))
              ((Global ("List" "getD") $_ls $_type (Definition $_l $_body))
               (case (collapse (lean:encode-default $f $args $t $nat))
                 ((($result) $result)
                  (() (lean:encode-next $t $e)))))
              ((Global $_c $_ls $_type (Definition $_l $_body))
               (case (collapse (lean:lookup-shape $f $args))
                 ((($r) (lean:encode-lookup $r $t $nat))
                  ($_ (lean:encode-next $t $e)))))
              ((Proj ("Decidable") 0 $s)
               (let () (collapse (lean:interval-call $s)) (lean:encode-next $t $e)))
              ($_ (lean:encode-next $t $e))))))))

(= (lean:encode-next $t $e)
   (let* (((Reduced $w $s $p) (lean:reduce $e))
          ((Encoded $expression $q) (lean:ask (Encode $t $w)))
          ((Typed $_t $r) (lean:fit (Typed $s $p) $t)))
     (Encoded $expression (lean:save ("Trans") ($r $q)))))

(= (lean:encode-op $f $name ($x $y) $t $nat)
   (let* (((Operation $op 2 $_first $kind) (lean:operation $name))
          ((Some (Licensed $family $_names)) (lean:try (Family $kind)))
          ((Typed (Pi $a $b) $i) (lean:head (lean:infer $f))) (true (lean:identical $a $nat))
          ((Pi $u $v) (lean:force ($b $x))) (true (lean:identical $u $nat))
          (true (lean:identical ($v $y) $t))
          ((Encoded $left $p) (lean:ask (Encode $nat $x)))
          ((Encoded $right $q) (lean:ask (Encode $nat $y))))
     (Encoded (Arithmetic $op $family $i $left $right) (lean:apply-law $i ($p $q)))))

(= (lean:encode-lookup (Request $fn $xs $index $cons) $t $nat)
   (let* ((true (== $t $nat)) ((Some $laws) (lean:try (LookupLaws $fn $cons)))
          ((Table $_c $a $_list $_zero $_succ $_add) $laws) (true (lean:identical $a $nat))
          ((Encoded $expr $p) (lean:ask (Encode $nat $index)))
          ((Typed $_type $f) (lean:head (lean:infer (App $fn $xs)))))
     (Encoded (Selection $fn $xs $laws $f $expr) (lean:save ("App") ($f $p)))))

; When the list is computed, its first constructor may itself
; require a long reduction. Keep the closed table and default in
; the program. Only the index varies. The name proposes this
; shape, but supplies no rule for the value at any index.
(= (lean:encode-default $f ($a $xs $index $default) $t $nat)
   (let* ((true (== $t $nat)) (0 (lean:supports ($f $a $xs $default)))
          ((Encoded $expr $p) (lean:ask (Encode $nat $index)))
          ($table (App (App $f $a) $xs))
          ((Typed (Pi $u $b) $i) (lean:head (lean:infer $table)))
          (true (lean:identical $u $nat))
          ((Pi $v $w) (lean:force ($b $index)))
          (true (lean:identical $v $nat)) (true (lean:identical ($w $default) $nat))
          ((Typed $_t $j) (lean:check $default $v)))
     (Encoded (AtIndex $table $i $default $j $expr) (lean:apply-law $i ($p $j)))))

(= (lean:execute-index $input $code)
   (let $_work (lean:charge 1)
     (case $code
       ((IndexValue (lean:ask (Evaluate $input)))
        ((RaisedDigit $f $x)
         (let* (((Reduced (NatValue $k) $_nt $g) (lean:execute-index $input $x))
                ((Reduced $out $type $step) (lean:fold-number (+ $k 1)))
                ($from (lean:save ("App") ($f $g))))
           (Reduced $out $type (lean:save ("Trans") ($from $step)))))
        ((Absolute $m)
         (let (Typed $nt $pt) (lean:infer (NatValue $m)) (Reduced (NatValue $m) $nt $pt)))
        ((Arithmetic $op $family $i $left $right)
         (let* (((Reduced (NatValue $m) $_a $p) (lean:execute-index $input $left))
                ((Reduced (NatValue $n) $_b $q) (lean:execute-index $input $right))
                ((Computed $value $t) (lean:value $op ($m $n)))
                ($app (lean:apply-law $i ($p $q))) ($r (lean:save ("NatOp" $op ($m $n)) ($family))))
           (Reduced $value $t (lean:save ("Trans") ($app $r)))))
        ; Congruence takes the original application to the one at
        ; the numeral. The ordinary evaluator proves this closed
        ; call once for all occurrences of the same index.
        ((AtIndex $table $i $default $j $expr)
         (let* (((Reduced (NatValue $k) $t $p) (lean:execute-index $input $expr))
                ($call (App (App $table (NatValue $k)) $default))
                ($result (lean:ask (Evaluate $call)))
                ((Reduced (NatValue $_n) $_type $_q) $result)
                ($step (lean:apply-law $i ($p $j))))
           (lean:go-on (Reduced $call $t $step) $result)))
        ((Selection $fn $xs $laws $f $expr)
         (let* (((Reduced (NatValue $j) $_t $k) (lean:execute-index $input $expr))
                ($element (lean:ask (LookupAt $fn $xs $j $laws)))
                ((Reduced $w $_s $_eq) $element)
                ((Reduced $v $u $h) (lean:go-on $element (lean:ask (Evaluate $w))))
                ($select (lean:save ("App") ($f $k))))
           (Reduced $v $u (lean:save ("Trans") ($select $h)))))))))

(= (lean:point-proof $program $d $args)
   (case $program
     (((Some (IndexProgram $expr $law))
       (let* (((Along $_term $inputs) (lean:along $d $args))
              ((Reduced $value $_t $p) (lean:execute-index (car-atom $args) $expr))
              (true (lean:identical $value (lean:constant ("Bool" "true") ())))
              ($start (lean:specialize $law $inputs)))
         (lean:save ("Trans") ($start $p))))
      ($_ (let* (($e (lean:apps $d $args))
                 ((Typed $_bool $q) (lean:compare (Proj ("Decidable") 0 $e)
                                                   (lean:constant ("Bool" "true") ()))))
            $q)))))
; Closed data. A value is the line typing a constructor at other
; values, or a numeral. A result also gives the equation to that line.
; Instructions are obtained by reducing the actual function at fresh
; variables. Branches are opened at the constructor that is requested.
(= (lean:convert $a $b)
   (if (get-state &lean:observing)
       (lean:compare-direct $a $b)
       (let $yes (lean:constant ("Bool" "true") ())
         (if (== $a $yes)
             (lean:backwards (lean:observe $b $a))
             (if (== $b $yes)
                 (lean:observe $a $b)
                 (lean:compare-direct $a $b))))))

; Consider a closed, monomorphic call yielding Bool whose last argument
; is an algebraic datum. Recognition never licenses a computation.
(= (lean:data-target $e)
   (let* ((0 (lean:support $e))
          ((Spine $_f (Global $_name () $t (Definition $_h $_body)) $args) (lean:spine $e ()))
          ($count (size-atom $args)) (true (> $count 1))
          ((Split $front $tail) (lean:split (- $count 1) $args))
          ((Pi $a $b) (lean:force (lean:at $t $front))) ($data (lean:data-type $a))
          ((Global $_c () $_s (FamilyOf $ctors)) (lean:force $data))
          (true (> (size-atom $ctors) 1))
          ($bool (lean:constant ("Bool") ())) (true (== ($b (car-atom $tail)) $bool)))
      $bool))

(= (lean:observe $e $v)
   (case (collapse (lean:data-target $e))
     ((($t) (let* (($_start (change-state! &lean:observing true))
                   ($answer (collapse (lean:observation $e $v $t)))
                   ($_done (change-state! &lean:observing false)))
             (case $answer
               ((($found) $found)
                (() (lean:compare-direct $e $v))))))
      (() (lean:compare-direct $e $v)))))

(= (lean:observation $e $v $t)
   (let* (((DataResult $value $p) (lean:ask (DataRoot $e $t)))
          ((Typed $_t $goal) (lean:infer $v))
          (true (== $value $goal)))
     (Typed $t $p)))

; Only closed data families with fixed argument types are candidates.
(= (lean:data-type $t)
   (let 0 (lean:support $t)
     (case (lean:force $t)
       (((Global $name () $sort (FamilyOf $_ctors))
         (let* (((Sort $u) (lean:force $sort)) (true (lean:positive $u)))
           (lean:constant $name ())))
        ((Global $_c () $_s (Definition $_h $value)) (lean:data-type $value))))))

(= (lean:make &lean:signatures $f)
   (case (collapse (lean:data-signature $f))
     ((($sig) $sig)
      (() Other))))

(= (lean:data-signature $f)
   (let* (((Global $_name () $t $_role) (lean:force $f))
          ((Arguments $domains $source $result) (lean:data-domains $t 0))
          ((Typed $_type $p) (lean:infer $f)))
     (DataSignature $domains $source $result $p)))

(= (lean:data-domains $t $n)
   (let 0 (lean:support $t)
     (case (lean:force $t)
       (((Pi $a $b)
         (let* (($base (lean:data-type $a))
                ((Arguments $ds $source $result) (lean:data-domains ($b (Local $n ())) (+ $n 1))))
           (Arguments (cons-atom (AsType $a $base) $ds) $source $result)))
        ($_ (Arguments () $t (lean:data-type $t)))))))

(= (lean:data-vars $domains $n)
   (if (== $domains ()) ()
       (let* ((($entry $more) (decons-atom $domains)) ((AsType $_source $t) $entry)
              ($x (lean:variable $n $t)) ($rest (lean:data-vars $more (+ $n 1))))
         (cons-atom $x $rest))))

; A plan begins with an equation at its variables. No code or branch
; performs a replacement while computing a value.
(= (lean:data-plan $e $vars $t $entry $prefix)
   (let (Spine $f $head $args) (lean:spine $e ())
     (case $head
       (((Local $n $_p) (let () $args (Plan $prefix (ReadValue $n))))
        ((NatValue $k) (let () $args (Plan $prefix (ReadNumber $k))))
        ((Global $name () $_type (ConstructorOf $_family 0 $_n))
         (let (DataSignature $domains $_src $t $p) (lean:the &lean:signatures $f)
           (Plan $prefix (BuildData $f $p $domains $args))))
        ((Global ("Nat" $op) () $_nt (Definition $_h $_val))
         (if (lean:is-operation $op $args)
             (let* (((Operation $label 2 $_first $kind) (lean:operation $op))
                    ((Some (Licensed $family $_roles)) (lean:try (Family $kind)))
                    ((DataSignature $types $_stype $t $step) (lean:the &lean:signatures $f)))
               (Plan $prefix (Calculate $label $family $step $types $args)))
             (lean:data-further $e $vars $t $prefix)))
        ((Global $_c () $_ft (Definition $_height $_value))
         (case (if (== $entry Begin) Other (lean:the &lean:signatures $f))
           (((DataSignature $as $source $t $g)
             (if (== (size-atom $args) (size-atom $as))
                 (Plan $prefix (CallData $f $g $as $source $args))
                 (lean:data-further $e $vars $t $prefix)))
            ($_ (lean:data-further $e $vars $t $prefix)))))
        ((Global $_poly $_levels $type (Definition $_height $_body))
         (case (collapse (lean:partial-observer $f $type $args $t))
           ((($cut) (Plan $prefix $cut))
            (() (lean:data-further $e $vars $t $prefix)))))
        ((Global $_rec $_ls $_rt (Recursor $n 0 $_form))
         (if (> (size-atom $args) $n)
             (lean:data-major $e $vars $t $prefix $f $args $n)
             (empty)))
        ((Proj ("Decidable") 0 $subject)
         (lean:data-projected $e $subject $vars $t $prefix))
        ((Proj $_struct $_i $s)
         (case (lean:force $s)
           (((Local $j $_v) (lean:data-switch $e $vars $t $prefix $j))
            ($_ (case (collapse (lean:data-accumulator $f $args $vars $t))
                  ((($cut) (Plan $prefix $cut))
                   (() (lean:data-further $e $vars $t $prefix))))))))
        ($_ (lean:data-further $e $vars $t $prefix))))))

(= (lean:data-further $e $vars $t $prefix)
   (if (== (lean:motion $e) Stuck)
       (let $j (lean:blocked $e) (lean:data-switch $e $vars $t $prefix $j))
       (let* (((Reduced $w $s $p) (lean:reduce $e))
              ((Typed $_t $q) (lean:fit (Typed $s $p) $t))
              ($next (if (== $prefix Start) $q (lean:save ("Trans") ($prefix $q)))))
         (lean:data-plan $w $vars $t Continue $next))))

(= (lean:blocked $e)
   (let (Spine $_f $head $args) (lean:spine $e ())
     (case $head
       (((Local $i $_p) $i)
        ((Proj $_s $_n $x) (lean:blocked $x))
        ((Global $_r $_ls $_t (Recursor $n $i $_form))
         (lean:blocked (index-atom $args (+ $n $i))))))))

(= (lean:data-switch $e $vars $t $prefix $i)
   (let* (($x (index-atom $vars $i)) ($a (lean:type-of $x))
          ($lift (if (== $a (lean:constant ("Nat") ()))
                     (let (Typed $_t $p) (lean:check $e $t) $p) None)))
     (Plan $prefix (Inspect $e $i $lift))))

(= (lean:data-major $e $vars $t $prefix $f $args $n)
   (let* (((Split $fixed $tail) (lean:split $n $args)) (($major $extra) (decons-atom $tail))
          ((Spine $_g $head $_fields) (lean:spine $major ())))
     (case $head
       (((Local $i $_p) (lean:data-switch $e $vars $t $prefix $i))
        ((Global $_ctor $_ls $_ct (ConstructorOf $_family $_np $_nf))
         (lean:data-further $e $vars $t $prefix))
        ($_ (if (== (lean:support $major) 0) (lean:data-further $e $vars $t $prefix)
                (case (collapse (lean:for-major $f $fixed $extra $major $vars $t))
                  ((($cut) (Plan $prefix $cut))
                   (() (lean:data-further $e $vars $t $prefix))))))))))

(= (lean:for-major $f $fixed $extra $major $vars $t)
   (let* (((Typed $type $_p) (lean:infer $major)) ($a (lean:data-type $type))
          ($n (size-atom $vars)) ($x (lean:variable $n $a)) ($more (append $vars ($x)))
          ($context (lean:apps (App (lean:apps $f $fixed) $x) $extra))
          ((Typed $_s $p) (lean:check $context $t)))
     (AtMajor $major $a $context $more $p)))

(= (lean:data-body $f)
   (let* (((DataSignature $types $_src $t $_p) (lean:the &lean:signatures $f))
          ($vars (lean:data-vars $types 0)) ($e (lean:apps $f $vars))
          ($plan (lean:data-plan $e $vars $t Begin Start)))
     (BodyData $vars $t (lean:at-function $f $vars $t $plan))))

; Below a constructor test, expose the fields at fresh variables.
(= (lean:data-case $e $vars $t $i $ctor)
   (let* (((DataSignature $domains $_src $_result $_p) (lean:the &lean:signatures $ctor))
          ($fields (lean:data-vars $domains (size-atom $vars))) ($call (lean:apps $ctor $fields))
          ((Split $left $tail) (lean:split $i $vars)) ($rest (cdr-atom $tail))
          ($images (append $left (cons-atom $call $rest))) ($next (lean:replace 0 $images $e))
          ($more (append $vars $fields)))
     (BodyData $more $t (lean:data-compact $next $more $t))))

; Specialization with an equation in place of one of the arguments.
(= (lean:under-call $vars $p $left $eq $right)
   (let* (($xs (reverse $vars)) ($typing (Under $xs $p))
          ($a (lean:save ("Betas") (cons-atom $typing $left)))
          ($b (lean:save ("Betas") (cons-atom $typing $right)))
          ($across (lean:apply-law (lean:abstract-law $xs $p) $eq))
          ($back (lean:save ("Symm") ($a))) ($step (lean:save ("Trans") ($across $b))))
     (lean:save ("Trans") ($back $step))))

(= (lean:at-data $prefix $vars $inputs $r)
   (if (== $prefix Start) $r
       (let* (((DataResult $v $q) $r)
              ($p (lean:use-prefix $prefix $vars $inputs)))
         (DataResult $v (if (== $q $v) $p (lean:save ("Trans") ($p $q)))))))

; A plan depends only on the open term. Reusing its answer also
; requires the same typed inputs, in order, and the same treatment
; of residual tails. A failed evaluation never fills the table.
(= (lean:data-enter $e $vars $inputs $t)
   (case (lean:force $e)
     (((Local $i $_step) (let $p (index-atom $inputs $i) (DataResult $p $p)))
      ($_ (if (== (lean:support $e) 0) (lean:ask (DataRoot $e $t))
              (lean:ask (DataAt $e $vars $inputs $t (get-state &lean:grouping))))))))

(= (lean:data-root $e $t)
   (let $plan (lean:ask (DataPlan $e () $t))
     (lean:data-run $plan () () $t)))

(= (lean:data-run-full $f $inputs)
   (let (BodyData $vars $t $plan) (lean:ask (DataBody $f))
     (if (== (size-atom $inputs) 2)
         (case (collapse (lean:head-inputs $f $inputs $plan $t))
           ((($r) $r)
            (() (lean:data-run $plan $vars $inputs $t))))
         (lean:data-run $plan $vars $inputs $t))))

(= (lean:data-finish (Plan $prefix $code) $vars $inputs $t)
   (let $r (lean:data-do $code $vars $inputs $t)
     (lean:at-data $prefix $vars $inputs $r)))

(= (lean:data-do $code $vars $inputs $t)
   (case $code
     (((ReadValue $i) (let $q (index-atom $inputs $i) (DataResult $q $q)))
      ((ViewAt $w $new $slots) (lean:data-enter $w $new (indices:select $inputs $slots) $t))
      ((ReadNumber $k) (let $p (lean:number-value $k) (DataResult $p $p)))
      ((BuildData $ctor $f $types $args)
       (let (Values $vs $ps $eqs) (lean:data-args $types $args $vars $inputs)
         (lean:build-data $ctor $f $vs $ps $eqs)))
      ((Calculate $op $family $f $types $args)
       (let* (((Values $vs $ps $eqs) (lean:data-args $types $args $vars $inputs))
              ((DataResult $v $p) (lean:operation-on-values $op $family $f $vs $t)))
         (if (== $ps $eqs) (DataResult $v $p)
             (let $from (lean:apply-law $f $eqs)
               (DataResult $v (lean:save ("Trans") ($from $p)))))))
      ((OnNumbers $fn $f $types $source $args)
       (lean:on-numbers $fn $f $types $source $args $vars $inputs $t))
      ((CallData $fn $f $types $source $args)
       (let* (((Values $vs $ps $eqs) (lean:data-args $types $args $vars $inputs))
              ((DataResult $v $p) (lean:ask (DataCall $fn $vs))))
         (if (== $ps $eqs) (DataResult $v $p)
             (let (Typed $_t $from) (lean:fit (Typed $source (lean:apply-law $f $eqs)) $t)
               (DataResult $v (lean:save ("Trans") ($from $p)))))))
      ((Inspect $e $i $lift) (lean:ask (ResolveData $e $i $lift $vars $inputs $t)))
      ((ByReflection $b $f $i $j $x $y $p $yes $no)
       (lean:reflect-data $b $f $i $j $x $y $p $yes $no $vars $inputs $t))
      ($_ (empty)))))

(= (lean:data-args $types $args $vars $inputs)
   (if (== $types ()) (let () $args (Values () () ()))
       (let* ((($dom $rest) (decons-atom $types)) ((AsType $a $t) $dom)
              (($arg $more) (decons-atom $args)) ((DataResult $v $q) (lean:data-enter $arg $vars $inputs $t))
              ($p (if (== $a $t) $v (let (Typed $_s $i) (lean:fit (Typed $t $v) $a) $i)))
              ($r (if (== $a $t) $q
                      (if (== $v $q) $p (let (Typed $_u $j) (lean:fit (Typed $t $q) $a) $j))))
              ((Values $vs $ps $rs) (lean:data-args $rest $more $vars $inputs)))
         (Values (cons-atom $v $vs) (cons-atom $p $ps) (cons-atom $r $rs)))))

(= (lean:number-value $n)
   (let* (((Typed $_t $p) (lean:infer (NatValue $n)))
          ($_register (collapse (lean:put &lean:values $p (LiteralData $n)))))
     $p))

(= (lean:build-data $ctor $f $vs $ps $eqs)
   (let $from (lean:apply-law $f $eqs)
     (case (lean:force $ctor)
       (((Global ("Nat" "zero") () $_tz $_rz)
         (let (Reduced $_w $_t $q) (lean:fold-number 0)
           (DataResult (lean:number-value 0) (lean:save ("Trans") ($from $q)))))
        ((Global ("Nat" "succ") () $_ts $_rs)
         (let* (($v (car-atom $vs)) ((LiteralData $n) (lean:get &lean:values $v))
                ($next (+ $n 1)) ((Reduced $_e $_a $p) (lean:fold-number $next)))
           (DataResult (lean:number-value $next) (lean:save ("Trans") ($from $p)))))
        ($_ (let* (($p (if (== $ps $eqs) $from (lean:apply-law $f $ps)))
                   ($_put (collapse (lean:put &lean:values $p (Constructed $ctor $vs)))))
              (DataResult $p $from)))))))

(= (lean:data-op $op $family $x $y)
   (let* (((Computed $v $_t) (lean:value $op ($x $y)))
          ($p (lean:save ("NatOp" $op ($x $y)) ($family))))
     (case $v
       (((NatValue $n) (DataResult (lean:number-value $n) $p))
        ($_ (let* (((Typed $_a $q) (lean:infer $v))
                   ($_save (collapse (lean:put &lean:values $q (Constructed $v ())))))
              (DataResult $q $p)))))))

(= (lean:data-inspect $e $i $lift $vars $inputs $t)
   (let $v (index-atom $inputs $i)
     (case (lean:get &lean:values $v)
       (((Constructed $ctor $fields)
         (lean:data-branch $e $i $vars $inputs $t $ctor $fields))
        ((LiteralData $k)
         (let* (((Reduced $w $_nt $proof) (lean:expand-number $k))
                ((Spine $c $_head $args) (lean:spine $w ()))
                ($fields (if (== $args ()) () ((lean:number-value (- $k 1)))))
                ((Typed $_u $f) (lean:infer $c)) ($as-term (lean:apply-law $f $fields))
                ((Split $left $tail) (lean:split $i $inputs)) ($rest (cdr-atom $tail))
                ($new (append $left (cons-atom $as-term $rest)))
                ($eq (append $left (cons-atom $proof $rest)))
                ($start (lean:under-call $vars $lift $inputs $eq $new))
                ((DataResult $value $q) (lean:data-branch $e $i $vars $inputs $t $c $fields)))
           (DataResult $value (lean:save ("Trans") ($start $q)))))))))

(= (lean:data-branch $e $i $vars $inputs $t $ctor $fields)
   (let (BodyData $more $_t $plan) (lean:ask (DataCase $e $vars $t $i $ctor))
     (lean:data-run $plan $more (append $inputs $fields) $t)))

; A recursive branch often reads just a tail or the next field.
; Reopen the variables of that expression at the first free positions.
; The inputs travel with those variables. Every context here consists
; of independent variables with closed types.
(= (lean:data-compact $e $vars $t)
   (if (== $vars ()) (lean:data-plan $e $vars $t Continue Start)
       (let $slots (lean:data-reads $e)
         (if (== (size-atom $slots) (size-atom $vars))
             (lean:data-plan $e $vars $t Continue Start)
             (let* (((Renamed $new $images) (lean:thin $vars $slots 0 0))
                    ($w (lean:replace 0 $images $e))
                    (true (<= (lean:support $w) (size-atom $new))))
               (Plan Start (ViewAt $w $new $slots)))))))

(= (lean:data-reads $e)
   (if (== (lean:support $e) 0) ()
       (case $e
         (((Local $i $_p) ($i))
          ((Delayed $_k $id) (lean:the &lean:uses $id))
          ((App $f $x) (lean:merge (lean:data-reads $f) (lean:data-reads $x)))
          ((Proj $_c $_i $s) (lean:data-reads $s))))))

(= (lean:make &lean:uses $id)
   (let (Of $_code $env) (lean:get &lean:readings $id)
     (lean:data-reads-all $env)))

(= (lean:data-reads-all $es)
   (if (== $es ()) ()
       (let ($e $more) (decons-atom $es)
         (lean:merge (lean:data-reads $e) (lean:data-reads-all $more)))))

(= (lean:thin $vars $slots $i $j)
   (if (== $slots ()) (Renamed () $vars)
       (let* ((($v $vs) (decons-atom $vars)) (($k $ks) (decons-atom $slots)))
         (if (== $i $k)
             (let* (($x (lean:variable $j (lean:type-of $v)))
                    ((Renamed $ys $xs) (lean:thin $vs $ks (+ $i 1) (+ $j 1))))
               (Renamed (cons-atom $x $ys) (cons-atom $x $xs)))
             (let (Renamed $keep $old) (lean:thin $vs $slots (+ $i 1) $j)
               (Renamed $keep (cons-atom $v $old)))))))

; If the constructor of an input is already known, specialize the
; open equation itself at that constructor and fresh fields. The next
; choice can continue this equation before any concrete substitution.
(= (lean:data-run $plan $vars $inputs $t)
   (case $plan
     (((Plan $prefix (AtMajor $major $a $ctx $more $p))
       (lean:data-at-major $prefix $major $a $ctx $more $p $vars $inputs $t))
      ((Plan $prefix (Inspect $e $i $lift))
       (case (lean:get &lean:values (index-atom $inputs $i))
         (((UnknownTail $x) (lean:residual $x $prefix $e $i $vars $inputs $t))
          ((Constructed $ctor $fields)
           (if (< (size-atom $vars) 8)
               (let* (((BodyData $more $_type $next) (lean:ask (ChoiceData $prefix $e $vars $t $i $ctor)))
                      ($keep (lean:except $inputs $i)))
                 (lean:data-run $next $more (append $keep $fields) $t))
               (lean:data-finish $plan $vars $inputs $t)))
          ($_ (lean:data-finish $plan $vars $inputs $t)))))
      ($_ (lean:data-finish $plan $vars $inputs $t)))))

(= (lean:except $xs $i)
   (let (Split $before $tail) (lean:split $i $xs)
     (append $before (cdr-atom $tail))))

(= (lean:renumber $vars $n)
   (if (== $vars ()) ()
       (let* ((($x $more) (decons-atom $vars)) ($y (lean:variable $n (lean:type-of $x)))
              ($rest (lean:renumber $more (+ $n 1))))
         (cons-atom $y $rest))))

(= (lean:data-choice $prefix $e $vars $t $i $ctor)
   (let* (((DataSignature $domains $_src $_result $_p) (lean:the &lean:signatures $ctor))
          ($keep (lean:renumber (lean:except $vars $i) 0))
          ($fields (lean:data-vars $domains (size-atom $keep))) ($call (lean:apps $ctor $fields))
          ((Split $left $right) (lean:split $i $keep))
          ($images (append $left (cons-atom $call $right))) ($next (lean:replace 0 $images $e))
          ($more (append $keep $fields))
          ($start (if (== $prefix Start) Start
                      (lean:specialize (Under (reverse $vars) $prefix)
                                       (lean:each lean:input-line $images)))))
     (BodyData $more $t (lean:data-plan $next $more $t Continue $start))))

(= (lean:input-line $x)
   (case $x (((Local $_n $p) $p) ($_ (let (Typed $_t $q) (lean:infer $x) $q)))))

; A binary observation of two similar values sometimes depends on
; only a few numeric tests. Retain the actual combining functions,
; abstract the Boolean tests and prove the resulting open equation.
(= (lean:decision-tree $f $a $b $t)
   (let* (($e (lean:apps $f ($a $b))) ($nat (lean:constant ("Nat") ()))
          ($x (lean:variable 0 $nat)) ($y (lean:variable 1 $nat))
          ((DecisionTerm $body $p $holes $tests $codes $_next) (lean:ask (DecisionTerm $e $t 0)))
          (false (== $holes ())) ($g (lean:wrap-tests $holes $body))
          ((Typed $_s $head) (lean:infer $g))
          ((Reduced $_w $type $beta) (lean:beta $g $tests))
          ((Typed $_u $q) (lean:fit (Typed $type $beta) $t))
          ($end (lean:save ("Symm") ($q))) ($law (lean:save ("Trans") ($p $end))))
     (OpenDecision (Under ($y $x) $law) $g $head $codes)))

(= (lean:wrap-tests $vars $body)
   (if (== $vars ()) $body
       (let ($x $more) (decons-atom $vars)
         (lean:abstract $x (lean:wrap-tests $more $body)))))

(= (lean:extract $e $t $n)
   (let (Spine $f $head $args) (lean:spine $e ())
     (case $head
       (((Global $ctor () $_u (ConstructorOf $_family 0 0))
         (let* ((() $args) ($c (lean:constant $ctor ())) ((Typed $_s $p) (lean:check $c $t)))
           (DecisionTerm $c $p () () () $n)))
        ((Global $_c $_ls $_v (Definition $_h $_val))
         (case $args
           ((($type $b $l $r)
             (if (lean:identical $type $t)
                 (lean:extract-test $f $type $b $l $r $e $t $n)
                 (lean:extract-next $e $t $n)))
            (($left $right)
             (case (lean:the &lean:signatures $f)
               (((DataSignature $ds $t $t $i)
                 (if (== $ds ((AsType $t $t) (AsType $t $t)))
                     (lean:extract-two $f $i $left $right $t $n)
                     (lean:extract-next $e $t $n)))
                ($_ (lean:extract-next $e $t $n)))))
            ($_ (lean:extract-next $e $t $n)))))
        ($_ (lean:extract-next $e $t $n))))))

(= (lean:extract-next $e $t $n)
   (let* (((Reduced $w $s $p) (lean:reduce $e))
          ((Typed $_u $q) (lean:fit (Typed $s $p) $t))
          ((DecisionTerm $body $r $holes $tests $codes $last) (lean:ask (DecisionTerm $w $t $n))))
     (DecisionTerm $body (lean:save ("Trans") ($q $r)) $holes $tests $codes $last)))

(= (lean:extract-two $f $i $l $r $t $n)
   (let* (((DecisionTerm $left $p $xs $qs $cs $m) (lean:ask (DecisionTerm $l $t $n)))
          ((DecisionTerm $right $q $ys $rs $ds $k) (lean:ask (DecisionTerm $r $t $m)))
          ($term (lean:apps $f ($left $right))) ($proof (lean:apply-law $i ($p $q))))
     (DecisionTerm $term $proof (append $xs $ys) (append $qs $rs) (append $cs $ds) $k)))

(= (lean:extract-test $f $type $b $l $r $e $t $n)
   (case (lean:attempt 600 (FixedTest $b))
     (((Some $_fixed) (lean:extract-next $e $t $n))
      ($_ (let* ((true (< $n 6)) ($bool (lean:constant ("Bool") ()))
                 ((Typed (Pi $a $u) $i) (lean:head (lean:infer $f)))
                 ((Typed $_a $j) (lean:check $type $a))
                 ((Pi $bool $v) (lean:force ($u $type)))
                 ((Pi $t $w) (lean:force ($v $b)))
                 ((Pi $t $z) (lean:force ($w $l))) (true (lean:identical ($z $r) $t))
                 ((Encoded $code $p) (lean:ask (Encode $bool $b)))
                 ($test (lean:expression $code))
                 ($hole (lean:variable $n $bool))
                 ($fn (lean:apps $f ($type $hole))) ($proof (lean:apply-law $i ($j $p)))
                 ((DecisionTerm $body $q $xs $tests $codes $k)
                  (lean:extract-two $fn $proof $l $r $t (+ $n 1))))
            (DecisionTerm $body $q (cons-atom $hole $xs) (cons-atom $test $tests)
                          (cons-atom $code $codes) $k))))))

(= (lean:fixed-test $e)
   (let* (((Reduced $w $_s $_p) (lean:ask (Whnf $e)))
          ((Global $_name () $_t (ConstructorOf $family 0 0)) (lean:force $w)) (true (== $family ("Bool"))))
     true))

(= (lean:expression $code)
   (case $code
     ((IndexValue (lean:variable 0 (lean:constant ("Nat") ())))
      ((DigitSlot $k) (lean:variable $k (lean:constant ("Nat") ())))
      ((Absolute $m) (NatValue $m))
      ((RaisedDigit $_step $x) (App (lean:constant ("Nat" "succ") ()) (lean:expression $x)))
      ((Arithmetic $_op $_fam $i $l $r)
       (let* (((Step $rule ()) (lean:get &lean:steps $i)) (true (== (car-atom $rule) "ConstEq"))
              ($f (lean:constant (index-atom $rule 1) (index-atom $rule 2))))
         (App (App $f (lean:expression $l)) (lean:expression $r)))))))

; A nullary result type and a pair of similar arguments are a reason
; to try a small open decision, not a way of deciding any observation.
(= (lean:data-invoke-without-groups $f $inputs)
   (if (== (size-atom $inputs) 2)
       (case (lean:the &lean:enumerations $f)
         (((ObserveAt $t)
           (case (collapse (lean:observe-pair $f $inputs $t))
             ((($r) $r)
              (() (lean:data-invoke-basic $f $inputs)))))
          ($_ (lean:data-invoke-basic $f $inputs))))
       (lean:data-invoke-basic $f $inputs)))

(= (lean:make &lean:enumerations $f)
   (case (collapse (lean:enumerated $f))
     ((($t) (ObserveAt $t))
      (() Other))))

(= (lean:enumerated $f)
   (let* (((DataSignature $ds $t $t $_step) (lean:the &lean:signatures $f))
          (2 (size-atom $ds)) (true (== (car-atom $ds) (index-atom $ds 1)))
          ((Global $_c () $_s (FamilyOf $ctors)) (lean:force $t)) (true (> (size-atom $ctors) 2))
          ($_seen (lean:each lean:only-nullary $ctors)))
     $t))

(= (lean:only-nullary $c)
   (let (Declared $_ls $_t (ConstructorOf $_family 0 0)) (lean:get &lean:constants $c)
     true))

(= (lean:observe-pair $f ($x $y) $t)
   (let* ((false (== $x $y)) ((Constructed $_name $_fields) (lean:get &lean:values $x))
          ((Shapes $a $b (Difference $p $q)) (lean:similar $x $y 8))
          ($rule (lean:sampled-rule (DecisionTree $f $a $b $t))))
     (lean:evaluate-tree $rule $p $q $t)))

(= (lean:similar $x $y $depth)
   (if (== $x $y)
       (let $e (lean:the &lean:readbacks $x) (Shapes $e $e Same))
       (let* ((true (> $depth 0)) ($v (lean:get &lean:values $x)) ($w (lean:get &lean:values $y)))
         (case (Pair $v $w)
           (((Pair (LiteralData $_m) (LiteralData $_n))
             (let $nat (lean:constant ("Nat") ())
               (Shapes (lean:variable 0 $nat) (lean:variable 1 $nat) (Difference $x $y))))
            ((Pair (Constructed $c $xs) (Constructed $c $ys))
             (let (Shapes $as $bs $diff) (lean:similar-all $xs $ys (- $depth 1))
               (Shapes (lean:apps $c $as) (lean:apps $c $bs) $diff))))))))

(= (lean:similar-all $xs $ys $depth)
   (if (== $xs ()) (let () $ys (Shapes () () Same))
       (let* ((($x $rest) (decons-atom $xs)) (($y $more) (decons-atom $ys))
              ((Shapes $a $b $d) (lean:similar $x $y $depth))
              ((Shapes $as $bs $e) (lean:similar-all $rest $more $depth))
              ($diff (if (== $d Same) $e (let Same $e $d))))
         (Shapes (cons-atom $a $as) (cons-atom $b $bs) $diff))))

(= (lean:make &lean:readbacks $v)
   (case (lean:get &lean:values $v)
     (((LiteralData $k) (NatValue $k))
      ((Constructed $c $xs)
       (lean:apps $c (lean:each (|-> ($x) (lean:the &lean:readbacks $x)) $xs))))))

(= (lean:evaluate-tree (OpenDecision $law $g $head $codes) $x $y $t)
   (let* (($start (lean:specialize $law ($x $y)))
          ((Tests $terms $lines) (lean:test-results $codes ($x $y)))
          ($middle (lean:apply-law $head $lines))
          ((Reduced $v $s $p) (lean:ask (Whnf (lean:apps $g $terms))))
          ((Global $name () $_st (ConstructorOf $_family 0 0)) (lean:force $v))
          ((Typed $_t $q) (lean:fit (Typed $s $p) $t))
          ($ctor (lean:constant $name ())) ((Typed $_a $result) (lean:infer $ctor))
          ($_put (collapse (lean:put &lean:values $result (Constructed $ctor ()))))
          ($last (lean:save ("Trans") ($middle $q))))
     (DataResult $result (lean:save ("Trans") ($start $last)))))

(= (lean:test-results $codes $xs)
   (if (== $codes ()) (Tests () ())
       (let* ((($code $more) (decons-atom $codes))
              ((DataResult $v $p) (lean:numeric-result $code $xs))
              ((Constructed $b ()) (lean:get &lean:values $v))
              ((Tests $bs $ps) (lean:test-results $more $xs)))
         (Tests (cons-atom $b $bs) (cons-atom $p $ps)))))

(= (lean:numeric-result $code $xs)
   (case $code
     ((IndexValue (let $x (car-atom $xs) (DataResult $x $x)))
      ((DigitSlot $k) (let $y (index-atom $xs $k) (DataResult $y $y)))
      ((Absolute $m) (let $v (lean:number-value $m) (DataResult $v $v)))
      ((RaisedDigit $f $arg)
       (let* (((DataResult $u $p) (lean:numeric-result $arg $xs))
              ((LiteralData $n) (lean:get &lean:values $u)) ($next (+ $n 1))
              ((Reduced $_w $_t $r) (lean:fold-number $next))
              ($proof (if (== $u $p) $r
                          (lean:save ("Trans") ((lean:save ("App") ($f $p)) $r)))))
         (DataResult (lean:number-value $next) $proof)))
      ((Arithmetic $op $family $i $left $right)
       (let* (((DataResult $a $p) (lean:numeric-result $left $xs))
              ((DataResult $b $q) (lean:numeric-result $right $xs))
              ((LiteralData $m) (lean:get &lean:values $a))
              ((LiteralData $n) (lean:get &lean:values $b))
              ((DataResult $v $r) (lean:ask (DataOp $op $family $m $n))))
         (if (and (== $a $p) (== $b $q)) (DataResult $v $r)
             (let $from (lean:apply-law $i ($p $q))
               (DataResult $v (lean:save ("Trans") ($from $r))))))))))


; A recursive projection may carry a data accumulator between calls.
; Expose this argument at a fresh variable before eliminating the projection.
(= (lean:data-accumulator $f $args $vars $t)
   (let* ((1 (size-atom $args)) ($argument (car-atom $args))
          (true (> (lean:support $argument) 0))
          ((App $_g $_x) (lean:force $argument)))
     (lean:for-major $f () () $argument $vars $t)))

; A Boolean used as the major of a dependent case split may carry
; a proof of reflection. Move the proof along the computed Boolean
; equality before applying the corresponding branch.
(= (lean:data-projected $e $s $vars $t $prefix)
   (let (Spine $rec $head $args) (lean:spine $s ())
     (case $head
       (((Global $_name $_us $_type (ConstructorOf $_family $_np $_nf))
         (lean:data-further $e $vars $t $prefix))
        ((Global $_c $_ls $_a (Recursor 3 0 $_form))
         (case (collapse (lean:reflected-choice $rec $args $vars $t))
           ((($cut) (Plan $prefix $cut))
            (() (lean:data-further $e $vars $t $prefix)))))
        ($_ (if (== (lean:motion $s) Stuck)
                (lean:data-further $e $vars $t $prefix)
                (let* (((Reduced $w $a $p) (lean:reduce $s))
                       ((Typed $u $q) (lean:field-eq ("Decidable") 0 $s (Typed $a $p)))
                       ((Typed $_t $r) (lean:fit (Typed $u $q) $t))
                       ($start (if (== $prefix Start) $r (lean:save ("Trans") ($prefix $r)))))
                  (lean:data-plan (Proj ("Decidable") 0 $w) $vars $t Continue $start))))))))

(= (lean:reflected-choice $rec ($m $l $r $b $h) $vars $t)
   (let* (($bool (lean:constant ("Bool") ())) (true (== $t $bool))
          ((Typed $ht $_h) (lean:infer $h))
          ((Spine $form (Global $name () $_a $_s) $args) (lean:spine $ht ()))
          (true (== $name ("Bool" "Reflects")))
          (2 (size-atom $args)) ($prop (index-atom $args 1))
          ((Typed $_st $i) (lean:check $prop (Sort (lean:zero))))
          ((Typed $_ft $f) (lean:infer $form))
          ((Typed $_u $j) (lean:check $h (lean:apps $form ($b $prop))))
          ($n (size-atom $vars)) ($x (lean:variable $n $bool))
          ($domain (lean:apps $form ($x $prop))) ($y (lean:variable (+ $n 1) $domain))
          ($ctx (lean:apps $rec ($m $l $r $x $y)))
          ((Typed $_t $p) (lean:check (Proj ("Decidable") 0 $ctx) $bool))
          ($choice (lean:apps $rec ($m $l $r))) ($xs (reverse $vars))
          ($yes (lean:at-reflection $choice $form $prop $xs $n $bool "true"))
          ($no (lean:at-reflection $choice $form $prop $xs $n $bool "false")))
     (ByReflection $b $f $i $j $x $y $p $yes $no)))

(= (lean:at-reflection $choice $form $prop $xs $n $bool $name)
   (let* (($c (lean:constant ("Bool" $name) ()))
          ($h (lean:variable $n (lean:apps $form ($c $prop))))
          ($e (Proj ("Decidable") 0 (lean:apps $choice ($c $h))))
          ((Reduced $v $s $p) (lean:ask (Whnf $e)))
          ((Typed $_u $q) (lean:fit (Typed $s $p) $bool))
          ((Global $ctor () $_st (ConstructorOf $family 0 0)) (lean:force $v))
          (true (== $family ("Bool")))
          ($term (lean:constant $ctor ())) ((Typed $_ty $value) (lean:infer $term))
          ($_put (collapse (lean:put &lean:values $value (Constructed $term ())))))
     (Reflecting $value (Under (cons-atom $h $xs) $q))))

(= (lean:reflect-data $b $f $i $j $x $y $p $yes $no $vars $inputs $t)
   (let* (((DataResult $v $q) (lean:data-enter $b $vars $inputs $t))
          ((Constructed $term ()) (lean:get &lean:values $v))
          ($case (if (lean:identical $term (lean:constant ("Bool" "true") ())) $yes $no))
          ((Reflecting $value $law) $case) ($xs (reverse $vars))
          ($prop (if (== $xs ()) $i (lean:subtype $xs $i $inputs)))
          ($proof (if (== $xs ()) $j (lean:subtype $xs $j $inputs)))
          ($change (lean:apply-law $f ($q $prop))) ($h (lean:save ("Conv") ($change $proof)))
          ($back (lean:save ("Symm") ($q))) ($typed (lean:save ("Trans") ($q $back)))
          ($step (lean:under-call (append $vars ($x $y)) $p (append $inputs ($typed $proof))
                                   (append $inputs ($q $proof)) (append $inputs ($v $h))))
          ($last (lean:specialize $law (append $inputs ($h)))))
     (DataResult $value (lean:save ("Trans") ($step $last)))))

; Abstract a case split over its Boolean or enumerated input. At a
; fixed constructor the rest of the open branch can be reduced once,
; including the beta for this input.
(= (lean:data-at-major $prefix $major $a $ctx $more $p $vars $inputs $t)
   (let (DataResult $v $q) (lean:data-enter $major $vars $inputs $a)
     (case (lean:get &lean:values $v)
       (((Constructed $c ())
         (let* (((CutData $law $g $plan)
                 (lean:ask (CutData $prefix $major $a $ctx $more $p $vars $t $c $v)))
                ($xs (reverse $vars))
                ($from (lean:use-prefix $law $vars $inputs))
                ((Finished $fn $result)
                 (case $plan
                   (((ConstantBranch $r) (Finished $g $r))
                    ($_ (let $head (if (== $vars ()) $g
                                       (lean:save ("Betas") (cons-atom (Under $xs $g) $inputs)))
                          (Finished $head (lean:data-run $plan $vars $inputs $t)))))))
                ($move (lean:save ("App") ($fn $q)))
                ((DataResult $value $end) $result)
                ($right (lean:save ("Trans") ($move $end))))
           (DataResult $value (lean:save ("Trans") ($from $right)))))
        ($_ (let $result (lean:at-computed $v $q $ctx $more $p $inputs $t)
              (lean:at-data $prefix $vars $inputs $result)))))))

(= (lean:cut-data $prefix $major $a $ctx $more $p $vars $t $c $v)
   (let* (($n (size-atom $vars)) ($x (index-atom $more $n)) ($domain (lean:as-type $a))
          ((Typed $_s $i) (lean:check $major $a))
          ($fn (lean:save ("Lam") ($domain (Under ($x) $p))))
          ($beta (lean:save ("Betas") ((Under ($x) $p) $i)))
          ($closed (lean:depends-only $ctx $x))
          ($to (if (or $closed (== $vars ())) $beta (lean:open-application $vars $fn $i $beta)))
          ($back (lean:save ("Symm") ($to)))
          ($from (lean:extend-prefix $prefix $back))
          ($first (lean:save ("Betas") ((Under ($x) $p) $v)))
          ($e (lean:replace $n ($c) $ctx))
          ($plan (if $closed
                     (let $finished (lean:data-plan $e () $t Continue $first)
                       (ConstantBranch (lean:data-run $finished () () $t)))
                     (lean:data-plan $e $vars $t Continue $first))))
     (CutData $from $fn $plan)))

; Let H be the abstraction of the case function G over its inputs.
; Begin the open step at H applied to the variables and the major.
; At an actual call, a single beta H(inputs) = G(inputs) then serves
; directly as the function equation for application congruence.
(= (lean:open-application $vars $g $i $beta)
   (let* (($xs (reverse $vars)) ($inputs (lean:each lean:input-line $vars))
          ($at (lean:save ("Betas") (cons-atom (Under $xs $g) $inputs)))
          ($head (lean:save ("App") ($at $i))))
     (lean:save ("Trans") ($head $beta))))

; A case context that mentions only its major gives a closed
; function. Applying it and evaluating the selected branch do not
; require the locals of the caller.
(= (lean:depends-only $e $x)
   (if (== $e $x) true
       (if (== (lean:support $e) 0) true
           (case $e
             (((App $f $v) (and (lean:depends-only $f $x) (lean:depends-only $v $x)))
              ($_ false))))))

(= (lean:at-computed $v $q $ctx $more $p $inputs $t)
   (let* (($new (append $inputs ($v)))
          ($next (lean:data-enter $ctx $more $new $t)))
     (if (== $v $q) $next
         (let* (($back (lean:save ("Symm") ($q))) ($typed (lean:save ("Trans") ($q $back)))
                ($step (lean:under-call $more $p (append $inputs ($typed)) (append $inputs ($q)) $new))
                ((DataResult $value $tail) $next))
           (DataResult $value (lean:save ("Trans") ($step $tail)))))))

; Some recursive functions only rearrange the data carried by a
; sequence. Interpret their bodies once with those data as variables.
; Any test of such a variable prevents this interpretation. Each call
; specializes the resulting open equality at the actual data.
(= (lean:data-invoke $f $inputs)
   (if (or (get-state &lean:grouping) (< (size-atom $inputs) 2))
       (lean:data-invoke-without-groups $f $inputs)
       (case (lean:the &lean:sequences $f)
         (((Traverses $prefix $head $shape)
           (case (collapse (lean:traverse-numbers $f $inputs $prefix $head $shape))
             ((($r) $r)
              (() (lean:data-invoke-without-groups $f $inputs)))))
          ((ActsOn $domains $shape)
           (case (collapse (lean:try-sequence $f $inputs $domains $shape))
             ((($r) $r)
              (() (lean:data-invoke-without-groups $f $inputs)))))
          ($_ (lean:data-invoke-without-groups $f $inputs))))))

(= (lean:make &lean:sequences $f)
   (case (collapse (lean:sequence-type $f))
     ((($shape) $shape)
      (() Other))))

(= (lean:sequence-type $f)
   (let* (((DataSignature $ds $t $t $operator) (lean:the &lean:signatures $f))
          ((Global $_c () $_sort (FamilyOf $ctors)) (lean:force $t)) (2 (size-atom $ctors))
          ($end (lean:constant (car-atom $ctors) ())) ($cons (lean:constant (index-atom $ctors 1) ()))
          ((DataSignature $tail $t $t $_base) (lean:the &lean:signatures $end)) (1 (size-atom $tail))
          ((AsType $item $item) (car-atom $tail)) (false (== $item $t))
          ((DataSignature $more $t $t $head) (lean:the &lean:signatures $cons)) (3 (size-atom $more))
          ((AsType $label $label) (index-atom $more 1)) (false (== $label $item))
          (true (== $more ((AsType $item $item) (AsType $label $label) (AsType $t $t))))
          ($nat (lean:constant ("Nat") ()))
          ($action (if (or (== $ds $more) (== $ds ((AsType $nat $nat) (AsType $t $t) (AsType $t $t))))
                       (ActsOn $ds (ChainData $t $item $cons $head))
                       (let $prefix (lean:sequence-prefix $ds $t)
                         (Traverses $prefix $operator (ChainData $t (Magnitude $item) $cons $head)))))
          ((BodyData $_vs $_t (Plan $_prefix (Inspect $_e $_slot $_typing))) (lean:ask (DataBody $f))))
     $action))

(= (lean:try-sequence $f $inputs $ds $shape)
   (let* (((OpenedData $new $actuals $count) (lean:open-data $ds $inputs $shape 0))
          (true (>= $count 5)) ((ChainData $_t $item $_c $_p) $shape)
          ($_start (change-state! &lean:grouping true))
          ($attempt (collapse (lean:attempt 24000 (SequenceAction $f $new $item $count))))
          ($_end (change-state! &lean:grouping false))
          (false (== $attempt ())) ($law (car-atom $attempt))
          ((Some (OpenResult $v $rule)) $law)
          ($value (lean:close-data $v $shape $actuals)))
     (DataResult $value (lean:specialize $rule $actuals))))

(= (lean:sequence-action $f $new $item $count)
   (let* (((DataResult $v $p) (lean:data-invoke-without-groups $f $new))
          ($vars (lean:backward-vars $count $item)))
     (OpenResult $v (Under $vars $p))))

(= (lean:backward-vars $n $t)
   (if (== $n 0) ()
       (let $i (- $n 1)
         (cons-atom (lean:variable $i $t) (lean:backward-vars $i $t)))))

(= (lean:open-data $ds $inputs $shape $n)
   (if (== $ds ()) (let () $inputs (OpenedData () () $n))
       (let* ((($domain $rest) (decons-atom $ds)) (($v $vs) (decons-atom $inputs))
              ((AsType $_source $a) $domain) ((ChainData $t $item $_c $_p) $shape)
              ((OpenedData $w $keys $m)
               (if (== $a $t) (lean:open-chain $v $shape $n)
                   (if (== $a $item) (lean:open-item $v $item $n) (OpenedData $v () $n))))
              ((OpenedData $more $values $k) (lean:open-data $rest $vs $shape $m)))
         (OpenedData (cons-atom $w $more) (append $keys $values) $k))))

(= (lean:open-item $v $t $n)
   (let* ((true (< $n 96)) ((Local $_i $p) (lean:variable $n $t))
          ($_put (collapse (lean:put &lean:values $p (SequenceSlot $n)))))
     (OpenedData $p ($v) (+ $n 1))))

(= (lean:open-chain $v $shape $n)
   (let (ChainData $_t $item $cons $head) $shape
     (case (lean:get &lean:values $v)
       (((Constructed $cons $xs)
         (let* ((($key $label $rest) $xs)
                ((OpenedData $a $keys $m)
                 (case $item
                   (((Magnitude $ty) (lean:open-magnitude $key $ty $n))
                    ($_ (lean:open-item $key $item $n)))))
                ((OpenedData $tail $values $k) (lean:open-chain $rest $shape $m))
                ($fields ($a $label $tail)) ($p (lean:apply-law $head $fields))
                ($_put (collapse (lean:put &lean:values $p (Constructed $cons $fields)))))
           (OpenedData $p (append $keys $values) $k)))
        ($_ (OpenedData $v () $n))))))

(= (lean:close-data $v $shape $inputs)
   (let (ChainData $_t $_item $cons $head) $shape
     (case (lean:get &lean:values $v)
       (((Constructed $cons $xs)
         (let* ((($key $label $rest) $xs)
                ($a (case (lean:get &lean:values $key)
                      (((SequenceSlot $i) (index-atom $inputs $i))
                       ($_ (let false (lean:the &lean:has-slots $key) $key)))))
                (false (lean:the &lean:has-slots $label))
                ($tail (lean:close-data $rest $shape $inputs))
                ($fields ($a $label $tail)) ($p (lean:apply-law $head $fields))
                ($_put (collapse (lean:put &lean:values $p (Constructed $cons $fields)))))
           $p))
        ($_ (let false (lean:the &lean:has-slots $v) $v))))))

(= (lean:make &lean:has-slots $v)
   (case (lean:get &lean:values $v)
     (((SequenceSlot $_i) true)
      ((LiteralData $_m) false)
      ((Constructed $_c $xs) (lean:fields-have-slots $xs)))))

(= (lean:fields-have-slots $xs)
   (if (== $xs ()) false
       (if (lean:the &lean:has-slots (car-atom $xs)) true
           (lean:fields-have-slots (cdr-atom $xs)))))

; A new shape can be considerably more expensive to generalize than
; to run once. Wait for several distinct calls, and compile at most
; once per shape while this table lasts.
(= (lean:sampled-rule $key)
   (case (collapse (lean:get &lean:samples $key))
     ((() (let $_one (lean:add &lean:samples $key 1) (empty)))
      (((UseRule $rule)) $rule)
      ((SkipRule) (empty))
      (($n)
       (let $_drop (lean:drop &lean:samples $key $n)
         (if (< $n 6)
             (let $_next (lean:add &lean:samples $key (+ $n 1)) (empty))
             (case (lean:attempt 18000 $key)
               (((Some $answer)
                 (let $_save (lean:add &lean:samples $key (UseRule $answer)) $answer))
                ($_ (let $_skip (lean:add &lean:samples $key SkipRule) (empty)))))))))))

; A fixed prefix of a polymorphic observation can leave two natural
; numbers to be compared. Evaluate these arguments first, then obtain
; the value of the closed call by ordinary reduction.
(= (lean:partial-observer $f $type $args $t)
   (let* (($n (size-atom $args)) (true (> $n 2))
          ((Global $_c () $_s (FamilyOf $ctors)) (lean:force $t))
          (true (> (size-atom $ctors) 2)) ($_enum (lean:each lean:only-nullary $ctors))
          ((Split $front $tail) (lean:split (- $n 2) $args)) (0 (lean:supports $front))
          ($nt (lean:constant ("Nat") ())) ($domain (AsType $nt $nt))
          ((Arguments $ds $source $t) (lean:data-domains (lean:at $type $front) 0))
          (true (== $ds ($domain $domain))) ($g (lean:apps $f $front))
          ((Typed $_type $p) (lean:infer $g)))
     (OnNumbers $g $p $ds $source $tail)))

(= (lean:on-numbers $fn $f $types $source $args $vars $inputs $t)
   (let* (((Values $vs $ps $eqs) (lean:data-args $types $args $vars $inputs))
          ((LiteralData $x) (lean:get &lean:values (car-atom $vs)))
          ((LiteralData $y) (lean:get &lean:values (index-atom $vs 1)))
          ((DataResult $v $p) (lean:ask (ClosedPair $fn $x $y $t))))
     (if (== $ps $eqs) (DataResult $v $p)
         (let (Typed $_t $from) (lean:fit (Typed $source (lean:apply-law $f $eqs)) $t)
           (DataResult $v (lean:save ("Trans") ($from $p)))))))

(= (lean:closed-pair $f $x $y $t)
   (let* (($e (App (App $f (NatValue $x)) (NatValue $y)))
          ((Reduced $w $s $p) (lean:ask (Whnf $e)))
          ((Typed $_u $q) (lean:fit (Typed $s $p) $t))
          ((Global $name () $_type (ConstructorOf $_family 0 0)) (lean:force $w))
          ($c (lean:constant $name ())) ((Typed $_st $v) (lean:infer $c))
          ($_put (collapse (lean:put &lean:values $v (Constructed $c ())))))
     (DataResult $v $q)))

; When two operands have the very same constructor typing, their
; common datum can be opened once. Constructor selection then exposes
; one set of fields to both arguments, including their recursive calls.
(= (lean:data-invoke-basic $f $inputs)
   (if (== (size-atom $inputs) 2)
       (let $v (car-atom $inputs)
         (if (== $v (index-atom $inputs 1))
             (case (lean:try (DiagonalBody $f))
               (((Some (BodyData $vars $t $plan)) (lean:diagonal-run $f $v $vars $t $plan))
                (None (lean:data-run-full $f $inputs))))
             (lean:data-run-full $f $inputs)))
       (lean:data-run-full $f $inputs)))

(= (lean:data-diagonal $f)
   (let* (((DataSignature $ds $_source $t $_p) (lean:the &lean:signatures $f))
          (true (== $t (lean:constant ("Bool") ())))
          ((AsType $_a $type) (car-atom $ds)) (true (== (car-atom $ds) (index-atom $ds 1)))
          ($x (lean:variable 0 $type)) ($e (lean:apps $f ($x $x)))
          ($plan (lean:data-plan $e ($x) $t Begin Start)))
     (BodyData ($x) $t $plan)))

; The same prefix of a sequence can occur with many different tails.
; Test a diagonal observation on that prefix with a variable as its tail.
; The only usable result is an equation to the original observation
; at the tail. Specialize that equation and continue on the shorter data.
(= (lean:diagonal-run $f $v $vars $t $plan)
   (if (get-state &lean:grouping) (lean:data-run $plan $vars ($v) $t)
       (case (collapse (lean:segment $f $v $vars))
         ((($answer) $answer)
          (() (lean:data-run $plan $vars ($v) $t))))))

(= (lean:segment $f $v $vars)
   (let* (($x (car-atom $vars)) ($type (lean:type-of $x)) ($slot (lean:input-line $x))
          ((Segment $open $tail $len) (lean:take-prefix $type $v $slot 8))
          ((Some $rule) (lean:attempt 2500 (PrefixRule $f $open $len)))
          ($step (lean:specialize $rule ($tail)))
          ((DataResult $result $last) (lean:ask (DataCall $f ($tail $tail)))))
     (DataResult $result (lean:save ("Trans") ($step $last)))))

(= (lean:exact-domain (AsType $a $b)) (== $a $b))

(= (lean:prefix-data $type $v $slot $len)
   (if (== $len 0) (Exposed $slot $v)
       (let* (((Constructed $c $fields) (lean:get &lean:values $v))
              ($n (size-atom $fields)) (true (> $n 1)) ($last (- $n 1))
              ((DataSignature $ds $type $type $head) (lean:the &lean:signatures $c))
              ((AsType $type $type) (index-atom $ds $last))
              (true (lean:every lean:exact-domain $ds))
              ((Split $left $right) (lean:split $last $fields))
              ((Exposed $opened $tail) (lean:prefix-data $type (car-atom $right) $slot (- $len 1)))
              ($new (append $left ($opened))) ($p (lean:apply-law $head $new))
              ($_put (collapse (lean:put &lean:values $p (Constructed $c $new)))))
         (Exposed $p $tail))))

(= (lean:prefix-law $f $open)
   (let* (((BodyData $vars $t $plan) (lean:ask (DiagonalBody $f)))
          ($x (car-atom $vars)) ($slot (lean:input-line $x))
          ($_put (collapse (lean:put &lean:values $slot (UnknownTail $x))))
          ((UnknownTail $x) (lean:get &lean:values $slot))
          ((DataResult $v $p) (lean:data-run $plan $vars ($open) $t))
          ((OpenObservation $term) (lean:get &lean:values $v))
          ($call (lean:apps $f ($x $x)))
          ((Typed $_t $q) (lean:fit (lean:compare $term $call) $t)))
     (Under ($x) (lean:save ("Trans") ($p $q)))))

; A blocked observation in the one-variable context has its own typing.
; Returning this term leaves every later reduction to be proved as usual.
(= (lean:residual $x $prefix $e $i $vars $inputs $t)
   (let* ((true (== (lean:data-reads $e) ($i)))
          ((Split $left $tail) (lean:split $i $vars))
          ($images (append $left (cons-atom $x (cdr-atom $tail))))
          ($term (lean:replace 0 $images $e))
          ((Typed $_t $v) (lean:check $term $t))
          ($_put (collapse (lean:put &lean:values $v (OpenObservation $term))))
          ($p (if (== $prefix Start) $v
                  (if (== $vars ($x)) $prefix
                      (lean:specialize (Under (reverse $vars) $prefix) $inputs)))))
     (DataResult $v $p)))

(= (lean:take-prefix $t $v $slot $n)
   (if (== $n 0) (empty)
       (case (collapse (lean:prefix-data $t $v $slot $n))
         ((((Exposed $open $tail)) (Segment $open $tail $n))
          (() (lean:take-prefix $t $v $slot (integer:shift-right $n 1)))))))

; Combine adjacent prefix equations. Instantiate the tail of the first
; with the second prefix, leaving the same arbitrary tail for both.
(= (lean:combine-prefixes $f $v $n)
   (if (== $n 1) (lean:prefix-law $f $v)
       (let* (((BodyData $vars $_t $_plan) (lean:ask (DiagonalBody $f)))
              ($x (car-atom $vars)) ($slot (lean:input-line $x))
              ($half (integer:shift-right $n 1))
              ((Exposed $left $right) (lean:prefix-data (lean:type-of $x) $v $slot $half))
              ($first (lean:ask (PrefixRule $f $left $half)))
              ((Under $vars $q) (lean:ask (PrefixRule $f $right $half)))
              ($p (lean:specialize $first ($right))))
         (Under $vars (lean:save ("Trans") ($p $q))))))

; If the left side of an open equation is exactly f applied to its
; distinct parameters, contract its eta expansion once. Every later
; use starts directly at f and only the other side needs a beta.
(= (lean:at-function $f $vars $t $plan)
   (let (Plan $prefix $code) $plan
     (if (or (== $vars ()) (or (== $prefix Start) (== (car-atom $code) Inspect)))
         $plan
         (case (lean:attempt 128 (FunctionEta $f $vars $t))
           (((Some $eta) (Plan (AtFunction $eta $prefix) $code))
            ($_ $plan))))))

(= (lean:function-eta $typing $vars $t)
   (let* (((Typed (Pi $a $b) $p) (lean:head $typing))
          (($x $more) (decons-atom $vars)) (true (lean:identical (lean:type-of $x) $a))
          ($end (lean:save ("Eta") ($p))) ($rest ($b $x)))
     (if (== $more ())
         (let true (lean:identical $rest $t) $end)
         (let* (($next (lean:save ("App") ($p (lean:input-line $x))))
                ($inner (lean:function-eta (Typed $rest $next) $more $t))
                ($domain (lean:as-type $a))
                ($start (lean:save ("Lam") ($domain (Under ($x) $inner)))))
           (lean:save ("Trans") ($start $end))))))

(= (lean:use-prefix $prefix $vars $inputs)
   (case $prefix
     (((AtFunction $eta $p)
       (let* (((OpenLaw $_l $right $head) (lean:the &lean:operators (Under (reverse $vars) $p)))
              ($back (lean:save ("Symm") ($eta))) ($start (lean:save ("Trans") ($back $head)))
              ($middle (lean:apply-law $start $inputs))
              ($to (lean:save ("Betas") (cons-atom $right $inputs))))
         (lean:save ("Trans") ($middle $to))))
      ($_ (if (== $vars ()) $prefix (lean:specialize (Under (reverse $vars) $prefix) $inputs))))))

(= (lean:extend-prefix $prefix $q)
   (case $prefix
     ((Start $q)
      ((AtFunction $eta $p) (AtFunction $eta (lean:save ("Trans") ($p $q))))
      ($_ (lean:save ("Trans") ($prefix $q))))))

; Recursors on a pair of structures may repeatedly inspect the same
; two head fields. Open each tail at a variable and obtain a plan for
; the remaining computation, retaining the actual head values.
(= (lean:head-inputs $f ($v $w) $plan $t)
   (let* (((Plan $_prefix (Inspect $_e $_i $_lift)) $plan)
          ((ObserveAt $t) (lean:the &lean:enumerations $f))
          ((Constructed $c $xs) (lean:get &lean:values $v))
          ((Constructed $c $ys) (lean:get &lean:values $w))
          (($p $left) $xs) (($q $right) $ys)
          ((BodyData $vars $_t $next) (lean:sampled-rule (InspectPair $f $c $p $q $t))))
     (lean:data-run $next $vars ($left $right) $t)))

(= (lean:head-plan $f $c $p $q $t)
   (let* (((DataSignature $ds $type $type $_s) (lean:the &lean:signatures $c))
          (2 (size-atom $ds)) ((AsType $type $type) (index-atom $ds 1))
          ((AsType $field $field) (car-atom $ds)) (false (== $field $type))
          ($x (lean:variable 0 $type)) ($y (lean:variable 1 $type))
          ($a (App (App $c (lean:the &lean:readbacks $p)) $x))
          ($b (App (App $c (lean:the &lean:readbacks $q)) $y))
          ($e (lean:apps $f ($a $b))) ($vars ($x $y))
          ($next (lean:data-plan $e $vars $t Begin Start)))
     (BodyData $vars $t $next)))

; A traversal can inspect the tag and the zero case of each payload
; and still leave a positive magnitude alone. Keep the two constructors
; and abstract just the predecessor. Specialization later restores each
; literal by its proved successor equation.
(= (lean:open-magnitude $v $item $n)
   (let* (((Constructed $ctor ($x)) (lean:get &lean:values $v))
          ($nat (lean:constant ("Nat") ()))
          ((DataSignature $ds $item $item $head) (lean:the &lean:signatures $ctor))
          (true (== $ds ((AsType $nat $nat))))
          ((LiteralData $k) (lean:get &lean:values $x)))
     (if (== $k 0) (OpenedData $v () $n)
         (let* (($succ (lean:constant ("Nat" "succ") ())) ((Typed $_t $f) (lean:infer $succ))
                ($actual (lean:number-value (- $k 1)))
                ((OpenedData $slot $args $m) (lean:open-item $actual $nat $n))
                ($p (lean:save ("App") ($f $slot))) ($q (lean:save ("App") ($head $p)))
                ($_s (collapse (lean:put &lean:values $p (Constructed $succ ($slot)))))
                ($_c (collapse (lean:put &lean:values $q (Constructed $ctor ($p))))))
           (OpenedData $q $args $m)))))

; Only the local arithmetic test can read the fresh magnitudes.
; Closed keys for other abstractions never contain these variables.
(= (lean:open-number $v)
   (case (lean:get &lean:values $v)
     (((LiteralData $k) (NatValue $k))
      ((SequenceSlot $i)
       (let* (($slot (Local $i $v)) (true (== (lean:type-of $slot) (lean:constant ("Nat") ())))) $slot))
      ((Constructed $s ($x))
       (let true (== $s (lean:constant ("Nat" "succ") ()))
         (App $s (lean:open-number $x)))))))

; A test with a variable input must reduce by the ordinary rules.
; Literal operations still use their licence.
(= (lean:operation-on-values $op $family $f ($a $b) $t)
   (case (Pair (lean:get &lean:values $a) (lean:get &lean:values $b))
     (((Pair (LiteralData $x) (LiteralData $y)) (lean:ask (DataOp $op $family $x $y)))
      ($_ (let* ((true (get-state &lean:grouping))
                 ((Step $rule ()) (lean:get &lean:steps $f)) (true (== (car-atom $rule) "ConstEq"))
                 ($fn (lean:constant (index-atom $rule 1) (index-atom $rule 2)))
                 ($u (lean:open-number $a)) ($v (lean:open-number $b))
                 ((Reduced $w $s $p) (lean:ask (Whnf (App (App $fn $u) $v))))
                 ((Typed $_t $q) (lean:fit (Typed $s $p) $t))
                 ((Global $c () $_st (ConstructorOf $_family 0 0)) (lean:force $w))
                 ($ctor (lean:constant $c ())) ((Typed $_type $r) (lean:infer $ctor))
                 ($_put (collapse (lean:put &lean:values $r (Constructed $ctor ())))))
            (DataResult $r $q))))))

; A curried traversal of two chains after a fixed prefix.
; Both the arguments and the result of its open equation are converted
; back to canonical constructor trees. This includes all the literal
; conversions at nested positions.
(= (lean:traverse-numbers $f $args $prefix $head $shape)
   (let* (((Split $fixed ($x $y)) (lean:split (size-atom $prefix) $args))
          ($nat (lean:constant ("Nat") ()))
          ((OpenedData $first $xs $m) (lean:open-chain $x $shape 0))
          ((OpenedData $second $ys $n) (lean:open-chain $y $shape $m))
          (true (>= $n 5)) ($inputs (append $xs $ys)) ($new (append $fixed ($first $second)))
          ($_start (change-state! &lean:grouping true))
          ($answers (collapse (lean:attempt 24000 (SequenceAction $f $new $nat $n))))
          ($_end (change-state! &lean:grouping false))
          (1 (size-atom $answers)) ((Some (OpenResult $v $rule)) (car-atom $answers))
          ((DataResult $x $p) (lean:restore-value $first $inputs))
          ((DataResult $y $q) (lean:restore-value $second $inputs))
          ((DataResult $result $last) (lean:restore-value $v $inputs))
          ($partial (lean:with-prefix $head $prefix $fixed))
          ($applied (lean:apply-law $partial ($p $q)))
          ($left (lean:save ("Symm") ($applied)))
          ($middle (lean:specialize $rule $inputs))
          ($right (if (== $last $result) $middle (lean:save ("Trans") ($middle $last)))))
     (DataResult $result (lean:save ("Trans") ($left $right)))))

(= (lean:restore-value $v $inputs)
   (if (lean:the &lean:has-slots $v)
       (case (lean:get &lean:values $v)
         (((SequenceSlot $i) (let $p (index-atom $inputs $i) (DataResult $p $p)))
          ((Constructed $ctor $fields)
           (let* (((DataSignature $ds $t $t $head) (lean:the &lean:signatures $ctor))
                  (true (lean:every lean:exact-domain $ds))
                  ((Values $vs $ps $eqs) (lean:restore-fields $fields $inputs)))
             (lean:build-data $ctor $head $vs $ps $eqs)))))
       (DataResult $v $v)))

(= (lean:restore-fields $fields $inputs)
   (if (== $fields ()) (Values () () ())
       (let* ((($field $more) (decons-atom $fields))
              ((DataResult $v $p) (lean:restore-value $field $inputs))
              ((Values $vs $ps $eqs) (lean:restore-fields $more $inputs)))
         (Values (cons-atom $v $vs) (cons-atom $v $ps) (cons-atom $p $eqs)))))


(= (lean:with-prefix $head $domains $inputs)
   (if (== $domains ()) (let () $inputs $head)
       (let* ((($domain $rest) (decons-atom $domains)) ((AsType $a $t) $domain)
              (($v $vs) (decons-atom $inputs))
              ((Typed $_u $p) (lean:fit (Typed $t $v) $a))
              ($applied (lean:save ("App") ($head $p))))
         (lean:with-prefix $applied $rest $vs))))

(= (lean:sequence-prefix $domains $t)
   (let* (($n (size-atom $domains)) (true (> $n 2))
          ((Split $front $tail) (lean:split (- $n 2) $domains))
          (true (== $tail ((AsType $t $t) (AsType $t $t))))
          (true (lean:every (|-> ($entry) (not (== $t (index-atom $entry 2)))) $front)))
     $front))
