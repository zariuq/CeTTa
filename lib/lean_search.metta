; The search for the proofs of an export, as a source of witnesses for lean_check.metta. It
; reads the file itself. Of the kernel it only reads, and all that it finds is data. Nothing
; here is trusted.
!(import! &self "lean_check.metta")
!(import! &self "lean_blocks.metta")

; The search is in one of three states:
;   (Search LINE BUDGET)   before the next declaration from LINE on
;   (Within LINE BUDGET)   in the inductive block before LINE
;   (Saying I N AFTER)     before what it has to say in the lines from I to N, and then AFTER
; BUDGET is its work for one question.
(= (witness:next (Search $line $budget) $goal)
   (let* (($_edition (if (== $line 1) (change-state! &lean:release (kernel:revision)) true))
          ($_anon (if (== $line 1) (search:note-name 0) true))
          ((Declared-by $kind $info $next) (search:read $line))
          ($_begin (lean:begin $budget)) ($after (Search $next $budget)))
     (case $goal
       (((Families $types $_records $_recs $_claims)
         ; An inductive result must actually expose a sort. Its computation
         ; may inspect a proof even if the preceding declaration did not.
         (let* (($_mode (change-state! &lean:proofs Rebuilt))
                ($ps (lean:prove-families $types $budget)))
           (search:say (Types $ps) (Within $next $budget) $budget)))
        ((Axiom $_constant $claims)
         (let (Assumed $_u $p $lets) (lean:assumption $info $claims $budget)
           (search:say (Proof (By $p) () $lets) $after $budget)))
        ((Value $_kind $_constant $e $claims)
         (search:value $goal $kind $info $e $claims $after $budget))))))

; If a proof returns its argument, compare the two fibers at a
; proposed input. A closed argument in the target can supply the
; sample. Every equation and the choice of input go to the reader.
(= (search:fibers (Value $_kind (Constant $_name $_ps $type) $v $_claims) $budget)
   (let* (((Lam $a $inner) (kernel:form $v)) ((Lam $p $body) (kernel:form $inner))
          ((Bound 0) (kernel:form $body)) ((Pi $a $next) (kernel:form $type))
          ((Pi $p $r) (kernel:form $next)) ((App $g $last) (kernel:form $r))
          ((Bound 1) (kernel:form $last)) ((Marks 0 0 $_u $_z) (kernel:marks $g))
          ((App $_f $sample) (kernel:form $g))
          ($x (lean:from-kernel $sample))
          ((Typed $_t $ix) (lean:check $x (lean:from-kernel $a)))
          ((FiberView $h $c $i) (search:fiber (lean:of-node $p ($x))))
          ((FiberView $h $d $j) (search:fiber (App (lean:from-kernel $g) $x)))
          (false (== $c $d)))
     (search:say (Apart (Fiber ((By $ix)) (By $i)) (Fiber ((By $ix)) (By $j))) Finished $budget)))

(= (search:head-equation $t)
   (if (== (lean:motion $t) Stuck)
       (let (Typed $a $i) (lean:infer $t) (Reduced $t $a $i))
       (lean:ask (Whnf $t))))

(= (search:fiber $t)
   (let* (($outer (search:head-equation $t))
          ((Reduced $app $_k $_j) $outer) ((App $h $x) (lean:force $app))
          ((Global $_c $_us $_type (FamilyOf $_ctors)) (lean:force $h))
          ($arg (search:head-equation $x))
          ((Reduced $v $a $_p) $arg) ($_data (lean:data-type $a))
          ((Spine $_fn (Global $ctor $_ls $_t (ConstructorOf $_family $_np $_nf)) $_args) (lean:spine $v ()))
          ((Reduced $_w $sort $p) (lean:go-on $outer (lean:change-argument $h $x $arg)))
          ((Typed (Sort $_l) $i) (lean:head (Typed $sort $p))))
     (FiberView $h $ctor $i)))

(= (search:value $goal $kind $info $e $claims $after $budget)
   (case (collapse (search:fibers $goal $budget))
     (((cons $result ()) $result)
      (() (case (collapse (search:product $goal $budget))
            (((cons $answer ()) $answer)
             (() (let $_restart (lean:allow $budget "no-evidence")
                   (search:ordinary-value $goal $kind $info $e $claims $after $budget)))))))))

; A reflexivity claim at Nat can have a small separating observation
; even when ordinary comparison would expand a shared computation.
; Inspect only matching product and abstraction domains here. The
; reader checks the actual endpoints, scopes and all proposed lines.
(= (search:natural-goal (Value "thm" (Constant $_name $_us $type) $term $_claims))
   (search:natural-body $type $term))

(= (search:natural-body $type $term)
   (case (kernel:form $type)
     (((Pi $domain $body)
       (let (Lam $domain $value) (kernel:form $term)
         (search:natural-body $body $value)))
      ((App $f $y)
       (let (Points $x $point ("Eq" "refl")) (search:natural-points $f $term)
         (if (== $point $x) true (== $point $y)))))))

; Inspect only the submitted syntax. Expanding a definition here
; could allocate nodes in the reader, even on a failed proposal.
(= (search:natural-left $f)
   (let* (((App $g $x) (kernel:form $f)) ((App $eq $a) (kernel:form $g))
          ((Const $e ((Succ Zero))) (kernel:form $eq)) (("Eq") (lean:get &lean:kernel-names $e))
          ((Const $n ()) (kernel:form $a)) (("Nat") (lean:get &lean:kernel-names $n)))
     (NaturalAt $x $a)))

(= (search:natural-points $f $term)
   (let* (((NaturalAt $x $a) (search:natural-left $f))
          ((App $h $point) (kernel:form $term)) ((App $refl $a) (kernel:form $h))
          ((Const $r ((Succ Zero))) (kernel:form $refl)))
     (Points $x $point (lean:get &lean:kernel-names $r))))

; For a reflexivity proof the two stated endpoints and the supplied
; point must all agree. Choose a pair, retaining the third typing where
; it is a separate expression. A failed trial publishes no proof lines.
(= (search:product (Value "thm" (Constant $_name () $type) $term ()) $budget)
   (let* (((App $f $b) (kernel:form $type)) ((NaturalAt $a $_nat) (search:natural-left $f))
          (true (if (search:recurrence $a) true
                    (if (search:recurrence $b) true
                        (let (App $_g $z) (kernel:form $term) (search:recurrence $z)))))
          ($work (min $budget 4096)) ($_start (lean:allow $work "no-evidence"))
          ((AtPoint $evidence $r) (search:submitted-point $f $term))
          ($x (lean:from-kernel $a)) ($y (lean:from-kernel $b))
          (false (and (lean:identical $x $y) (lean:identical $x $r)))
          ($gap (if (and (== $evidence Bare) (or (lean:identical $x $r) (lean:identical $y $r)))
                    (search:product-gap Direct $x $y () $work)
                    (search:three-points $evidence $x $y $r $work))))
     (search:say $gap Finished $budget)))

; A definition may unfold to reflexivity. For a proof supplied by a
; theorem use the two actual indices of its type and send the typing.
(= (search:submitted-point $f $term)
   (case (collapse
           (let* (((Points $_x $r $op) (search:natural-points $f $term))
                  (true (if (== $op ("Eq" "refl")) true (search:diagonal (lean:from-kernel $term)))))
             (AtPoint Bare (lean:from-kernel $r))))
     (((cons $found ()) $found)
      (() (let* (((Typed $type $p) (lean:infer (lean:from-kernel $term)))
                 ((Spine $_f (Global ("Eq") ($_u) $_t $_r) ($a $x $y)) (lean:spine $type ()))
                 (true (lean:identical $a (lean:constant ("Nat") ())))
                 (true (lean:identical $x $y)))
            (AtPoint (By $p) $x))))))

(= (search:three-points $evidence $x $y $r $work)
   (let $side (|-> ($part) (if (== $evidence Bare) $part (From $part $evidence)))
     (case (collapse (search:product-gap ($side Witness) $r $y $x $work))
       (((cons $first ()) $first)
        (() (case (collapse (search:product-gap ($side Statement) $x $y $r $work))
              (((cons $second ()) $second)
               (() (search:product-gap ($side Other) $x $r $y $work)))))))))

; The recursor shape only proposes a trial. Its equation, the actual
; major and the multiplication method are checked independently.
(= (search:recurrence $e)
   (== (collapse (let* (((Spine $h ($_n $_step $_seed $_motive)) (kernel:spine $e))
                         ((Const $c $_ls) (kernel:form $h)))
                   (lean:get &lean:kernel-names $c)))
       (("Nat" "rec"))))

(= (search:product-gap $part $x $y $other $work)
   (let* ((false (lean:identical $x $y)) ($_start (lean:allow $work "no-evidence"))
          ($a (search:product-view $x))
          ($b (search:product-view $y))
          ((Gap $left $right) (search:product-order $a $b $work)))
     (if (== $part Direct) (Apart $left $right)
         (let (Typed $_t $p) (lean:check $other (lean:constant ("Nat") ()))
           (case (Pair $left $right)
             (((Pair (Multiple $law $i $j $k) (Exact $l))
               (Apart (Product $part $law $i $j $k) (Endpoint $l (By $p))))
              ((Pair (Exact $i) $_) (Apart (ExactAt $part $i) (Endpoint $right (By $p))))))))))

(= (search:product-view $e)
   (case (collapse (search:written-number $e))
     (((cons (Result $n $i) ()) (Number $n (Exact (By $i))))
      (() (search:factor $e)))))

; The smaller factor determines only the order of work. The proposed
; mismatch always includes an equation for the actual smaller result.
(= (search:product-order $a $b $work)
   (case (Pair $a $b)
     (((Pair (MultipleAt $m $_c $_x $_i) (MultipleAt $n $_d $_y $_j))
       (if (< $m $n) (search:reverse-gap (search:check-factor $b $a $work))
           (if (< $n $m) (search:check-factor $a $b $work) (empty))))
      ((Pair (MultipleAt $_k $_c $_x $_i) (Number $_n $_j)) (search:check-factor $a $b $work))
      ((Pair (Number $_m $_i) (MultipleAt $_k $_d $_y $_j))
       (search:reverse-gap (search:check-factor $b $a $work))))))

(= (search:reverse-gap (Gap $x $y)) (Gap $y $x))

(= (search:check-factor $candidate $other $work)
   (let* (((MultipleAt $k $_c $_x $proof) $candidate) (true (> $k 0))
          ((Number $n $right) (search:product-number $other $work)) (true (> $n 0)))
     (if (< $n $k) (Gap $proof $right)
         (let* ((true (< $k $n)) ((Number $m $left) (search:product-number $candidate $work))
                (false (== $m $n)))
           (Gap $left $right)))))

; Expanding a recurrence just to compare its result is optional and
; charged against a short turn. Never attempt a huge index this way.
(= (search:product-number $view $work)
   (case $view
     (((Number $_n $_proof) $view)
      ((MultipleAt $_k $count $e $_proof)
       (let* ((true (<= $count $work)) ($_start (lean:allow $work "no-evidence"))
              ((Result $n $p) (search:numeric-result $e)))
         (Number $n (Exact (By $p))))))))

; Expose one transparent abbreviation. The reader also opens the actual
; declaration and checks that the proof uses exactly this carrier and point.
(= (search:diagonal $v)
   (let* (((Spine $fn (Global $_name $_ls $_type (Definition $_h $_body)) ($a $x)) (lean:spine $v ()))
          ((Reduced $u $_t $_p) (lean:applied (lean:reduce $fn) ($a $x)))
          ((Spine $_g (Global ("Eq" "refl") $_us $_s $_role) ($b $y)) (lean:spine $u ()))
          (true (lean:identical $a $b)))
     (lean:identical $x $y)))

; A numeral may carry an instance argument. The literal slot proposes
; its value. Its own typed equation must establish that result.
(= (search:written-number $v)
   (let* (($k (case (lean:force $v)
                (((NatValue $n) $n)
                 ($_ (let* (((Spine $_op $_head ($a $literal $_inst)) (lean:spine $v ()))
                            (true (lean:identical $a (lean:constant ("Nat") ())))
                            ((NatValue $n) (lean:force $literal))) $n)))))
          ((Result $k $p) (search:numeric-result $v)))
     (Result $k $p)))

; Reduce the major to a numeral, expand its successor and take one
; authorized recursor step. Only the type of the recursive result is
; needed to specialize the open step and its observed factor.
(= (search:factor $z)
   (let* (((Spine $_fn (Global ("Nat" "rec") $_ls $_t (Recursor 3 0 $_form)) ($_m $_init $_step $index))
           (lean:spine $z ()))
          ((Result $count $idx) (search:written-number $index)) (true (< 0 $count))
          ((Some (Licensed $law $_names)) (lean:try (Family mul)))
          ($nat (lean:constant ("Nat") ())) ((App $f $index) (lean:force $z))
          ($major (lean:go-on (Reduced (NatValue $count) $nat $idx) (lean:expand-number $count)))
          ((Reduced $a $s $p) (lean:change-argument $f $index $major))
          ((Reduced $b $t $q) (lean:reduce $a)) ((App $partial $rec) (lean:force $b))
          ($v (lean:variable 0 $nat)) ((Factor $k $under $num) (search:open-factor $partial $v $nat))
          ((Typed $_a $j) (lean:check $rec $nat))
          ($product (lean:specialize (Under ($v) $under) ($j)))
          ($i (lean:specialize (Under ($v) $num) ($j)))
          ($eq (lean:join (Typed $s $p) (lean:join (Typed $t $q) (Typed $nat $product))))
          ((Typed $_nat $l) (lean:fit $eq $nat)))
     (MultipleAt $k $count $z (Multiple (By $law) (By $l) (By $i) (By $j)))))

; Prove the operator itself equal to multiplication. A modified instance
; or a step inspecting the recursive argument cannot obtain a factor
; merely from its spelling. Use a fresh variable throughout the search.
(= (search:open-factor $partial $v $nat)
   (let* (((Spine $_head (Lam $_dom $_body) ($_arg)) (lean:spine $partial ()))
          ((Reduced $value $t $p) (lean:reduce (App $partial $v)))
          ((App $left $y) (lean:force $value)) (true (lean:identical $y $v))
          ((App $op $x) (lean:force $left))
          ($mul (lean:constant ("Nat" "mul") ()))
          ($same (lean:apply-equation (lean:compare $op $mul) ($x $v)))
          ((Typed $_a $q) (lean:fit (lean:join (Typed $t $p) $same) $nat))
          ((Result $k $i) (search:numeric-result $x)))
     (Factor $k $q $i)))

; The short turn is a search policy. If it finds no separating
; evidence, restart ordinary comparison with the requested allowance.
(= (search:natural-observation (Value "thm" (Constant $_name $_us $type) $_term $_claims) $work)
   (let* (($_start (lean:allow $work "work-limit")) ($target (lean:from-kernel $type)))
     (case (lean:force $target)
       (((Pi $_domain $_body) (search:open-target $target () $work))
        ((App $_fn $_arg)
         (let* (((Spine $_eq $_op ($_a $x $y)) (lean:spine $target ()))
                ($apart (search:offsets $x $y "work-limit")))
           (search:say $apart Finished $work)))))))

; A full comparison of two containers can spend its allowance on
; parts irrelevant to the first observable difference. Give the
; ordinary proof the first turn. If that turn runs out, try a typed
; observation before giving the proof its full allowance.
(= (search:ordinary-value $goal $kind $info $e $claims $after $budget)
   (let* (($_hint (collapse (search:let-hint $info $e $claims)))
          ($natural (if (> $budget 4096) (collapse (search:natural-goal $goal)) ()))
          ($short (if (> $budget 65536) (collapse (search:observable $goal)) ()))
          ($first (if (== $natural (true)) 4096 (if (== $short (true)) 65536 $budget)))
          ($found (collapse (lean:declaration $kind $info $claims $first))))
     (case $found
       (((cons (Proofs $t $v $lets) ())
         (search:say (Proof (By $t) (By $v) $lets) $after $budget))
        (() (let* ((true (< $first $budget)) ("work-limit" (get-state &lean:phase)))
              (case (if (== $natural (true)) (collapse (search:natural-observation $goal $first))
                        (search:try-apart $after $goal))
                (((cons $result ()) $result)
                 (() (let* (($_again (lean:begin $budget))
                            ($_reset (collapse (search:let-hint $info $e $claims)))
                            ((Proofs $t $v $lets) (lean:declaration $kind $info $claims $budget)))
                       (search:say (Proof (By $t) (By $v) $lets) $after $budget)))))))))))

(= (search:observable (Value "thm" (Constant $_name $_us $type) $_term $_claims))
   (let $target (lean:from-kernel $type)
     (case (lean:force $target)
       (((Pi $_domain $_body) (let (Window $_bits) (search:window $target) true))
        ((App $_f $_arg)
         (let (Spine $_eq (Global ("Eq") $_ls $_t $_r) ($a $_x $_y)) (lean:spine $target ())
           (lean:identical $a (lean:statement () (quote ((at Array (0)) Nat))))))))))

; A finite view of an unbounded natural can lose the high bits.
; For a comparison of f n w x with f n w y against x == y, try
; two values differing at bit n*w. These parameters provide a
; candidate only. No property of f is assumed by the reader.
(= (search:window $target)
   (let* (((Pi $a $left) (lean:force $target))
          ($nat (lean:constant ("Nat") ())) (true (lean:identical $a $nat))
          ($x (lean:variable 0 $nat)) ((Pi $b $right) (lean:force ($left $x)))
          (true (lean:identical $b $nat)) ($y (lean:variable 1 $nat))
          ((Spine $_eq (Global ("Eq") $_ls $_t $_r) ($t $l $r)) (lean:spine ($right $y) ()))
          (true (lean:identical $t (lean:constant ("Bool") ()))))
     (search:view-width $x $y $l $r)))

; Strip a common calling context in lockstep. Only the two fresh
; variables, in order, may stand at the direct comparison.
(= (search:view-width $x $y $l $r)
   (let* (($_work (lean:charge 1))
          ((App $f $u) (lean:force $l)) ((App $g $v) (lean:force $r)))
     (if (lean:identical $f $g) (search:view-width $x $y $u $v)
         (let* (((Spine $_h (Global ("Nat" "beq") () $_ty $_role) ($m $n)) (lean:spine $r ()))
                (true (lean:identical $m $x)) (true (lean:identical $n $y))
                ((App $_test $arg) (lean:force $f))
                ((App $p $i) (lean:force $arg)) ((App $q $j) (lean:force $u))
                (true (lean:identical $i $x)) (true (lean:identical $j $y))
                (0 (lean:support $p)) (true (lean:identical $p $q))
                ((App $inner $width) (lean:force $p)) ((App $_fn $count) (lean:force $inner))
                ((Some (Reduced (NatValue $size) $_t $_p)) (lean:attempt 128 (Evaluate $count)))
                ((Some (Reduced (NatValue $unit) $_s $_q)) (lean:attempt 128 (Evaluate $width))))
           (search:bit-window $size $unit)))))

(= (search:bit-window $n $w)
   (let* (($left (get-state &lean:left))
          (true (> $n 0)) (true (> $w 0)) (true (<= $n $left)) (true (<= $w $left))
          ($bits (* $n $w)) (true (<= $bits $left)))
     (Window $bits)))

; The repeated binding already has its term in the reader's question.
; Reuse it for the search, with a proof based on the seed and the
; open step. No reader state is changed by this hint.
(= (search:pick-iteration $e (cons (Last $n $y) $tail))
   (if (== $e $y) (Last $n $y)
       (case $tail
         ((() (Last $n $y)) ($_ (search:pick-iteration $e $tail))))))

(= (search:iteration-hint $e $f $t $w $a)
   (let* (((Last $n $y) (search:pick-iteration $e (kernel:iterations $f $w)))
          ($type (lean:from-kernel $a))
          ((Typed $_a $p) (lean:check (lean:from-kernel $w) $type))
          ((Typed $_t $q) (lean:check (lean:from-kernel $f) (lean:from-kernel $t)))
          ($step (lean:save ("Repeated" $n) ($p $q))))
     (lean:put &lean:answers (TypeOf (lean:from-kernel $y)) (Typed $type $step))))

; Repeated closed bindings already have a let-free term at the reader.
; Reuse its shape for the identical reading of this declaration. The
; annotation claims and every proof step are still checked separately.
(= (search:let-hint $info $e (cons (Claim () $f $t) (cons (Claim () $w $a) $_)))
   (let* (((Marks 0 0 $_levels false) (kernel:marks $e))
          ((Signature $_name $keys $_type) (lean:signature $info))
          ($value (lean:child $info "value")) (true (lean:marked Let $value))
          ($u (lean:pending (Parameters $keys) () $value))
          (true (if (and (== $f $w) (== $t $a)) true (search:iteration-hint $e $f $t $w $a))))
     (lean:put &lean:forms $u (lean:force (lean:from-kernel $e)))))

; A failed search is inconclusive. Try to give the reader positive
; evidence of different result types or different values in a closed
; equality. If this also fails, preserve the original diagnostic.
(= (search:try-apart (Search $_line $budget) $goal)
   (let* (($phase (get-state &lean:phase))
          ($direct (collapse (search:apart $goal $budget $phase)))
          ($attempt (if (and (== $direct ()) (== $phase "value"))
                        (collapse (search:misfit $goal $budget)) $direct))
          ($_restore (change-state! &lean:phase $phase)))
     $attempt))
(= (search:apart (Value $_kind (Constant $_c $_ps $type) $value $_claims) $budget $phase)
   (let* (($_start (lean:allow $budget $phase)) ($target (lean:from-kernel $type)))
     (case (lean:force $target)
       (((Global $c $_us $_ct $_rr)
         (let* (((Typed $u $i) (lean:infer (lean:from-kernel $value)))
                ((Reduced $h $_a $j) (lean:ask (Whnf $u)))
                ((Global $d $_ls $_dt $_dr) (lean:force $h)) (false (== $c $d))
                ((Typed $_s $k) (lean:infer $target)))
           (search:say (Apart (ResultType (By $i) (By $j)) (ClaimedType (By $k))) Finished $budget)))
        ((Pi $_a $_b)
         (case (collapse (search:open-target $target () $budget))
           (((cons $result ()) $result)
            (() (let $_restart (lean:allow $budget $phase)
                  (search:closed-inputs $target $budget))))))
        ($_ (search:apart-numbers $target $budget $phase))))))

; A counterexample at a closed input can be much smaller than a
; comparison of two open programs. Try zero, false, a predicate, or
; projection onto one argument. For a single constructor, try its
; fields at the given indices. Every proposed argument and both
; observations need proof lines.
(= (search:sample $domain $body)
   (case (lean:force $domain)
     (((Global ("Nat") () $_a $_b) (NatValue 0))
      ((Global ("Bool") () $_c $_d) (lean:constant ("Bool" "false") ()))
      ((Pi $_e $_f)
       (case (collapse (search:predicate $domain))
         (((cons $test ()) (lean:statement () $test))
          (() (search:project-input $domain $body)))))
      ((App $_g $_x)
       (let (Spine $_head (Global $_family $_us $_type (FamilyOf ($ctor))) $_args) (lean:spine $domain ())
         (lean:index-constructor (lean:indexed-fields $ctor) $domain))))))

(= (search:predicate $type)
   (let* (($_work (lean:charge 1)) ((Pi $a $body) (lean:force $type))
          (true (lean:identical $a (lean:constant ("Nat") ()))) ($b ($body (NatValue 0))))
     (case (lean:force $b)
       (((Global ("Bool") () $_c $_d) (quote (fun x Nat (Nat.ble (lit 1) x))))
        ((Pi $_e $_f) (let $rest (search:predicate $b) (fun x Nat $rest)))))))

; In an equation f xs = f ys, f itself can be a quantified input.
; Try projecting a natural coordinate where xs and ys differ in
; syntax. Only the two checked applications at that same projection
; can witness a difference. The syntax test makes no decision.
(= (search:project-input $domain $body)
   (let* (($_work (lean:charge 1)) (0 (lean:support $domain))
          ($f (lean:variable 0 $domain))
          ((Spine $_eq (Global ("Eq") $_ls $_ty $_r) ($a $l $r)) (lean:spine ($body $f) ()))
          (true (lean:identical $a (lean:constant ("Nat") ())))
          ((Spine $_g $f $xs) (lean:spine $l ())) ((Spine $_h $f $ys) (lean:spine $r ()))
          ($n (size-atom $xs)) ($n (size-atom $ys)) ($_cost (lean:charge $n))
          ((Binders $vars $result) (lean:open-binders $domain 0 $n ()))
          ($n (size-atom $vars)) (true (lean:identical $result $a))
          ($v (search:coordinate $a $vars (reverse $xs) (reverse $ys))))
     (foldl-atom $vars $v $term $x (lean:abstract $x $term))))

; The telescope opens to a list in innermost-first order.
(= (search:coordinate $a $vars $xs $ys)
   (let* ((false (== $vars ())) (($v $vs) (decons-atom $vars))
          (($x $more) (decons-atom $xs)) (($y $rest) (decons-atom $ys)))
     (if (and (lean:identical $a (lean:type-of $v)) (== (lean:identical $x $y) false))
         $v (search:coordinate $a $vs $more $rest))))

(= (search:closed-inputs $target $budget)
   (case (collapse (let* (((Window $bits) (search:window $target))
                          ($_work (lean:charge $bits)) ($high (integer:shift-left 1 $bits)))
                     (search:at-inputs $target () ((NatValue 0) (NatValue $high)) $budget)))
     (((cons $result ()) $result)
      (() (let $_start (lean:allow $budget "no-evidence")
            (search:at-inputs $target () () $budget))))))

(= (search:at-inputs $t $args $samples $budget)
   (let $_work (lean:charge 1)
     (case (lean:force $t)
       (((Pi $domain $body)
         (let* (((Pick $x $more) (case $samples
                                   (((cons $hint $rest) (Pick $hint $rest))
                                    (() (Pick (search:sample $domain $body) ())))))
                ((Typed $_t $i) (lean:check $x $domain)))
           (search:at-inputs ($body $x) (cons-atom (By $i) $args) $more $budget)))
        ($_ (let* (((Spine $_eq (Global ("Eq") $_ls $_ty $_r) ($e $l $r)) (lean:spine $t ()))
                   ((Observed $j $k) (search:at-results $e $l $r $budget))
                   ($inputs (reverse $args)))
              (search:say (Apart (AtInputs $inputs (By $j)) (AtInputs $inputs (By $k))) Finished $budget)))))))

(= (search:at-results $e $l $r $budget)
   (case (lean:force $e)
     (((Global ("Nat") () $_t $_role)
       (let* (((Result $m $i) (search:numeric-result $l))
              ($_next (lean:allow $budget "no-evidence"))
              ((Result $n $j) (search:numeric-result $r))
              (false (== $m $n)))
         (Observed $i $j)))
      ((Global ("Bool") () $_t $_role)
       (let* (($bool (lean:constant ("Bool") ()))
              ((Reduced $v $a $p) (lean:ask (Whnf $l)))
              ((Global ("Bool" $head) () $_u $_w) (lean:force $v))
              ($other (case $head (("false" "true") ("true" "false"))))
              ((Typed $_s $i) (lean:fit (Typed $a $p) $bool))
              ($_next (lean:allow $budget "no-evidence"))
              ($w (lean:constant ("Bool" $other) ()))
              ((Typed $_b $j) (lean:fit (lean:compare $r $w) $bool)))
         (Observed $i $j))))))

; Follow a failing application. If both operands have types we may
; be able to show different inductive heads at the required and actual
; domains. The reader recovers the application from the original term.
; Inspect the argument before resynthesizing a whole partial call.
; This also keeps an independent late failure cheap on a second pass.
(= (search:misfit (Value $_kind $_constant $v $_claims) $budget)
   (let* (($_start (lean:allow $budget "value"))
          ($e (lean:from-kernel $v))
          ((Mismatch $vars $path $i $j $p $q) (search:misfit-under $e ()))
          ($is (lean:each (|-> ($x) (let (Local $_n $line) $x (By $line))) $vars)))
     (search:say (Apart (Domain $is (reverse $path) (By $i) (By $j))
                        (Operand (By $p) (By $q))) Finished $budget)))

(= (search:misfit-under $e $vars)
   (let $_work (lean:charge 1)
     (case (lean:force $e)
       (((Lam $d $b)
         (let $x (lean:variable (size-atom $vars) $d)
           (search:misfit-under ($b $x) (cons-atom $x $vars))))
        ($_ (search:misfit-at $e $vars ()))))))

(= (search:misfit-at $e $vars $path)
   (let* (($_work (lean:charge 1)) ((App $f $x) (lean:force $e)))
     (case (collapse (lean:infer $x))
       ((() (search:misfit-at $x $vars (cons-atom Arg $path)))
        ((cons (Typed $d $p) ())
         (case (collapse (lean:infer $f))
           ((() (search:misfit-at $f $vars (cons-atom Fn $path)))
            ((cons $fn ())
             (let* (((Typed (Pi $a $_) $i) (lean:head $fn))
                    ((Reduced $s $_l $j) (lean:ask (Whnf $a)))
                    ((Reduced $t $_m $q) (lean:ask (Whnf $d)))
                    ((Spine $_f (Global $c $_ls $_a $_u) $_is) (lean:spine $s ()))
                    ((Spine $_g (Global $g $_ms $_d $_v) $_js) (lean:spine $t ()))
                    (false (== $c $g)))
               (Mismatch $vars $path $i $j $p $q))))))))))

; Keep the actual variables as evidence. The reader opens the product
; and the supplied abstraction with these very same variables.
(= (search:open-target $t $vars $budget)
   (case (lean:force $t)
     (((Pi $domain $body)
       (let* (($_work (lean:charge 1)) ($x (lean:variable (size-atom $vars) $domain)))
         (search:open-target ($body $x) (cons-atom $x $vars) $budget)))
      ($_ (let* (((Spine $_eq (Global ("Eq") $_ls $_t $_r) ($e $l $r)) (lean:spine $t ()))
                 ($nat (lean:constant ("Nat") ())) (true (lean:identical $e $nat))
                 ($scope (lean:each (|-> ($v) (let (Local $_n $p) $v (By $p))) $vars))
                 ((Observation $head1 $arg1 $i) (search:open-normal $nat $scope $l))
                 ($_next (lean:allow $budget "no-evidence"))
                 ((Observation $head2 $arg2 $j) (search:open-normal $nat $scope $r))
                 (false (if (== $head1 $head2) (lean:identical $arg1 $arg2) false)))
            (search:say (Apart $i $j) Finished $budget))))))

(= (search:open-normal $a $scope $e)
   (let* (($initial (case (collapse (search:substitute-iteration $e))
                     (((cons $red ()) $red)
                      ($_ (let (Typed $t $p) (lean:infer $e) (Reduced $e $t $p))))))
          ((Reduced $v $_u $_i) $initial)
          ($result (if (== (lean:motion $v) Stuck) $initial (lean:go-on $initial (lean:ask (Whnf $v)))))
          ((Reduced $w $s $j) $result)
          ((App $f $arg) (lean:force $w)) ((Proj $owner $field $_obj) (lean:force $f))
          ((Typed $_a $k) (lean:fit (Typed $s $j) $a))
          ((Reduced $observed $ty $step) (search:head-equation $arg))
          ((Typed $_b $h) (lean:fit (Typed $ty $step) $a)))
     (Observation (Field $owner $field) $observed (At $scope (By $k) (By $h)))))

(= (search:substitute-iteration $e)
   (let $_work (lean:charge 1)
     (case (lean:force $e)
       (((Global $_c () $_t (Definition $_h $_v)) (search:iteration $e))
        ((App $f $x)
         (case (collapse (search:substitute-iteration $x))
           (((cons $r ()) (lean:change-argument $f $x $r))
            (() (lean:applied (search:substitute-iteration $f) ($x))))))))))
(= (search:apart-numbers $target $budget $phase)
   (let (Spine $_f (Global ("Eq") $_ls $_t $_r) ($a $x $y)) (lean:spine $target ())
     (case (lean:force $a)
       (((Global $name () $_u $_role) (search:apart-literal $name $x $y $budget $phase))
        ((App $_f2 $_n) (search:array-view $a $x $y $budget))))))

; A difference at the first natural entry separates the arrays. The
; observer is just a typed function. A shared default can at most lose
; a witness when one array is empty.
(= (search:array-view $a $x $y $budget)
   (let* (($carrier (quote ((at Array (0)) Nat)))
          (true (lean:identical $a (lean:statement () $carrier)))
          ((Typed $_u $i) (lean:check $x $a)) ((Typed $_v $j) (lean:check $y $a))
          ($head (quote ((at List.rec (1 0)) Nat (fun xs ((at List (0)) Nat) Nat) (lit 0)
                   (fun h Nat (fun rest ((at List (0)) Nat) (fun ih Nat h))) (proj Array 0 s))))
          ($f (lean:statement () (quote (fun s $carrier $head))))
          ($type (lean:statement () (quote (all s $carrier Nat))))
          ((Typed $_t $p) (lean:check $f $type))
          ((Result $m $u) (search:numeric-result (App $f $x)))
          ($_restart (lean:allow $budget "no-evidence"))
          ((Result $n $v) (search:numeric-result (App $f $y)))
          (false (== $m $n)))
     (search:say (Apart (View (By $p) (By $i) (By $u)) (View (By $p) (By $j) (By $v))) Finished $budget)))

(= (search:apart-literal $name $x $y $budget $phase)
     (case $name
       ((("Nat")
         (let $apart (case (collapse (search:offsets $x $y $phase))
                       (((cons $w ()) $w)
                        ($_ (let* (($_restart (lean:allow $budget $phase)) ($left (search:measure $x))
                                   ($_next (lean:allow $budget $phase)) ($right (search:measure $y)))
                              (Apart $left $right)))))
           (search:say $apart Finished $budget)))
        (("Bool") (search:bool-target $x $y $budget))
        (("ByteArray") (search:view-pair ByteArray s $x $y $budget))
        (("String") (search:view-pair String (quote (proj String 0 s)) $x $y $budget)))))

; A closed observation still needs both typed equations. Only the
; receiver may decide whether their endpoints separate.
(= (search:bool-target $x $y $work)
   (let* (($type (lean:constant ("Bool") ()))
          ((Reduced $u $a $p) (search:head-equation $x))
          ((Typed $_s $j) (lean:fit (Typed $a $p) $type))
          ($_next (lean:allow $work "no-evidence"))
          ((Reduced $v $b $q) (search:head-equation $y))
          ((Typed $_t $k) (lean:fit (Typed $b $q) $type)))
     (search:say (Apart (AtInputs () (By $j)) (AtInputs () (By $k))) Finished $work)))

; If normalization exhausted its allowance, try exposing just the
; additions and evaluating their second arguments. A common prefix
; must be checked again by the reader.
(= (search:offsets $x $y $phase)
   (let* ((true (== $phase "work-limit"))
          ((Reduced $l $tl $pl) (search:to-add $x))
          ((Reduced $r $tr $pr) (search:to-add $y))
          ((Spine $_f $_op ($m $u)) (lean:spine $l ()))
          ((Spine $_g $_other ($n $v)) (lean:spine $r ()))
          (true (lean:identical $m $n))
          ((Some (Licensed $law $_env)) (lean:try (Family add)))
          ($a (lean:constant ("Nat") ()))
          ((Typed $_a $i) (lean:fit (Typed $tl $pl) $a))
          ((Typed $_b $k) (lean:fit (Typed $tr $pr) $a))
          ((Result $p $j) (search:numeric-result $u))
          ((Result $q $h) (search:numeric-result $v))
          (false (== $p $q)))
     (Apart (Offset (By $law) (By $i) (By $j)) (Offset (By $law) (By $k) (By $h)))))

(= (search:to-add $e)
   (let* (($_work (lean:charge 1)) ((Spine $_f $head $_args) (lean:spine $e ())))
     (case $head
       (((Global ("Nat" "add") () $_type $_rule)
         (let (Typed $t $p) (lean:infer $e) (Reduced $e $t $p)))
        ($_ (let (Reduced $v $a $i) (lean:reduce $e)
              (lean:go-on (Reduced $v $a $i) (search:to-add $v))))))))

; A common function on two strings or byte arrays can witness different
; contents. The projection paths, list eliminator and sentinel are proposals,
; and the reader checks the function and each application in the file.
; Older exports can expose the same representation through definitions
; even when there are no byte literals or declared projection flags.
(= (search:view-pair $carrier $bytes $x $y $budget)
   (let* (($a (lean:statement () $carrier))
          ((Typed $_u $i) (lean:check $x $a)) ((Typed $_v $j) (lean:check $y $a))
          ($list (quote (proj Array 0 (proj ByteArray 0 $bytes))))
          ($apart (search:view-list $carrier $list $x $y $i $j)))
     (search:say $apart Finished $budget)))
(= (search:view-list $carrier $list $x $y $i $j)
   (let* (($_work (lean:charge 1))
          ($head (quote ((at List.rec (1 0)) UInt8 (fun xs ((at List (0)) UInt8) Nat) (lit 256)
                         (fun h UInt8 (fun tl ((at List (0)) UInt8)
                           (fun ih Nat (proj Fin 0 (proj BitVec 0 (proj UInt8 0 h)))))) $list)))
          ($f (lean:statement () (quote (fun s $carrier $head))))
          ($type (lean:statement () (quote (all s $carrier Nat))))
          ((Typed $_t $p) (lean:check $f $type))
          ((Result $m $u) (search:numeric-result (App $f $x)))
          ((Result $n $v) (search:numeric-result (App $f $y))))
     (if (== $m $n)
         (let* ((true (< $m 256))
                ($tail (quote ((at List.rec (1 0)) UInt8
                               (fun xs ((at List (0)) UInt8) ((at List (0)) UInt8))
                               ((at List.nil (0)) UInt8)
                               (fun h UInt8 (fun tl ((at List (0)) UInt8)
                                  (fun ih ((at List (0)) UInt8) tl))) $list))))
           (search:view-list $carrier $tail $x $y $i $j))
         (Apart (View (By $p) (By $i) (By $u)) (View (By $p) (By $j) (By $v))))))
; A declaration can use an arithmetic name with a different body.
; When evaluation has no result, try one ordinary typed contraction.
; A depleted allowance supplies neither a result nor a second attempt.
(= (search:literal-equation $e)
   (case (lean:try (Evaluate $e))
     (((Some $answer) $answer) (None (lean:evaluate-next $e)))))

(= (search:numeric-result $e)
   (let* (((Reduced (NatValue $n) $t $p) (search:literal-equation $e))
          ((Typed $_u $q) (lean:fit (Typed $t $p) (lean:constant ("Nat") ()))))
     (Result $n $q)))
; Recognize an application only by exhibiting the base and step
; equations. In particular neither the name nor sample values suffice.
(= (search:iteration $e)
   (let* (((Global $_c () $_f (Definition $_height $_value)) (lean:force $e))
          ((Reduced $v $type $p) (lean:reduce $e))
          ((Spine $g (Global $_name () $_t (Definition $_h $_def)) ($n $x)) (lean:spine $v ())))
     (lean:go-on (Reduced $v $type $p) (search:iteration-at $g $n $x))))

(= (search:iteration-at $g $height $arg)
   (let* (($nat (lean:constant ("Nat") ())) ($x (lean:variable 0 $nat)) ($m (lean:variable 1 $nat))
          ((Some (Licensed $license $_names)) (lean:try (Family add)))
          ((Typed $_fn $i) (lean:infer $g))
          ($start (App (App $g (NatValue 0)) $x))
          ($shift (search:to-add $start)) ((Reduced $sum $_st $_sp) $shift)
          ((Spine $add $_h ($y $b)) (lean:spine $sum ())) (true (lean:identical $x $y))
          ((Result $d $q) (search:numeric-result $b))
          ($changed (lean:change-argument (App $add $y) $b (Reduced (NatValue $d) $nat $q)))
          ((Typed $_a $base) (lean:fit (lean:join (lean:typed-reduction $shift) (lean:typed-reduction $changed)) $nat))
          ($next (App (App $g (App (lean:constant ("Nat" "succ") ()) $m)) $x))
          ($gm (App $g $m)) ($twice (App $gm (App $gm $x)))
          ((Typed $_r $step) (lean:fit (lean:compare $next $twice) $nat))
          ((Result $n $j) (search:numeric-result $height))
          ((Result $z $k) (search:numeric-result $arg))
          ($_pay (lean:charge (integer:shift-right $n 6)))
          ($amount (if (== $d 0) 0 (integer:shift-left $d $n)))
          ($proof (lean:save ("IterAdd" $amount) ($license $i $base $step $j $k))))
     (Reduced (NatValue (+ $z $amount)) $nat $proof)))

(= (search:measure $e)
   (case (collapse (lean:get &lean:answers (Evaluate $e)))
     ((((Reduced (NatValue $_n) $_t $p)) (Exact (By $p)))
      ($_ (case (collapse (search:bits $e))
            ((($bound) $bound)
             (() (case (collapse (search:iteration $e))
                   (((cons (Reduced $_v $_a $q) ()) (Exact (By $q)))
                    ($_ (let (Result $_n $p) (search:numeric-result $e) (Exact (By $p)))))))))))))

; A large power may have no materialized value. Reuse the already
; established equations of its operands and the proof of its laws.
(= (search:bits $e)
   (let* (((Spine $_f (Global ("Nat" $name) () $_type $_role) ($x $y)) (lean:spine $e ()))
          ((Operation $_op 2 $_first $family) (lean:operation $name))
          (true (is-member $family (pow shiftLeft)))
          ((Licensed $license $_names) (lean:get &lean:answers (Family $family)))
          ((Reduced (NatValue $m) $_u $i) (lean:ask (Evaluate $x)))
          (true (>= $m (if (== $family pow) 2 1)))
          ((Reduced (NatValue $_n) $_v $j) (lean:ask (Evaluate $y))))
     (LowerBits (By $license) (By $i) (By $j))))

(= (witness:next (Within $line $budget) $goal)
   (case $goal
     (((Generated $_facts $claims)
       (let* (($lets (lean:prove-claims $claims $budget))
              ((JsonObject ((JsonPair $_kind $info))) (search:record (- $line 1)))
              (true (lean:block $info)))
         (search:say (Proof () () $lets) (Search $line $budget) $budget)))
      ($_ (let $fields (lean:prove-block $goal $budget)
            (search:say $fields (Within $line $budget) $budget))))))

(= (witness:next (Saying $i $n $after) $_goal)
   (let* (($witness (search:take $i $n)) ($next (+ $i 1)))
     (if (== $i $n) (Next $witness $after) (Next $witness (Saying $next $n $after)))))

; The direct checker consumes a declaration's records in their issue
; order. Keep the records in pages, so the state only retains pages
; that still contain an unread record. Each step stores its rule
; directly. The few other messages retain their tag and payload.
(= (search:open-pages $i)
   (change-state! &search:queue (Writing (integer:shift-right $i 14) (new-space) ())))

(= (search:put $i $record)
   (let* (((Writing $n $page $past) (get-state &search:queue))
          ($number (integer:shift-right $i 14))
          ($current (if (== $number $n) $page
                        (let* (($next (new-space)) ($before (cons-atom $page $past))
                               ($_move (change-state! &search:queue (Writing $number $next $before))))
                          $next))))
     (case $record
       (((Step $step) (add-atom $current (Entry $i $step)))
        ($_ (add-atom $current (Entry $i (Message $record))))))))

(= (search:print $record)
   (let* (($n (get-state &lean:line)) ($_store (search:put $n $record))
          ($_next (change-state! &lean:line (+ $n 1))))
     $n))

(= (search:finish-pages)
   (let (Writing $_index $last $past) (get-state &search:queue)
     (change-state! &search:queue (reverse (cons-atom $last $past)))))

(= (search:take $i $last)
   (let* (($pages (get-state &search:queue)) ($page (car-atom $pages))
          ($record (match $page (Entry $i $v) $v))
          ($_drop (if (or (== $i $last) (== (% $i 16384) 16383))
                      (let $_ (remove-atom $page (Entry $_index $_step))
                        (change-state! &search:queue (cdr-atom $pages))) true)))
     (case $record
       (((Message $answer) $answer)
        ($_ (Step $record))))))

; Say the steps of the proofs in an answer, and then the answer with the numbers of their
; lines. Each step is said once, as long as the tables last.
(= (search:say $answer $after $budget)
   (let* (($i (get-state &lean:line)) ($_lines (search:open-pages $i))
          ($_left (lean:allow $budget "no-evidence")) ($_prepare (search:prepare $after))
          ($last (search:in-lines $answer))
          ($n (get-state &lean:line)) ($_last (search:put $n $last))
          ($_ready (search:finish-pages)) ($_release (search:retire $after)))
     (witness:next (Saying $i $n $after) ())))

; A completed declaration has no more addresses to translate. Its
; numeric lines stand on their own. Retire the same tables that
; lean:begin would retire at the next declaration, before the checker
; reads those lines. Keep them through an unfinished inductive block.
(= (search:retiring $after)
   (case $after
     ((Finished (> (get-state &lean:next) 600000))
      ((Search $_line $_budget) (> (get-state &lean:next) 600000))
      ($_ false))))

; Issuing the lines uses addresses to look up steps. Once the proof
; has been found, the reverse index for compound steps can go first.
; A leaf still has its original address, as do all the step records.
(= (search:prepare $after)
   (if (search:retiring $after)
       (lean:recycle (&lean:addresses &lean:operators &lean:replaced &lean:uses &lean:readbacks))
       true))

(= (search:retire $after)
   (if (search:retiring $after) (lean:reset-proof) true))

(= (search:in-lines $x)
   (case $x
     (((By $p) (writer:line () $p))
      ($_ (if (== (get-metatype $x) Expression) (lean:each search:in-lines $x) $x)))))

; The reader installs all four quotient constants when it accepts the
; type. Each later explicit descriptor is still checked by the reader.
; Mirror that package once, even for an export that omits its other
; records. An ordinary constant with the same spelling cannot enable it.
(= (search:quotient $record)
   (let* (($kind (lean:field $record "kind"))
          ($owner (kernel:at "quot" "type")) ($part (kernel:at "quot" $kind))
          ($part (kernel:at "in" (lean:field $record "name"))))
     (if (== $kind "type")
         (let* (($owner $part) (true (lean:quotient $record))
                (true (search:quotient-part "ctor" ("Quot" "mk") (u)))
                (true (search:quotient-part "lift" ("Quot" "lift") (u v))))
           (search:quotient-part "ind" ("Quot" "ind") (u)))
         true)))

; A reference into a library statement reads its universe slots in
; declaration order and uses the same opening operation as a file term.
(= (search:quotient-part $kind $name $keys)
   (let* (($arity (size-atom $keys)) (($arity $term) (library:statement $name))
          ($slots (lean:each (|-> ($k) (UName $k)) $keys))
          ($ref (Ref (Statement $keys $term) (Reads () $slots) ())))
     (lean:quotient-part $kind $name $keys $ref)))

; ---- The file. Read on to the next declaration that has to be proved.
(= (search:read $line)
   (let $next (+ $line 1)
     (case (search:record $line)
       (((JsonObject ((JsonPair "quot" $info)))
         (let true (search:quotient $info) (search:read $next)))
        ((JsonObject ((JsonPair $kind $info))) (Declared-by $kind $info $next))
        ((JsonObject ($a $b))
         (let* ((true (lean:node $a $b)) ($_name (search:name $a $b))) (search:read $next)))))))

; Reading advances through the export. Keep the current page until
; the next one is requested. The declaration of an inductive block
; is still available when its final generated goal is handled.
(= (search:load $i $lines $left $page $past)
   (case $lines
     ((() (change-state! &search:input (InputPage 0 (reverse (cons-atom $page $past)))))
      ((cons $line $rest)
       (if (== $left 0)
           (search:load $i $lines 16384 (new-space) (cons-atom $page $past))
           (let $_stored (add-atom $page (Line $i $line))
             (search:load (+ $i 1) $rest (- $left 1) $page $past)))))))

(= (search:record $i)
   (let* (((InputPage $n $pages) (get-state &search:input))
          ($number (integer:shift-right $i 14))
          ($remaining (if (== $n $number) $pages
                          (let* ((true (== (+ $n 1) $number)) ($after (cdr-atom $pages))
                                 ($_release (remove-atom (car-atom $pages) (Line $_id $_text)))
                                 ($_advance (change-state! &search:input (InputPage $number $after))))
                            $after)))
          ($page (car-atom $remaining)) ($text (match $page (Line $i $value) $value)))
     (json:parse $text)))


; The kernel calls a name by a number of its own, and hears of it by its number in the file.
(= (search:name (JsonPair $k $u) (JsonPair $m $v))
   (if (== $k "in") (search:note-name $u) (if (== $m "in") (search:note-name $v) true)))
(= (search:note-name $id)
   (let* (($n (kernel:at "in" $id)) ($parts (lean:get &lean:names $id)))
     (if (== (collapse (lean:get &lean:kernel-names $n)) ())
         (let $_ (lean:add &lean:kernel-names $n $parts) (lean:add &lean:name-ids $parts $id))
         true)))

(= (writer:substitute $law $inputs) (lean:save ("Substitute") (cons-atom $law $inputs)))

; ---- The steps of a proof as the kernel hears them. A line holds in every scope that
; contains its own, so no scope is said.
(= (writer:line $_scope $premise)
   (case $premise
     (((Under $_xs $p) (lean:the &lean:said $p))
      ($_ (lean:the &lean:said $premise)))))

(= (lean:make &lean:said $address)
   (let (Step $rule $premises) (lean:get &lean:steps $address)
     (case $rule
       ((("NatLit" $n) (search:there-and-back ("NatExpand" $n)))
        (("StrLit" $s) (search:there-and-back ("StrExpand" $s)))
        (("NatOp" $_op $ns) (search:integer-step $address $ns $premises))
        (("Family" $kind $_keys)
         (let $is (lean:lines () (reverse $premises)) (search:print (Laws $kind $is))))
        ($_ (let* (($is (lean:lines () $premises))
                   ($step (search:step $rule $premises $is)))
              (search:print (Step $step))))))))

; A result is available as a hint only once its own line has been
; issued. Each use still asks the reader to check an ordinary equation.
(= (search:integer-step $address $ns $premises)
   (let* (($is (lean:lines () $premises))
          ($i (car-atom $is)) ($ms (reverse $ns))
          ($operands (lean:each search:operand $ms))
          ($step (if (search:inline-all $operands) (Compute $i $ms)
                     (ComputeFrom $i $operands)))
          ($line (search:print (Step $step)))
          ($_register (case (collapse (lean:get &lean:numerals $address))
                        ((($n) (let $_ (collapse (lean:put &search:numbers $n $line)) true))
                         (() true)))))
     $line))

(= (search:inline-all $operands)
   (if (== $operands ()) true
       (if (search:inline (car-atom $operands)) (search:inline-all (cdr-atom $operands)) false)))

(= (search:inline $operand)
   (case $operand (((Literal $_n) true) ($_ false))))

; References are resolved through the ordinary proof writer. The
; producing step is issued first even if another branch needs it.
(= (writer:register $n $address) (Register $n (AtResult $address)))
(= (search:operand $value)
   (case $value
     (((AtResult $address) (Result (writer:line () $address)))
      ((BeforeResult $address) (Predecessor (writer:line () $address)))
      ($_ (search:number-operand $value)))))

(= (search:number-operand $n)
   (if (< $n 4294967296) (Literal $n)
       (case (collapse (lean:get &search:numbers $n))
         ((($i) (Result $i))
          (() (case (collapse (lean:get &search:numbers (+ $n 1)))
                ((($j) (Predecessor $j))
                 (() (Literal $n)))))))))

(= (search:successor $n)
   (let $item (search:operand $n)
     (if (search:inline $item) (Successor $n) (SuccessorFrom $item))))

; A literal is typed by its equation, there and back.
(= (search:there-and-back $expansion)
   (let* (($p (lean:save $expansion ())) ($q (lean:save ("Symm") ($p))))
     (writer:line () (lean:save ("Trans") ($p $q)))))

(= (search:instantiate $head $premises $is)
   (let* (((Under $xs $_p) (car-atom $premises)) ($vs (lean:each search:variable $xs))
          ($i (car-atom $is)) ($js (reverse (cdr-atom $is))))
     ($head $vs $i $js)))

(= (search:step $rule $premises $is)
   (case $rule
     ((("App") (cons-atom App $is))
      (("IterAdd" $amount) (cons-atom IterAdd (cons-atom $amount $is)))
      (("Repeated" $n) (cons-atom Repeated (cons-atom $n $is)))
      (("Symm") (cons-atom Symm $is))
      (("Trans") (cons-atom Trans $is))
      (("Conv") (cons-atom Conv $is))
      (("Eta") (cons-atom Eta $is))
      (("ProofIrrel") (cons-atom Irrelevant $is))
      (("StructEta") (cons-atom Rebuild $is))
      (("Lam") (search:bind Lam $premises $is))
      (("Pi") (search:bind Pi $premises $is))
      ((Assume $n $a) (let $i (writer:line () (lean:as-type $a)) (Var $n $i)))
      (("ConstEq" $c $us $vs)
       (let* (($n (lean:get &lean:name-ids $c)) ($ls (lean:each search:level $us))
              ($ms (lean:each search:level $vs)))
         (Const $n $ls $ms)))
      (("SortEq" $u $v) (let* (($l (search:level $u)) ($m (search:level $v))) (Sort $l $m)))
      (("DefEq" $c $k $us)
       (let* (($n (lean:get &lean:name-ids $c)) ($ls (lean:each search:level $us))
              ($at (if (== $k ()) 0 (lean:get &lean:name-ids $k))))
         (Equation $n $at $ls)))
      (("Betas") (search:instantiate Beta $premises $is))
      (("Substitute") (search:instantiate Substitute $premises $is))
      (("ProjEq" $f)
       (let* (($i (index-atom $is 0)) ($j (index-atom $is 1))
              ((Split $_ij $rest) (lean:split 2 $is))
              ((Split $ks $end) (lean:split (- (size-atom $rest) 1) $rest)) ($k (car-atom $end)))
         (Field $f $i $j $ks $k)))
      (("Octets" $xs) (Octets $xs (car-atom $is)))
      (("ByteData") (cons-atom ByteData $is))
      (("TextData") (cons-atom TextData $is))
      (("ProjBeta")
       (let* (($i (index-atom $is 0)) ($j (index-atom $is 1))
              ((Split $_ij $ks) (lean:split 2 $is)))
         (Project $i $j $ks)))
      (("NatExpand" $n) (search:successor $n))
      (("StrExpand" $s)
       (let* (((Reduced $v $t $_p) (lean:expand-string $s)) ((Typed $_t $q) (lean:fit (search:literal-type $v) $t))
              ($i (writer:line () $q))
              ($codes (foldl-atom (str:codepoint-values $s) () $xs $x (append $xs ($x)))))
         (Characters $codes $i))))))

; The expansion of a string justifies its literal. A cached typing of
; a list cell can come from specializing a function at that very
; literal. Derive the applications from their leaves so that issuing
; the expansion never asks for the literal it is meant to justify.
(= (search:literal-type $e)
   (case $e
     (((App $f $x)
       (let* (((Typed (Pi $a $b) $i) (lean:head (search:literal-type $f)))
              ((Typed $_a $j) (lean:fit (search:literal-type $x) $a)))
         (Typed ($b $x) (lean:save ("App") ($i $j)))))
      ($_ (lean:infer $e)))))

(= (search:bind $head ($_p (Under ($x) $_q)) ($i $j))
   (let $v (search:variable $x) (Bind $head $v $i $j)))
(= (search:variable (Local $_n $step)) (writer:line () $step))

(= (search:level $l)
   (case $l
     (((lean:zero) Zero)
      ((lean:param $i) (Param $i))
      ((lean:succ $u) (let $a (search:level $u) (Succ $a)))
      ((lean:max $u $v) (let* (($a (search:level $u)) ($b (search:level $v))) (Max $a $b)))
      ((lean:imax $u $v) (let* (($a (search:level $u)) ($b (search:level $v))) (IMax $a $b))))))

; ---- What this reader wants proved: that every declared type has a sort, and what it says
; itself that the lets claim.
(= (writer:joint-projections) true)

(= (writer:tables) (&lean:said &lean:node-variables &lean:node-scopes &search:numbers))
(= (writer:formation $t $budget)
   (let $_ (lean:allow $budget "formation") (lean:as-type $t)))
(= (writer:lets $_us $_refs $claims $budget) (lean:prove-claims $claims $budget))

; ---- The whole program for the file PATH, with proofs that are found within BUDGET. If it is
; ALOUD, then what it says is written down, one thing on each line, and can be replayed.
(= (search:main $path $budget $aloud) (search:main-with "open" $path $budget $aloud))
(= (search:main-with $policy $path $budget $aloud)
   (check:say (collapse (catch (search:run $policy $path $budget $aloud)))))

; The verdict of the driver. If a proof is not found, the search says before it where it stopped.
(= (search:run $policy $path $budget $aloud)
   (case (check:file $path)
     (((Lines $lines)
       (let* (($_begin (search:source $lines))
              ($verdict (check:with-policy $policy $lines (Found $aloud (Search 1 $budget)))))
         (case $verdict
           (((Unproved $n $kind $name)
             (let* (($phase (get-state &lean:phase)) ($_said (println! (Stopped $phase))))
               $verdict))
            ($_ $verdict)))))
      ($unread (Refused 0 $unread)))))

(= (search:source $lines)
   (let* (($_tables (lean:source)) ($_names (lean:renew (&lean:kernel-names &lean:name-ids)))
          ($_line (change-state! &lean:line 0))
          ($_none (change-state! &search:input ())))
     (search:load 0 $lines 16384 (new-space) ())))

; A search with no answer may still find a counterexample. An evaluator
; exception must reach the file boundary, even during a secondary search.
; Catching it here would turn a resource failure into a missing witness.
(= (witness:next (Found $aloud $state) $goal)
   (let* (($answer (collapse (witness:next $state $goal)))
          ((cons (Next $witness $rest) ()) (if (== $answer ()) (search:try-apart $state $goal) $answer))
          ($_said (if $aloud (println! $witness) true)))
     (Next $witness
       (case $rest
         (((Saying $i $last $after) (Published $aloud $i $last $after))
          ($_ (Found $aloud $rest)))))))

; A detached declaration has no more questions for the finder. Read
; exactly one message until the next search state is reached. Keep
; the singleton check on the page lookup.
(= (witness:next (Published $aloud $i $last $after) $_goal)
   (let* (((cons $witness ()) (collapse (search:take $i $last)))
          ($_said (if $aloud (println! $witness) true)))
     (Next $witness (if (== $i $last) (Found $aloud $after)
                        (Published $aloud (+ $i 1) $last $after)))))
