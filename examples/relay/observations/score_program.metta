; Interpret ordinary Nat expressions under a telescope of arguments.
; The two-piece observation below additionally checks when one total
; suffices. The receiving program still decides whether it may share.
!(include "measure_receiver.metta")
!(import! &self develop (develop auto equation-scope))
!(import! &self family-equations (tel:cut tel:fresh tel:forall tel:discharge tel:clause tel:clauses tel:slots tel:apply))
!(import! &self family)
!(import! &self numerals)

; The arithmetic is an ordinary program. The development reads each
; recursive function and verifies its connection to the stated laws.
(: plus (-> Nat Nat Nat))
(= (plus zero $n) $n)
(= (plus (succ $m) $n) (succ (plus $m $n)))

(: times (-> Nat Nat Nat))
(= (times zero $n) zero)
(= (times (succ $m) $n) (plus $n (times $m $n)))

!(bind! &arithmetic (quote (
  (known Nat)
  (existing plus)
  (theorem plus-zero (m : Nat) (== (plus m zero) m) (induction m))
  (theorem plus-succ (m n : Nat) (== (plus m (succ n)) (succ (plus m n))) (induction m))
  (theorem plus-comm (m n : Nat) (== (plus m n) (plus n m))
    (induction m) (using plus-zero plus-succ))
  (theorem plus-assoc (k m n : Nat)
    (== (plus (plus k m) n) (plus k (plus m n))) (induction k))
  (existing times)
  (theorem times-over-plus (k m n : Nat)
    (== (times (plus k m) n) (plus (times k n) (times m n))) (induction k) (using plus-assoc))
  (theorem plus-swap (m n k : Nat)
     (== (plus m (plus n k)) (plus n (plus m k)))
     (induction m) (using plus-succ))
  (theorem times-zero (m : Nat) (== (times m zero) zero) (induction m))
  (theorem times-succ (m n : Nat)
     (== (times m (succ n)) (plus m (times m n)))
     (induction m) (using plus-assoc plus-comm plus-swap))
  (theorem times-comm (m n : Nat)
     (== (times m n) (times n m)) (induction m) (using times-zero times-succ))
  (theorem times-add-right (l m n : Nat)
     (== (times l (plus m n)) (plus (times l m) (times l n)))
     (induction l) (using plus-assoc plus-swap plus-comm)))))

(= (plan:book $sp $rows)
   (develop $sp (union-atom &arithmetic $rows) Context))

(= (plan:theorems)
   (union-atom (reading:additions) (quote (
          (plus-assoc "additionAssociates" "Measure.assoc")
          (times-over-plus "distribute" "Measure.distribute")
          (plus-swap "swap" "Measure.swap")
          (times-zero "productZero" "Measure.timesZero")
          (times-succ "productSucc" "Measure.timesSucc")
          (times-comm "productCommutes" "Measure.timesComm")
          (times-add-right "distributeRight" "Measure.distributeRight")))))

(= (plan:proof $book $goal $fuel)
   (let* (($job (auto &self $book $goal))
          ($page (take $job 1 $fuel))
          ($_ (work:cancel $job)))
     $page))


(= (plan:types $n)
   (map-atom (range-atom 0 $n) $i (tel:cut (tel:fresh $i) Nat)))

; Read every argument exactly once, in telescope order. Only the
; two-slot case can be used to replace a score of a split.
(= (plan:equation $claim)
   (let* (((Equation $types $lhs $rhs) (equation-scope $claim))
          ($n (size-atom $types))
          (True (and (> $n 0) (== $types (plan:types $n))))
          ((Children $call) (scope:view $lhs))
          ((Leaf $f) (scope:view (car-atom $call)))
          ((Children $slots) (scope:view (tel:slots $n)))
          (True (== (cdr-atom $call) (cdr-atom $slots))))
     (Function $f $n $rhs)))
(= (plan:request $claim)
   (case (plan:equation $claim)
     (((Function $f 2 $rhs) (Request $f $rhs))
      (Empty (plan:traversal-request $claim))
      ($_ (empty)))))

; A list observation can use the length alone or the complete input.
; Reconstruct both sides under the same slots. Repeated pattern names
; across lets would introduce fresh bindings.
(= (plan:traversal-request $claim)
   (let (Equation $types $lhs $rhs) (equation-scope $claim)
     (case $types
       ((((Contextual 0 Numbers))
          (let* (((Children ($op $x)) (scope:view $lhs))
                 ((Leaf $f) (scope:view $op))
                 ((Bound 0) (scope:view $x))
                 ((Children ($by $arg)) (scope:view $rhs))
                 ((Leaf $g) (scope:view $by))
                 ((Children ($length $inner)) (scope:view $arg))
                 (True (== $x $inner))
                 ((Leaf $len) (scope:view $length)))
            (Request (OnLists $f) (ByLength $g $len))))
        (((Contextual 0 Numbers) (Contextual 1 (lam Numbers)))
          (let* (((Children ($op $arg)) (scope:view $lhs))
                 ((Leaf $f) (scope:view $op))
                 ((Children ($head $_r $_l)) (scope:view $arg))
                 ((Leaf $join) (scope:view $head))
                 ($xs (tel:fresh 2)) (($a $b) $xs)
                 (True (== $lhs (tel:cut $xs (quote ($f ($join $b $a))))))
                 (True (== $rhs (tel:cut $xs (quote ($f ($join $a $b)))))))
            (Request (OnParts $f $join) ByInput)))
        ($_ (empty))))))

; Each supported operator has an interpretation in the mathematical
; development and an operation in the ordinary program. A path is
; required to cross from the primitive reading to the recursive one.
(= (plan:operator $op)
   (case $op
     ((plus  (Op plus  + Same))
      (times (Op times * Same))
      (+     (Op plus  + plus-path))
      (*     (Op times * times-path))
      ($_ (empty)))))

; Lift the operator equation at x,y and then change the two arguments.
(= (plan:lift $name $op $law (Edge $x $u $p) (Edge $y $v $q))
   (let* (($middle (quote (Ref $name $x $y)))
          ($source (if (== $law Same) $middle (quote ($op $x $y))))
          ($target (quote (Ref $name $u $v)))
          ($proof (if (and (== $x $u) (== $y $v))
             (if (== $law Same) (quote (Refl $target)) (quote (Ref $law $x $y)))
             (let $change (quote (Ref identity::cong2 Nat Nat Nat (Ref $name) $x $u $y $v $p $q))
               (if (== $law Same) $change
                 (quote (Ref identity::trans Nat $source $middle $target (Ref $law $x $y) $change)))))))
     (quote (Edge $source $target $proof))))

(= (plan:binary $mode $name $op $law $x $y)
   (case $mode
     ((Ref (quote (Ref $name $x $y)))
      (Named (quote ($name $x $y)))
      (Written (if (== $law Same) (quote (Ref $name $x $y)) (quote ($op $x $y))))
      (Paths (plan:lift $name $op $law $x $y))
      ($_ (quote ($op $x $y))))))

; Slots are numbered from the inside. The unary reading may mention
; the two slots only as their sum, with no free names standing for slots.
(= (plan:term $mode $site $a $b)
   (plan:fold $mode $site (quote ($a $b))))
(= (plan:fold $mode $site $args)
   (case (scope:view $site)
     (((Bound $i)
       (case $mode
         ((Unary (empty))
          ((Step $_f) (if (== $i 1) (car-atom $args) (empty)))
          ($_ (index-atom $args (- (size-atom $args) (+ $i 1)))))))
      ((Leaf $number)
       (let (Step $_f) $mode (if (numerals:integer? $number) $number (empty))))
      ((Children $parts)
       (let* ((($op $children) (decons-atom $parts))
              ((Leaf $head) (scope:view $op)))
         (case $mode
           (((Step $f) (plan:step $f $head $children $args))
            ((Resolve $sp $path)
             (let* (($fields (map-atom $children $child (plan:fold $mode $child $args)))
                    (True (== (size-atom $fields) (size-atom $children))))
               (plan:resolve $sp $path $head $fields)))
            ($_ (plan:apply $mode $head $children $args))))))
      ($_ (empty)))))

(= (plan:apply $mode $head ($x $y) $args)
   (let (Op $name $symbol $law) (plan:operator $head)
     (if (and (== $mode Unary) (and (== $name plus)
           (and (== (scope:view $x) (Bound 1)) (== (scope:view $y) (Bound 0)))))
       (car-atom $args)
       (plan:binary $mode $name $symbol $law
                    (plan:fold $mode $x $args) (plan:fold $mode $y $args)))))

; In the list method the two slots are the head and the result
; on the direct tail. There is no slot for an arbitrary list call.
(= (plan:step $f $head $children $args)
   (case $children
     ((($tail)
       (if (and (== $head $f) (== (scope:view $tail) (Bound 0)))
           (index-atom $args 1) (empty)))
      (($a $b)
       (if (or (== $head +) (== $head *))
           (plan:apply (Step $f) $head $children $args) (empty)))
      ($_ (empty)))))

; Preserve the method as a scoped term so that rereading a renamed
; clause compares the same slots. Check both cases on the live source.
(= (plan:list-method $sp $f)
   (let* (((Induction Numbers (Inductive 0 (Sort 0)
             (Constructors (Nil Numbers (Fields))
               (Cons (Pi Nat (Pi Numbers Numbers)) (Fields Data Child)))))
            (in $sp (type:induction Numbers)))
          ((Checked $_T) (in $sp (type:check (fn xs Numbers ($f xs)) (Pi xs Numbers Nat))))
          (($a $b) (tel:clauses $sp $f 1))
          (($start $step) (case $a
            (((Contextual 0 $_) (quote ($a $b))) ($_ (quote ($b $a))))))
          ((Contextual 0 (Clause ($start-head Nil) $base)) $start)
          (True (== $start-head $f))
          (True (numerals:integer? $base))
          ((Contextual 2 $_) $step)
          ((Children ($_tag $head $body)) (scope:view $step))
          (True (== $head (scope:generalize (quote ($f (Cons $x $xs))))))
          ($args (tel:fresh 2))
          ($formula (plan:fold (Step $f) $body $args))
          ($cut (tel:cut $args $formula))
          ((Contextual 2 $_) $cut))
      (Traverse $base $cut)))

; Inspect every argument before substituting it, even an unused one.
; These are scoped terms. Never run the helper to obtain a sample value.
(= (plan:resolve $sp $path $head $fields)
   (case (plan:operator $head)
     (((Op $_name $_symbol $_law)
       (if (== (size-atom $fields) 2) (cons-atom $head $fields) (empty)))
      (Empty
       (if (or (== $fields ()) (foldl-atom $path False $seen $f (or $seen (== $head $f))))
         (empty)
         (let (Equation $def) (tel:clause $sp $head (size-atom $fields))
           (plan:fold (Resolve $sp (cons-atom $head $path)) $def $fields)))))))

(= (plan:expand $sp $name $n)
   (let* (((Equation $def) (tel:clause $sp $name $n))
          ($vars (tel:fresh $n))
          ($term (plan:fold (Resolve $sp (cons-atom $name ())) $def $vars))
          ($body (tel:cut $vars $term))
          ((Contextual $width $_) $body)
          (True (== $width $n)))
     (Equation $body)))

; Search on the interpreted expression. Keep the written binders and
; hints. The resulting proof still has to be related to the actual call.
(= (plan:input $sp $goal)
   (let* (((Function $f $n $rhs) (plan:equation $goal))
          ((Body $body) (plan:read-at $sp $f $n)))
     (Input $f $body $rhs)))
(= (plan:interpret $sp $goal)
   (let (Input $_f $body $rhs) (plan:input $sp $goal)
     (map-atom $goal $field
       (case $field
         (((== $call $_original)
           (let* (($args (cdr-atom $call))
                  ($left (plan:fold Named $body $args))
                  ($right (plan:fold Named $rhs $args)))
              (quote (== $left $right))))
          ($_ $field))))))

(= (plan:claim $name $expression $proof)
   (let* (((Contextual $n $_) $expression)
          ($xs (tel:fresh $n))
          ($lhs (cons-atom $name $xs))
          ($rhs (plan:fold Written $expression $xs))
          ($goal (tel:forall (plan:types $n) (tel:cut $xs (quote (Id Nat $lhs $rhs))))))
      (let $p (if (== $proof ReadBody)
                  (tel:discharge () (tel:cut $xs (quote (Refl $rhs)))) $proof)
        (quote (Has $p $goal)))))
(= (plan:judge $name $expression $proof)
   (let (Has $p $goal) (plan:claim $name $expression $proof)
      (car-atom (type:check $p $goal))))
; Assemble the lexical binder and its body together so every generated
; use of a piece has the very same slot as its pattern.
(= (plan:records $operand $inside $k $l $r $ys)
   (let* (($body (cons-atom let (quote ((Cut $l $r) (cuts $ys) (At (len $l) (weigh $operand))))))
          ($tail (cons-atom let (quote ((Cut $first $rest) (cuts $xs) (Cut (Cons $x $first) $rest))))))
    (quote (Source
     (Record (= (cells $i) (if (== $i 0) Nil (Cons $i (cells (- $i 1))))))
     (Record (= (cost $m)
         (if (< $m 2) $m (+ (cost (- $m 1)) (cost (- $m 2))))))
     (Record (= (weigh $k) (cost (+ 12 $inside))))
     (Record (= (cuts Nil) (Cut Nil Nil)))
     (Record (= (cuts (Cons $x $xs)) (Cut Nil (Cons $x $xs))))
     (Record (= (cuts (Cons $x $xs)) $tail))
     (Record (= (len Nil) 0))
     (Record (= (len (Cons $x $xs)) (+ 1 (len $xs))))
     (Record (= (measure $ys) $body))))))

(= (plan:base)
   (and (== (car-atom (type:check (fn m Nat (fn n Nat (Refl (Ref plus m n))))
          (Pi m Nat (Pi n Nat (Id Nat (plus m n) (Ref plus m n)))))) Checked)
        (== (car-atom (type:check (fn m Nat (fn n Nat (Refl (Ref times m n))))
          (Pi m Nat (Pi n Nat (Id Nat (times m n) (Ref times m n)))))) Checked)))

; Given a proof between the interpreted terms, recover a proof of
; the live question. Its endpoints are independent of the candidate.
(= (plan:evidence $name $body $rhs $proof)
   (let* (((Contextual $n $_) $body)
          ($types (plan:types $n))
          ($xs (tel:fresh $n))
          ($args (map-atom $xs $x (quote (Edge $x $x (Refl $x)))))
          ((Edge $left $u $p) (plan:fold Paths $body $args))
          ((Edge $right $v $q) (plan:fold Paths $rhs $args))
          ($from (cons-atom $name $xs))
          ($claim (tel:forall $types (tel:cut $xs (quote (Id Nat $from $right))))))
     (if (and (== $left $u) (== $right $v))
       (quote (Has $proof $claim))
       (let* (($middle (tel:forall $types (tel:cut $xs (quote (Id Nat $u $v)))))
              ($law (foldl-atom $xs (quote (Ann $middle $proof)) $g $a (quote (App $g $a))))
              ($after (quote (Ref identity::trans Nat $left $u $v $p $law)))
              ($final (quote (Ref identity::trans Nat $left $v $right $after
                         (Ref identity::sym Nat $right $v $q))))
              ($term (tel:discharge () (tel:cut $xs $final))))
          (quote (Has $term $claim))))))

(= (plan:question $sp $goal)
   (case (plan:traversal-request $goal)
     (((Request $name $rhs)
       (let (Body $body) (plan:read $sp $name) (Input $name $body $rhs)))
      (Empty (plan:input $sp $goal)))))

; Each target is a claim over the supplied functions. Compare it
; independently with the live call and with the intended observation.
(= (plan:list-target $name $rhs)
   (case $name
     (((OnLists $f)
       (let (ByLength $g $len) $rhs
         (quote (Pi xs Numbers (Id Nat (Ref $f xs) (Ref $g (Ref $len xs)))))))
      ((OnParts $f $join)
       (quote (Pi l Numbers (Pi r Numbers
          (Id Nat (Ref $f (Ref $join r l)) (Ref $f (Ref $join l r))))))))))

(= (plan:live-law $name $body $rhs $p)
   (case $name
     (((OnLists $f)
       (let (ByLength $g $len) $rhs
         (quote (Has $p (Pi xs Numbers (Id Nat ($f xs) ($g ($len xs))))))))
      ((OnParts $f $join)
       (quote (Has $p (Pi l Numbers (Pi r Numbers
          (Id Nat ($f ($join r l)) ($f ($join l r))))))))
      ($_ (plan:evidence $name $body $rhs $p)))))

(= (plan:unary-link $f $A)
   (type:check (fn x $A (Refl (Ref $f x)))
       (Pi x $A (Id Nat ($f x) (Ref $f x)))))

(= (plan:list-links $name $rhs $p)
   (let* (($target (plan:list-target $name $rhs))
          ((Checked $_proof) (type:check $p $target)))
     (case $name
       (((OnLists $f)
         (let* (((ByLength $g $len) $rhs)
                ((Traverse 0 $step) (plan:list-method &self $len))
                (True (== $step (tel:cut (quote ($x $v)) (quote (+ 1 $v)))))
                ((Checked $_fn) (plan:unary-link $f Numbers))
                ((Checked $_size) (plan:unary-link $len Numbers))
                ((Checked $_unary) (plan:unary-link $g Nat)))
           Linked))
        ((OnParts $f $join)
          (let* ((ByInput $rhs)
                 ((Checked $_fn) (plan:unary-link $f Numbers))
                 ((Checked $_join) (type:check (fn l Numbers (fn r Numbers (Refl (Ref $join l r))))
                     (Pi l Numbers (Pi r Numbers (Id Numbers ($join l r) (Ref $join l r)))))))
            Linked))))))

(= (plan:list-article $sp $file $name $rhs $p)
   (let* (($target (plan:list-target $name $rhs))
          ($use (quote (Asked $target $p)))
          ((Basis $keys $_source) (family:basis-for (in $sp (type:declarations)) $use))
          ($locals (filter-atom $keys $k (and (not (== $k Numbers)) (not (== $k Nat)))))
          ($links (reading:locals $sp $locals))
          ($claims (quote ((Claim "factor" (Statement $target) End $p))))
          ($doc (reading:over $file $links $claims)))
     (quote (Article $keys $doc))))

; Return the term and exact live goal for the caller's own replay.
(= (plan:law $sp $goal (Page ((Proved (Definition $_T $p))) $_end))
   (let (Input $f $body $rhs) (plan:question $sp $goal)
     (plan:live-law $f $body $rhs $p)))

; Retain the checked term itself for the dependency calculation.
(= (plan:checked $name $body $rhs $T $p)
   (case (type:check $p $T)
     (((Checked $_)
       (let (Has $term $claim) (plan:live-law $name $body $rhs $p)
         (case (car-atom (type:check $term $claim))
           ((Checked
              (case (case $body
                      (((Traverse $_base $_step) (plan:list-links $name $rhs $p))
                       ($_ Linked)))
                ((Linked (quote (Evidence $p $term))) ($_ (Ordinary unlinked)))))
            ($reason (Ordinary $reason))))))
      ($_ (Ordinary InvalidEvidence)))))

(= (plan:local $name $body $rhs $T $p)
   (case (plan:checked $name $body $rhs $T $p)
     (((Evidence $_p $_term) Checked) ((Ordinary $reason) $reason))))

; Both terms come from the request and its resolved equation. Close
; the same slots in the receiver goal and in the local function used
; by the proof. A successful export must still pass the sealed checker.
(= (plan:target $body $rhs)
   (let* (((Contextual $n $_) $body)
          ($types (plan:types $n))
          ($xs (tel:fresh $n))
          ($left (plan:fold Ref $body $xs))
          ($right (plan:fold Ref $rhs $xs))
          ($f (tel:discharge () (tel:cut $xs $left)))
          ($signature (tel:forall $types (scope:make $body (Leaf Nat))))
          ($goal (tel:forall $types (tel:cut $xs (quote (Id Nat $left $right))))))
     (quote (Formula $signature $f $goal))))

(= (plan:article $sp $file $name $body $rhs $p $live)
   (case $body
     (((Traverse $_base $_step) (plan:list-article $sp $file $name $rhs $p))
      ($_ (plan:arithmetic-article $sp $file $name $body $rhs $p $live)))))

(= (plan:arithmetic-article $sp $file $name $body $rhs $p $live)
   (let* (((Formula $signature $term $goal) (plan:target $body $rhs))
          ($use (quote (Asked (Ref plus) (Ref times) $live)))
          ((Basis $keys $_source) (family:basis-for (in $sp (type:declarations)) $use))
          ($needed (filter-atom (plan:theorems) ($op $_label $_target)
                     (foldl-atom $keys False $seen $k (or $seen (== $op $k)))))
          ($lemmas (map-atom $needed $item (reading:lemma $sp $item)))
          ($claims (union-atom $lemmas (quote ((Claim "factor" (Statement $goal) End $p)))))
          ($local (quote (Local $name $signature $term)))
          ($links (if (foldl-atom $keys False $seen $k (or $seen (== $name $k)))
                    (union-atom (reading:links) (cons-atom $local ())) (reading:links)))
          ($doc (reading:over $file $links $claims)))
     (quote (Article $keys $doc))))

(= (plan:receive $sp $file $name $body $rhs $p $live)
   (case (plan:article $sp $file $name $body $rhs $p $live)
     (((Article $names $doc)
       (if (== (get-metatype $doc) Grounded)
          (let $theory (lean:theory sealed)
            (case (lean:check-ndjson $theory $doc)
              (((Checked (Root "factor") $_statement $_term $_count (Axioms ()))
                (let $root (lean:theorem $theory "factor")
                  (Received $theory $root (cons-atom Nat $names))))
               ($reply (Ordinary $reply)))))
          (Ordinary $doc)))
      ($_ (Ordinary unsupported-interpretation)))))

(= (plan:candidate $name $body $rhs $page)
   (case $page
     (((Page ((Proved (Definition $T $p))) $_)
         (plan:checked $name $body $rhs $T $p))
      ((Page () paused) (Ordinary paused))
      (invalidated (Ordinary invalidated))
      ($_ (Ordinary NoProof)))))

; A mathematical exchange can have any positive number of arguments.
; Reopen the current clause even if the search paused before an edit.
(= (plan:exchange $sp $file $goal $page)
   (case (plan:question $sp $goal)
     (((Input $f $body $rhs)
        (case (plan:candidate $f $body $rhs $page)
          (((Evidence $p $live) (plan:article $sp $file $f $body $rhs $p $live))
           ($why $why))))
      (Empty (Residual outside-fragment)))))

(= (plan:permission $sp $file $name $body $rhs $page)
   (case (plan:candidate $name $body $rhs $page)
     (((Evidence $p $live)
        (case (case $rhs
                ((ByInput Input)
                 ((ByLength $_g $_size) Slot)
                 ($_ (plan:term Unary $rhs Slot Slot))))
          ((Empty (Ordinary varying-operand))
           ($_ (plan:receive $sp $file $name $body $rhs $p $live)))))
      ($why $why))))

; The installed list combiner appends the two pieces. Insist that
; the supplied combiner has exactly those equations, up to renaming
; and clause order. An unrelated commutative function is insufficient.
(= (plan:join $sp $name)
   (let* ((($a $b) (tel:clauses $sp $name 2))
          ($base (scope:generalize (quote (Clause ($name Nil $ys) $ys))))
          ($step (scope:generalize (quote (Clause ($name (Cons $x $xs) $ys)
                                           (Cons $x ($name $xs $ys))))))
          (True (or (and (== $a $base) (== $b $step))
                    (and (== $b $base) (== $a $step))))
          ((Checked $_T) (in $sp (type:check (fn l Numbers (fn r Numbers ($name l r)))
                  (Pi l Numbers (Pi r Numbers Numbers))))))
     Joined))

(= (plan:read-list $sp $f)
   (case (plan:list-method $sp $f)
     ((Empty (Residual outside-fragment)) ($method (Body $method)))))
(= (plan:read $sp $name)
   (case $name
     (((OnLists $f) (plan:read-list $sp $f))
      ((OnParts $f $join)
       (case (plan:join $sp $join)
         ((Joined (plan:read-list $sp $f)) ($_ (Residual changed-join)))))
      ($_ (plan:read-at $sp $name 2)))))

(= (plan:route $name)
   (case $name (((OnParts $_f $_join) ThroughInput) ($_ ThroughSum))))
(= (plan:read-at $sp $name $n)
   (case (plan:expand $sp $name $n)
     ((Empty (Residual outside-fragment))
      ((Equation $body)
        (if (and (plan:base) (== (plan:judge $name $body ReadBody) Checked))
          (Body $body)
          (Residual changed-arithmetic))))))

; All routes use the checked fold. A rotation law retains the input.
; A length law permits a representative of that length instead.
(= (plan:traverse $base $step $route)
   (let* (($method (tel:apply $step (quote ($item (scan-list $tail)))))
          ($program (case $route
            ((ByInput (plan:records (quote (scan-list $input)) $k $k $l $r $input))
             ((ByLength $_g $_size)
               (plan:records (quote (+ (len $l) (len $r))) (quote (scan-list (cells $k))) $k $l $r $input))
             (Direct (plan:records (quote (scan-list (join-parts $r $l))) $k $k $l $r $input)))))
          ($clauses (quote (
             (Record (= (scan-list Nil) $base))
             (Record (= (scan-list (Cons $item $tail)) $method)))))
          ($join (quote (
             (Record (= (join-parts Nil $ys) $ys))
             (Record (= (join-parts (Cons $x $xs) $ys) (Cons $x (join-parts $xs $ys))))))))
      (union-atom $program (if (== $route Direct) (union-atom $clauses $join) $clauses))))

(= (plan:ordinary $body)
   (case $body
     (((Traverse $base $step) (plan:traverse $base $step Direct))
      ($_ (let $expr (plan:term Direct $body (quote (len $l)) (quote (len $r)))
           (plan:records $expr $k $k $l $r $input))))))
(= (plan:factored $body $rhs)
   (case $body
     (((Traverse $base $step) (plan:traverse $base $step $rhs))
      ($_ (let $inside (plan:term Unary $rhs $k $k)
           (plan:records (quote (+ (len $l) (len $r))) $inside $k $l $r $input))))))
; A number requests the standard descending list. An explicit input
; may contain repeated positions. Admit only literal natural values.
(= (plan:data $input)
   (case $input
     (((Items $xs)
       (if (== (get-metatype $xs) Expression)
         (let $n (size-atom $xs)
           (if (foldl-atom $xs True $ok $x (and $ok (numerals:integer? $x)))
             (foldl-atom (range-atom 0 $n) Nil $tail $i
               (let $head (index-atom $xs (- $n (+ $i 1))) (quote (Cons $head $tail))))
             (empty)))
         (empty)))
      ($n (if (numerals:integer? $n) (quote (cells $n)) (empty))))))

(= (plan:emit $mode $records $input)
   (Plan $mode (source:write indent (union-atom $records (quote ((Ask (measure $input))))))))

(= (plan:compile $sp $file $goal $page $n)
   (case (plan:produce $sp $file $goal $page (plan:data $n))
     ((Empty (Residual outside-fragment)) ($reply $reply))))
(= (plan:produce $sp $file $goal $page $input)
   (let (Request $f $rhs) (plan:request $goal)
     (case (plan:read $sp $f)
       (((Body $body)
          (case (plan:permission $sp $file $f $body $rhs $page)
            (((Received $_theory $_root $_names)
               (plan:emit (plan:route $f) (plan:factored $body $rhs) $input))
             ($why (plan:emit $why (plan:ordinary $body) $input)))))
        ($open $open)))))
