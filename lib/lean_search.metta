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
         (let* (($_hint (collapse (search:let-hint $info $e $claims)))
                ((Proofs $t $v $lets) (lean:declaration $kind $info $claims $budget)))
           (search:say (Proof (By $t) (By $v) $lets) $after $budget)))))))

; The repeated binding already has its term in the reader's question.
; Reuse it for the search, with a proof based on the seed and the
; open step. No reader state is changed by this hint.
(= (search:pick-iteration $e (cons (Last $n $y) $tail))
   (if (== $e $y) (Last $n $y)
       (case $tail
         ((() (Last $n $y)) ($_ (search:pick-iteration $e $tail))))))

(= (search:let-hint $info $e (cons (Claim () $f $t) (cons (Claim () $w $a) $_)))
   (let* (((Last $n $y) (search:pick-iteration $e (kernel:iterations $f $w)))
          ($type (lean:from-kernel $a))
          ((Typed $_a $p) (lean:check (lean:from-kernel $w) $type))
          ((Typed $_t $q) (lean:check (lean:from-kernel $f) (lean:from-kernel $t)))
          ($step (lean:save ("Repeated" $n) ($p $q)))
          ($_line (lean:put &lean:answers (TypeOf (lean:from-kernel $y)) (Typed $type $step)))
          ((Signature $_name $keys $_type) (lean:signature $info))
          ($value (lean:child $info "value")) (true (lean:marked Let $value))
          ($u (lean:pending (Parameters $keys) () $value)))
     (lean:put &lean:forms $u (lean:force (lean:from-kernel $e)))))

; A failed search is inconclusive. Try to give the reader positive
; evidence of different result types or different values in a closed
; equality. If this also fails, preserve the original diagnostic.
(= (search:try-apart (Search $_line $budget) $goal)
   (let* (($phase (get-state &lean:phase))
          ($direct (collapse (catch (search:apart $goal $budget $phase))))
          ($attempt (if (and (== $direct ()) (== $phase "value"))
                        (collapse (catch (search:misfit $goal $budget))) $direct))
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
        ((Pi $_a $_b) (let "work-limit" $phase (search:open-target $target () $budget)))
        ($_ (search:apart-numbers $target $budget $phase))))))

; Follow a failing application. If both operands have types we may
; be able to show different inductive heads at the required and actual
; domains. The reader recovers the application from the original term.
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
     (case (collapse (lean:infer $f))
       ((() (search:misfit-at $f $vars (cons-atom Fn $path)))
        ((cons $fn ())
         (case (collapse (lean:infer $x))
           ((() (search:misfit-at $x $vars (cons-atom Arg $path)))
            ((cons (Typed $d $p) ())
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
                 ($i (search:open-normal $nat $scope $l))
                 ($_next (lean:allow $budget "no-evidence"))
                 ($j (search:open-normal $nat $scope $r)))
            (search:say (Apart $i $j) Finished $budget))))))

(= (search:open-normal $a $scope $e)
   (let* (($initial (case (collapse (search:substitute-iteration $e))
                     (((cons $red ()) $red)
                      ($_ (let (Typed $t $p) (lean:infer $e) (Reduced $e $t $p))))))
          ((Reduced $v $_u $_i) $initial)
          ($result (if (== (lean:motion $v) Stuck) $initial (lean:go-on $initial (lean:ask (Whnf $v)))))
          ((Reduced $w $s $j) $result)
          ((App $f $arg) (lean:force $w)) ((Proj $_owner $_field $_obj) (lean:force $f))
          ((Typed $_a $k) (lean:fit (Typed $s $j) $a))
          ($at (if (== (lean:motion $arg) Stuck) (lean:infer $arg)
                   (lean:typed-reduction (lean:ask (Whnf $arg)))))
          ((Typed $_b $h) (lean:fit $at $a)))
     (At $scope (By $k) (By $h))))

(= (search:substitute-iteration $e)
   (let $_work (lean:charge 1)
     (case (lean:force $e)
       (((Global $_c () $_t (Definition $_h $_v)) (search:iteration $e))
        ((App $f $x)
         (case (collapse (search:substitute-iteration $x))
           (((cons $r ()) (lean:change-argument $f $x $r))
            (() (lean:applied (search:substitute-iteration $f) ($x))))))))))
(= (search:apart-numbers $target $budget $phase)
   (let* (((Spine $_f (Global ("Eq") $_ls $_t $_r) ($a $x $y)) (lean:spine $target ()))
          ((Global $name () $_u $_role) (lean:force $a)))
     (case $name
       ((("Nat")
         (let $apart (case (collapse (catch (search:offsets $x $y $phase)))
                       (((cons $w ()) $w)
                        ($_ (let* (($_restart (lean:allow $budget $phase)) ($left (search:measure $x))
                                   ($_next (lean:allow $budget $phase)) ($right (search:measure $y)))
                              (Apart $left $right)))))
           (search:say $apart Finished $budget)))
        (("ByteArray") (search:view-pair ByteArray s $x $y $budget))
        (("String") (search:view-pair String (quote (proj String 0 s)) $x $y $budget))))))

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
(= (search:view-pair $carrier $bytes $x $y $budget)
   (let* ((true (lean:features)) ($a (lean:statement () $carrier))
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
(= (search:numeric-result $e)
   (let* (((Reduced (NatValue $n) $t $p) (lean:ask (Evaluate $e)))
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
                    ($_ (let (Reduced (NatValue $_n) $_t $p) (lean:ask (Evaluate $e)) (Exact (By $p)))))))))))))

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
                      (change-state! &search:queue (cdr-atom $pages)) true)))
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
     (((Search $_line $_budget) (> (get-state &lean:next) 600000))
      ($_ false))))

; Issuing the lines uses addresses to look up steps. Once the proof
; has been found, the reverse index for compound steps can go first.
; A leaf still has its original address, as do all the step records.
(= (search:prepare $after)
   (if (search:retiring $after)
       (lean:renew (&lean:addresses &lean:operators &lean:replaced &lean:uses &lean:readbacks))
       true))

(= (search:retire $after)
   (if (search:retiring $after) (lean:new-proof) true))

(= (search:in-lines $x)
   (case $x
     (((By $p) (writer:line () $p))
      ($_ (if (== (get-metatype $x) Expression) (lean:each search:in-lines $x) $x)))))

; ---- The file. Read on to the next declaration that has to be proved.
(= (search:read $line)
   (let $next (+ $line 1)
     (case (search:record $line)
       (((JsonObject ((JsonPair "quot" $info)))
         (let true (lean:quotient $info) (search:read $next)))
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

(= (search:operand $n)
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
      (("Betas")
       (let* (((Under $xs $_p) (car-atom $premises)) ($vs (lean:each search:variable $xs))
              ($i (car-atom $is)) ($js (reverse (cdr-atom $is))))
         (Beta $vs $i $js)))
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
(= (writer:tables) (&lean:said &lean:node-variables &search:numbers))
(= (writer:formation $t $budget)
   (let $_ (lean:allow $budget "formation") (lean:as-type $t)))
(= (writer:lets $_us $_refs $claims $budget) (lean:prove-claims $claims $budget))

; ---- The whole program for the file PATH, with proofs that are found within BUDGET. If it is
; ALOUD, then what it says is written down, one thing on each line, and can be replayed.
(= (search:main $path $budget $aloud)
   (check:say (collapse (catch (search:run $path $budget $aloud)))))

; The verdict of the driver. If a proof is not found, the search says before it where it stopped.
(= (search:run $path $budget $aloud)
   (case (check:file $path)
     (((Lines $lines)
       (let* (($_begin (search:source $lines))
              ($verdict (check:verdict $lines (Found $aloud (Search 1 $budget)))))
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

; What the search says, written down if it is ALOUD. If it fails it has nothing to say.
(= (witness:next (Found $aloud $state) $goal)
   (let* (($answer (collapse (catch (witness:next $state $goal))))
          ((cons (Next $witness $rest) ()) (if (== $answer ()) (search:try-apart $state $goal) $answer))
          ($_said (if $aloud (println! $witness) true)))
     (Next $witness
       (case $rest
         (((Saying $i $last $after) (Published $aloud $i $last $after))
          ($_ (Found $aloud $rest)))))))

; A detached declaration has no more questions for the finder. Read
; exactly one message until the next search state is reached. Keep
; the same exception and cardinality check on the page lookup.
(= (witness:next (Published $aloud $i $last $after) $_goal)
   (let* (((cons $witness ()) (collapse (catch (search:take $i $last))))
          ($_said (if $aloud (println! $witness) true)))
     (Next $witness (if (== $i $last) (Found $aloud $after)
                        (Published $aloud (+ $i 1) $last $after)))))
