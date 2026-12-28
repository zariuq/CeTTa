; The search reads what the kernel asks, and hands over data. It changes nothing in the
; kernel: what stands in its spaces and cells is the same before and after each thing that
; the search says.
!(import! &self "../../../lib/lean_search.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (witness:next (Watched $source) $goal)
   (let* (($a (contents)) ($b (cells)) ((Next $witness $rest) (witness:next $source $goal))
          ($c (contents)) ($d (cells)) ($same (and (== $a $c) (== $b $d)))
          ($_refuted (case $witness (((Apart $_x $_y) (change-state! &apart-seen true)) ($_ false))))
          ($_seen (change-state! &same (and $same (get-state &same)))) ($n (+ 1 (get-state &asked))) ($_n (change-state! &asked $n)))
     (Next $witness (Watched $rest))))

(= (watched $title $name $verdict)
   (let* (($_same (change-state! &same true)) ($_asked (change-state! &asked 0))
          ((Lines $lines) (check:file (str:concat (system:entry-directory) (str:concat "/data/" $name))))
          ($_begin (search:source $lines))
          ($found (collapse (check:verdict $lines (Watched (Search 1 100000))))))
     (verdict $title (and (== $found ($verdict)) (and (get-state &same) (> (get-state &asked) 0))))))

!(watched "eight declarations" "small.ndjson" (Verified 8))
!(watched "axioms of the library and the quotient" "axioms.ndjson" (Verified 13))
!(watched "nested blocks with lets" "nested.ndjson" (Verified 19 (Assuming (("A") ("a") ("g")))))
; A theorem has no equation, and a recursion on it goes on with another proof in its place. For
; the last declaration that is found only at the second try.
!(watched "recursion that a theorem holds up" "held.ndjson" (Verified 8))

; The fixture has Two at expression 1, Two.a at 5 and N at 87. The
; finder's counterclaim uses the unfolding of Alias to Two and cannot
; publish the proposed definition or update any table owned by the reader.
(= (watched-mismatch)
   (let* (($_same (change-state! &same true)) ($_asked (change-state! &asked 0))
          ($_none (change-state! &apart-seen false))
          ((Lines $input) (check:file (str:concat (system:entry-directory) "/data/small.ndjson")))
          ($bad "{\"def\":{\"all\":[58],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":58,\"safety\":\"safe\",\"type\":87,\"value\":178}}")
          ($lines (append $input
             ("{\"in\":56,\"str\":{\"pre\":0,\"str\":\"Alias\"}}"
              "{\"def\":{\"all\":[56],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":56,\"safety\":\"safe\",\"type\":0,\"value\":1}}"
              "{\"ie\":177,\"const\":{\"name\":56,\"us\":[]}}"
              "{\"in\":57,\"str\":{\"pre\":0,\"str\":\"aliasElement\"}}"
              "{\"def\":{\"all\":[57],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":57,\"safety\":\"safe\",\"type\":177,\"value\":5}}"
              "{\"ie\":178,\"const\":{\"name\":57,\"us\":[]}}"
              "{\"in\":58,\"str\":{\"pre\":0,\"str\":\"candidate\"}}" $bad)))
          ($_begin (search:source $lines))
          ((Refused 10 $bad) (check:verdict $lines (Watched (Found false (Search 1 100000)))))
          (true (get-state &same)) (true (get-state &apart-seen))
          ((Value "def" (Constant $c () $_t) $_v ()) (get-state &kernel:asked)))
     (kernel:do Fresh $c)))
!(holds "a checked counterclaim leaves the reader private" (collapse (watched-mismatch)))

; Absence and ambiguity give no witness. A host error is also unable
; to prove or refute a declaration, but reaches the outer handler.
(= (witness:next Failing $_goal) (empty))
(= (witness:next Broken $_goal) (% "a" 2))
(= (witness:next Double $_goal) (superpose ((Next End Double) (Next End Double))))
!(refused "a search that fails" (collapse (witness:next (Found false Failing) ())))
!(holds "an evaluator fault reaches the driver as a failure"
  (collapse (let (Failed $_reason)
                 (check:outcome (collapse (catch (witness:next (Found false Broken) ()))))
              true)))
!(refused "a search with two answers" (collapse (witness:next (Found false Double) ())))

(= (stop-after-retry $phase)
   (let* (($a (kernel:node (Sort Zero))) ($_stop (change-state! &lean:phase $phase))
          ($before (contents)) ($state (cells))
          (() (search:try-apart (Search 1 32) (Value "def" (Constant 10 () $a) $a ())))
          ($before (contents)) ($state (cells)))
     (get-state &lean:phase)))
!(answers "a failed counterclaim preserves the original phase and kernel state"
          (collapse (stop-after-retry "annotation")) "annotation")
!(answers "a failed counterclaim preserves resource exhaustion"
          (collapse (stop-after-retry "work-limit")) "work-limit")

; A previous specialization can refer to the literal whose typing
; the writer is about to issue. Give it a visible sentinel line so
; following that edge is a finite test, even with a recursive writer.
(= (literal-constant $id $name $levels $type)
   (let* (($c (lean:constant $name $levels))
          ($_id (lean:add &lean:name-ids $name $id))
          ($_type (lean:add &lean:forms $c (Global $name $levels $type Opaque))))
     $c))

(= (empty-string-lines)
   (let* (($_begin (search:source ())) ($_allow (lean:begin 1000)) ($_queue (search:open-pages 0))
          ($type (Sort (lean:succ (lean:zero)))) ($string (lean:constant ("String") ()))
          ($char (literal-constant 1 ("Char") () $type))
          ($list (App (lean:constant ("List") ((lean:zero))) $char))
          ($nil (literal-constant 2 ("List" "nil") ((lean:zero))
                                 (Pi $type (|-> ($x) (App (lean:constant ("List") ((lean:zero))) $x)))))
          ($_build (literal-constant 3 ("String" "ofList") () (Pi $list (|-> ($_xs) $string))))
          ($cell (App $nil $char)) ($literal (lean:save ("StrLit" "") ()))
          ($_line (lean:add &lean:said $literal 100))
          ($_cache (lean:add &lean:answers (TypeOf $cell) (Typed $list $literal)))
          ((Typed $_t $cached) (lean:infer $cell))
          ($prior (writer:line () $cached))
          ($proof (search:step ("StrExpand" "") () ())))
     (Lines $prior $proof)))
!(answers "a literal expansion uses its own list proof" (collapse (empty-string-lines))
          (Lines 100 (Characters () 4)))
!(refused "a number has no argument domain"
          (collapse (search:literal-type (App (NatValue 3) (NatValue 4)))))
; A definition named List.getD can have a different type and body.
; Use Nat for all four arguments so the result distinguishes an
; actual reduction from any built-in interpretation of the name.
(= (index-example $body)
   (let* (($_begin (search:source ())) ($_allow (lean:begin 1000))
          ($nat (literal-constant 1 ("Nat") () (Sort (lean:succ (lean:zero)))))
          ($type (Pi $nat (|-> ($_a) (Pi $nat (|-> ($_xs)
                    (Pi $nat (|-> ($_k) (Pi $nat (|-> ($_d) $nat)))))))))
          ($value (Lam $nat (|-> ($_a) (Lam $nat (|-> ($_xs)
                     (Lam $nat (|-> ($k) (Lam $nat (|-> ($d) ($body $k $d))))))))))
          ($f (lean:constant ("List" "getD") ()))
          ($_rule (lean:add &lean:forms $f (Global ("List" "getD") () $type (Definition 1 $value))))
          ($x (lean:variable 0 $nat)))
     (Example $nat $f $x)))

(= (index-result $body)
   (let* (((Example $nat $f $x) (index-example $body))
          ($e (lean:apps $f ((NatValue 1) (NatValue 2) $x (NatValue 7))))
          ((Encoded $code $_law) (lean:ask (Encode $nat $e)))
          ((AtIndex $_table $_i $_default $_j IndexValue) $code)
          ((Reduced (NatValue $k) $_t $_p) (lean:execute-index (NatValue 4) $code)))
     $k))
!(answers "a closed table can return the index" (collapse (index-result (|-> ($k $_d) $k))) 4)
!(answers "the body can return the default instead" (collapse (index-result (|-> ($_k $d) $d))) 7)
!(refused "the default cannot capture the interval variable"
          (collapse (let (Example $nat $f $x) (index-example (|-> ($_k $d) $d))
                      (lean:encode-default $f ((NatValue 1) (NatValue 2) $x $x) $nat $nat))))
!(refused "an open table cannot supply a closed lookup"
          (collapse (let (Example $nat $f $x) (index-example (|-> ($k $_d) $k))
                      (lean:encode-default $f ((NatValue 1) $x $x (NatValue 7)) $nat $nat))))
; A repeated binary head can be a partially applied function. Its
; common type and both dependent applications still come from typing
; lines. The occurrence of a different head ends this fast path.
(= (paired-call $mode)
   (let* (((Example $nat $f $_) (index-example (|-> ($_k $d) $d)))
          ($m (NatValue 2)) ($n (NatValue 3))
          ($op (App (App $f $m) $n)) ($other (App (App $f $n) $m))
          ($x (App (App $op $m) $n))
          ($y (App (App $other $m) $n))
          ($t (App (App $op $x) $n)))
     (case $mode
       ((Together (let (Typed $nat $_p) (lean:aligned $op $t $t) true))
        (Same (lean:continues $op $x $x))
        (Different (lean:continues $op $x $y))
        (Another (lean:aligned $op $t (App (App $other $x) $n)))
        (Domain (lean:aligned $op $t (App (App $op $x) (Sort (lean:zero)))))
        (Missing (lean:aligned $op $t (App $op $x)))))))
!(holds "aligned applications on a partially applied operator" (collapse (paired-call Together)))
!(holds "the same operator can continue" (collapse (paired-call Same)))
!(answers "a repeated shape with another operator" (collapse (paired-call Different)) false)
!(refused "a changed operator cannot issue this congruence" (collapse (paired-call Another)))
!(refused "a wrong domain invalidates the last argument" (collapse (paired-call Domain)))
!(refused "a missing second argument ends the run" (collapse (paired-call Missing)))

; Force equal indexes for different keys. Full matching still decides
; the answer, and deleting an entry leaves its neighbor intact.
(= (collision-example)
   (let* (($_ (lean:new-proof)) ($space (get-state &lean:answers))
          ($key (Infer (Delayed 2 7))) ($slot (term_hash $key))
          ($_other (add-atom $space (Entry $slot (Infer (Delayed 2 8)) Unrelated)))
          ($_own (lean:put &lean:answers $key Found))
          ($first (lean:get &lean:answers $key))
          ($_renew (lean:answer-again $key Rechecked))
          ($second (lean:get &lean:answers $key))
          ($left (match $space (Entry $slot (Infer (Delayed 2 8)) $other) $other)))
     (Answers $first $second $left)))
!(answers "a shared index is not evidence" (collapse (collision-example))
   (Answers Found Rechecked Unrelated))
(= (reading-example)
   (let* (($_ (lean:new-proof)) ($space (get-state &lean:readings))
          ($body (Of 15 (Local 0 2))) ($slot (term_hash $body))
          ($_other (add-atom $space (Entry $slot 99999 (Of 15 (Local 0 3)))))
          ($n (lean:reading-number $space $body))
          ($n (lean:reading-number $space $body)) (false (== $n 99999)))
     (lean:get &lean:readings $n)))
!(answers "a reading keeps its complete environment" (collapse (reading-example)) (Of 15 (Local 0 2)))
; Contiguous pages and independently checked arguments.
(= (saved-tables)
   (let* (($_begin (search:source ())) ($old (get-state &lean:answers))
          ($_a (lean:add &lean:answers (TypeOf (Delayed 0 0)) A))
          ($_b (lean:add &lean:answers Extra B)) ($_keep (lean:add &lean:names 1 ("live")))
          ($_new (lean:reset-proof)) ($_write (lean:add &lean:answers (TypeOf (Delayed 0 0)) C))
          ($gone (collapse (match $old (Entry $_k $what $_data) $what)))
          ($found (lean:get &lean:answers (TypeOf (Delayed 0 0))))
          ($live (lean:get &lean:names 1)))
     (Retired $gone $found $live)))
!(answers "a new proof frees old rows but keeps declarations"
          (collapse (saved-tables)) (Retired () C ("live")))
(= (page-end)
   (let* (($_start (search:open-pages 16383))
          ($_left (search:put 16383 (Step A))) ($_right (search:put 16384 (Step B)))
          ($_finish (search:finish-pages)) (($left $right) (get-state &search:queue))
          ($a (search:take 16383 16384))
          ($gone (collapse (match $left (Entry $_key $x) $x)))
          ($still (collapse (match $right (Entry $_key2 $x) $x)))
          ($b (search:take 16384 16384))
          ($empty (collapse (match $right (Entry $_key3 $x) $x))))
     (Pages $a $gone $still $b $empty)))
!(answers "a consumed page cannot erase the next one"
          (collapse (page-end)) (Pages (Step A) () (B) (Step B) ()))
(= (second-domain $family)
   (let* (($_begin (search:source ())) ($a (Sort (lean:zero)))
          ($id (Lam $a (|-> ($x) $x)))
          ((Second $_y $domain $_body) (lean:independent $a $family $id ($id))))
     $domain))
!(answers "a second input with a fixed domain may be checked first"
          (collapse (second-domain (|-> ($_x) (Pi (Sort (lean:zero)) (|-> ($y) $y)))))
          (Sort (lean:zero)))
!(refused "a product depending on its first input retains the application order"
          (collapse (second-domain (|-> ($x) (lean:product (lean:support $x) (Pi $x (|-> ($y) $y)))))))
; Only the last operation is requested from the writer. It must
; emit its dependencies in order and pass the earlier result by line.
(= (large-register-lines)
   (let* (($_begin (search:source ())) ($_allow (lean:begin 1000))
          ($_first (change-state! &lean:line 8)) ($_start (search:open-pages 8))
          ($_family (lean:add &lean:said 500 7))
          ((Result $a $first) (acc:combine "add" 500 4294967295 1))
          ((Result $b $second) (acc:combine "add" 500 $a 3))
          ($number (acc:value $b))
          ((Step ("NatOp" "add" ((AtResult $first) 3)) (500)) (lean:get &lean:steps $second))
          ($last (writer:line () $second))
          ($item (search:operand (acc:operand (acc:prior $a))))
          ($_flush (search:finish-pages)) ($x (search:take 8 $last)) ($y (search:take 9 $last)))
     (Lines $number $last $item $x $y)))
!(answers "a register denotes an earlier result and preserves operand order"
          (collapse (large-register-lines))
          (Lines 4294967299 9 (Predecessor 8) (Step (Compute 7 (1 4294967295)))
           (Step (ComputeFrom 7 ((Literal 3) (Result 8))))))
!(refused "a numerical hint cannot cite an absent proof"
          (collapse (let $_ (search:source ()) (search:operand (AtResult 177)))))

(= (diamond $n $op $v)
   (if (== $n 0) $v
       (let* (($left (kernel:node (App $op $v))) ($both (kernel:node (App $left $v))))
         (diamond (- $n 1) $op $both))))

; There are exponentially many paths to the same local. Its type
; itself mentions the outer variable. Cache only the 97 open nodes
; and the local naming that type. No cache outlives the proof.
(= (diamond-scope)
   (let* (($_begin (search:source ())) ($k (kernel:node (Sort Zero)))
          ($a (kernel:node (Local 0 $k))) ($x (kernel:node (Local 1 $a)))
          ($tree (diamond 48 $k $x))
          (((Free 1 $x) (Free 0 $a)) (lean:scope-of $tree))
          ($space (get-state &lean:node-scopes))
          ($rows (size-atom (collapse (match $space (Entry $_k $key $_s) $key))))
          ($_new (lean:reset-proof)) ($left (collapse (match $space (Entry $_k1 $key1 $_s1) $key1))))
     (Cached $rows $left)))
!(answers "a shared term retains the type dependencies of its local" (collapse (diamond-scope)) (Cached 98 ()))
!(refused "conflicting locals cannot share a scope"
   (collapse (let* (($_begin (search:source ())) ($k (kernel:node (Sort Zero)))
                    ($u (kernel:node (Sort (Succ Zero))))
                    ($x (kernel:node (Local 0 $k))) ($y (kernel:node (Local 0 $u))))
               (lean:scope-of (kernel:node (App $x $y))))))

; A candidate for a finite view has to fit in the remaining
; allowance. It is just a position to try in a checked application.
(= (width-with $left $n $w)
   (let $_set (change-state! &lean:left $left) (search:bit-window $n $w)))
!(answers "the highest affordable bit" (collapse (width-with 35 5 7)) (Window 35))
!(refused "the bit just outside the allowance" (collapse (width-with 34 5 7)))
!(refused "a zero count selects no bit" (collapse (width-with 35 0 7)))
!(refused "a zero width selects no bit" (collapse (width-with 35 5 0)))
!(refused "an enormous width need not be multiplied"
   (collapse (width-with 35 5 18446744073709551616)))

(= (window-case $mode)
   (let* (($_begin (search:source ())) ($_allow (lean:begin 1000))
          ($u (Sort (lean:succ (lean:zero))))
          ($nat (literal-constant 1 ("Nat") () $u)) ($bool (literal-constant 2 ("Bool") () $u))
          ($cmp (literal-constant 3 ("Nat" "beq") ()
                    (Pi $nat (|-> ($_a) (Pi $nat (|-> ($_b) $bool))))))
          ($project (literal-constant 4 ("view") ()
                  (Pi $nat (|-> ($_a) (Pi $nat (|-> ($_b) (Pi $nat (|-> ($_v) $nat))))))))
          ($eq (literal-constant 5 ("Eq") ((lean:succ (lean:zero))) $u))
          ($a (App (App $project (NatValue 5)) (NatValue 7)))
          ($t (Pi $nat (|-> ($x) (Pi $nat (|-> ($y)
                (let* (($p (if (== $mode Capture) (App (App $project $x) (NatValue 7)) $a))
                       ($q (if (== $mode Width) (App (App $project (NatValue 5)) (NatValue 8)) $p))
                       ($l (App (App $cmp (App $p $x)) (App $q $y)))
                       ($r (if (== $mode Swap) (App (App $cmp $y) $x) (App (App $cmp $x) $y))))
                  (App (App (App $eq $bool) $l) $r))))))))
     (search:window $t)))
!(answers "two views of the same width" (collapse (window-case Match)) (Window 35))
!(refused "a different view on the second argument" (collapse (window-case Width)))
!(refused "reversed arguments to the direct comparison" (collapse (window-case Swap)))
!(refused "a view capturing the fresh argument" (collapse (window-case Capture)))

; Use a supplied open plan that returns its second argument. Reversing
; its inputs must not return the earlier answer. A different residual
; mode has its own row even when the answer happens to be the same.
(= (data-keys)
   (let* (((Example $nat $f $x) (index-example (|-> ($_k $d) $d)))
          ($y (lean:variable 1 $nat)) ($vars ($x $y))
          ($e (lean:apps $f ((NatValue 1) (NatValue 2) $x $y)))
          ($_plan (lean:add &lean:answers (DataPlan $e $vars $nat) (Plan Start (ReadValue 1))))
          ($one (lean:data-enter $e $vars (3 5) $nat))
          ($two (lean:data-enter $e $vars (5 3) $nat))
          ($one (lean:data-enter $e $vars (3 5) $nat))
          ($before (collapse (lean:get &lean:answers (DataAt $e $vars (3 5) $nat true))))
          ($_group (change-state! &lean:grouping true))
          ($again (lean:data-enter $e $vars (3 5) $nat))
          ($first (lean:get &lean:answers (DataAt $e $vars (3 5) $nat false)))
          ($after (lean:get &lean:answers (DataAt $e $vars (3 5) $nat true))))
     (Entries $one $two $before $again $first $after)))
!(answers "input order and residual mode distinguish uses of one plan"
   (collapse (data-keys))
   (Entries (DataResult 5 5) (DataResult 3 3) () (DataResult 5 5) (DataResult 5 5) (DataResult 5 5)))
!(summary search)
