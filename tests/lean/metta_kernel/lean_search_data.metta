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

; If a search fails or has two answers, then it has none.
(= (witness:next Failing $_goal) (% "a" 2))
(= (witness:next Double $_goal) (superpose ((Next End Double) (Next End Double))))
!(refused "a search that fails" (collapse (witness:next (Found false Failing) ())))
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
!(summary search)
