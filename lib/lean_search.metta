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
          ((Declared-by $kind $info $next) (search:read $line))
          ($_begin (lean:begin $budget)) ($after (Search $next $budget)))
     (case $goal
       (((Families $types $_records $_recs $_claims)
         (let $ps (lean:prove-families $types $budget)
           (search:say (Types $ps) (Within $next $budget) $budget)))
        ((Axiom $_constant $claims)
         (let (Assumed $_u $p $lets) (lean:assumption $info $claims $budget)
           (search:say (Proof (By $p) () $lets) $after $budget)))
        ((Value $_kind $_constant $_e $claims)
         (let (Proofs $t $v $lets) (lean:declaration $kind $info $claims $budget)
           (search:say (Proof (By $t) (By $v) $lets) $after $budget)))))))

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
   (let* (((cons (Next $witness $rest) ()) (collapse (catch (witness:next $state $goal))))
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
