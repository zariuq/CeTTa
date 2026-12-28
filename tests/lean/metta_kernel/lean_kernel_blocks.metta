; Inductive blocks with something wrong. The blocks of Blocks.lean come with their proofs, as
; messages. Before a block is declared, its messages are tried with changes, each of which must
; be refused at some message.
!(import! &self "lean_kernel_writer.metta")
!(start)
!(change-state! &ids 1000000)
!(change-state! &block 0)
!(change-state! &held ())
!(change-state! &extra 1000000)

; Two parameters precede a group with one public family and two
; nested families. All three need motives. Only constructors need
; minor premises, including the constructors of nested families.
!(answers "motive, minor and field positions"
   (collapse (kernel:positions 2 3 4)) (Positions 5 8 12))
!(answers "no methods for a constructorless family"
   (collapse (kernel:positions 0 1 0)) (Positions 1 2 2))

; ---- Parts of a message, by the places and keys that lead to them.
(= (get $x $path)
   (case $path
     ((() $x)
      ((cons $i $more)
       (case $x
         (((JsonObject $pairs) (get (value-of $i $pairs) $more))
          ((JsonArray $xs) (get (index-atom $xs $i) $more))
          ($_ (get (index-atom $x $i) $more))))))))
(= (value-of $key $pairs)
   (let (cons (JsonPair $k $x) $more) $pairs (if (== $k $key) $x (value-of $key $more))))

(= (put $x $path $new)
   (case $path
     ((() $new)
      ((cons $i $more)
       (case $x
         (((JsonObject $pairs) (let $ps (put-key $pairs $i $more $new) (JsonObject $ps)))
          ((JsonArray $xs) (let $ys (put-in $xs $i $more $new) (JsonArray $ys)))
          ($_ (put-in $x $i $more $new))))))))
(= (put-in $x $i $path $new)
   (let (cons $first $rest) $x
     (if (== $i 0) (let $y (put $first $path $new) (cons $y $rest))
         (let $ys (put-in $rest (- $i 1) $path $new) (cons $first $ys)))))
(= (put-key $pairs $key $path $new)
   (let (cons (JsonPair $k $x) $more) $pairs
     (if (== $k $key) (let $y (put $x $path $new) (cons (JsonPair $k $y) $more))
         (let $ys (put-key $more $key $path $new) (cons (JsonPair $k $x) $ys)))))

; ---- Trying. CHANGES are (Record PATH NEW), (Types PATH NEW) and (Fields PATH NEW), for the
; messages with these heads. The lines of a try are forgotten afterwards, and those of a change
; have numbers from a million on, so that the lines of the block keep theirs.
(= (try $title $changes $messages)
   (let* (($n (get-state &kernel:line)) ($found (attempt $changes $messages)) ($last (get-state &kernel:line))
          ($_lines (forget-lines $n $last)) ($_n (change-state! &kernel:line $n)) ($_a (change-state! &kernel:asked Nothing)))
     (verdict $title (== $found refused))))
(= (forget-lines $i $n)
   (if (== $i $n) true
       (let $_ (remove-atom &kernel:lines (Line $i $_s $_a $_b $_t)) (forget-lines (+ $i 1) $n))))
(= (attempt $changes $messages)
   (case $messages
     ((() accepted)
      ((cons $m $more)
       (case (collapse (with-changes $changes $m))
         ((() no-such-change)
          ((cons $n ()) (if (== (collapse (kernel:hear $n)) ()) refused (attempt $changes $more)))))))))
(= (with-changes $changes $m)
   (case $changes
     ((() $m)
      ((cons $change $more) (let $n (with-change $change $m) (with-changes $more $n))))))
(= (with-change $change $m)
   (case (Pair $change $m)
     (((Pair (Record $path $new) (Record $_r)) (changed (cons 1 (cons "inductive" $path)) $new $m))
      ((Pair (Types $path $new) (Types $_is)) (changed (cons 1 $path) $new $m))
      ((Pair (Fields $path $new) (Fields $_c $_t)) (changed (cons 1 $path) $new $m))
      ((Pair (Containers $path $new) (Fields $_c $_t)) (changed (cons 2 $path) $new $m))
      ((Pair (Lets $path $new) (Proof $_i $_j $_ks)) (changed (cons 3 $path) $new $m))
      ($_ $m))))
(= (changed $path $new $m)
   (let* (($n (get-state &kernel:line)) ($e (get-state &extra)) ($_e (change-state! &kernel:line $e)) ($y (made $new (get $m $path)))
          ($f (get-state &kernel:line)) ($_f (change-state! &extra $f)) ($_n (change-state! &kernel:line $n)))
     (put $m $path $y)))

; ---- What is put in, made from what stands there. Lines stand for what they prove.
(= (made $new $old)
   (case $new
     (((This $x) $x)
      ((Plus $k) (+ $old $k))
      ((More $x) (let (JsonArray $xs) $old (let $ys (kernel:append $xs ($x)) (JsonArray $ys))))
      (Again (let (JsonArray (cons $x $xs)) $old (JsonArray (cons $x (cons $x $xs)))))
      ((Name $parts) (name $parts))
      ((Term $e) (term $e))
      ((Line-of $e) (typed () $e))
      (Twice (twice $old))
      (Symmetric (step (Symm $old)))
      ; a = a from a = c
      (Left (step (Trans $old (step (Symm $old)))))
      ; the same judgment, resting also on a variable for a proof of P, or for a type
      ((Assuming $n) (through $old (step (Var $n (typed () (Const ("P") ()))))))
      ((With $n) (through $old (step (Var $n (typed () (Sort (Succ Zero)))))))
      ; the sort of the line hidden behind a name, or written otherwise
      (Hidden (hidden $old))
      (Other-sort (other-sort $old))
      ; an equation with the old left side on the right
      (To (let $v (step (Var 50 (typed () (Const ("P") ())))) (step (Beta ($v) $old ($v))))))))
(= (twice $old) ($old $old))
(= (through $i $v)
   (let* (($a (step (Trans $i (step (Symm $i))))) ($k (step (Beta ($v) $a ($v)))) ($j (step (Symm $k))))
     (step (Trans $j (step (Trans $k $i))))))
; A type with the sort Type, or Type 1, as an element of the name of this sort.
(= (hidden $i)
   (let* (((Proved $_s $_a $_b $t) (kernel:line $i)) ((Sort $l) (kernel:form $t)) ($small (kernel:same-level $l (Succ Zero)))
          ($name (if $small "Kind" "Kind2")) ($m (if $small (Succ Zero) (Succ (Succ Zero))))
          ($plain (step (Conv (step (Sort $l $m)) $i))) ($e (step (Equation (name ($name)) 0 ()))))
     (step (Conv (step (Symm $e)) $plain))))
(= (other-sort $i)
   (let* (((Proved $_s $_a $_b $t) (kernel:line $i)) ((Sort $l) (kernel:form $t)))
     (step (Conv (step (Sort $l (Max $l Zero))) $i))))

; ---- The blocks: Many (a list), Tree (one parameter, one index, the fields i, x, kids, f and h,
; of which kids is nested in Many and f a function into the type), Out (whose parameter is
; written otherwise in the type and in the constructor), Even with Odd, and Held with lets.
(= (changes-of $block)
   (case $block
     ((1 ((Try "a block without a line for its type" ((Types () (This ()))))
          (Try "a line too many for the types" ((Types () Twice)))
          (Try "a line for another type" ((Types (0) (Line-of (Pi (Sort (Succ Zero)) (Sort (Succ (Succ Zero))))))))
          (Try "a type that rests on an assumption" ((Types (0) (Assuming 0))))
          (Try "a type whose sort is hidden" ((Types (0) Hidden)))
          (Try "an equation to the type" ((Types (0) To)))))
      (2 (cons (Try "nothing changed but a proof" ((Fields (0) (This ()))))
               (kernel:append (changed-records) (kernel:append (changed-fields) (changed-containers)))))
      (3 ((Try "a parameter that is written otherwise, without a line" ((Fields (0 1) (This ()))))
          (Try "with a line for something else" ((Fields (0 1 0) (Line-of (Const ("A") ())))))
          (Try "with the equation the wrong way round" ((Fields (0 1 0) Symmetric)))
          (Try "with the parameter of the constructor on both sides" ((Fields (0 1 0) Left)))
          (Try "with the parameter of the type on both sides" ((Fields (0 1 0) (Line-of (Sort (Succ Zero))))))
          (Try "with a line that rests on an assumption" ((Fields (0 1 0) (Assuming 50))))
          (Try "with a hidden sort" ((Fields (0 1 0) Hidden)))))
      (4 ((Try "one line for two types" ((Types () (This (0)))))
          (Try "two types with different universe parameters" ((Record ("types" 1 "levelParams") (More 14))))
          (Try "another number of parameters for the second type" ((Record ("types" 1 "numParams") (Plus 1))))
          (Try "a second type with a parameter of another type"
               ((Record ("types" 1 "type") (Term (Pi (Const ("A") ()) (Sort (Succ Zero)))))
                (Types (1) (Line-of (Pi (Const ("A") ()) (Sort (Succ Zero)))))))
          (Try "another list of types for the second recursor" ((Record ("recs" 1 "all") (This (JsonArray ())))))))
      (5 ((Try "lets without their lines" ((Lets () (This ()))))
          (Try "a line for another term" ((Lets (0) (Line-of (Const ("a") ())))))
          (Try "a line that rests on an assumption" ((Lets (0) (Assuming 50))))))
      ($_ ()))))

(= (changed-records) (quote (
  (Try "another name for the type" ((Record ("types" 0 "name") (Name ("Other")))))
  (Try "a universe parameter of the type" ((Record ("types" 0 "levelParams") (More 14))))
  (Try "another type for it" ((Record ("types" 0 "type") (Term (Sort (Succ Zero))))))
  (Try "another list of types" ((Record ("types" 0 "all") (This (JsonArray ())))))
  (Try "a constructor that is not listed" ((Record ("types" 0 "ctors") (This (JsonArray ())))))
  (Try "one parameter more" ((Record ("types" 0 "numParams") (Plus 1))))
  (Try "one parameter less" ((Record ("types" 0 "numParams") (Plus -1))))
  (Try "one index more" ((Record ("types" 0 "numIndices") (Plus 1))))
  (Try "one nested occurrence more" ((Record ("types" 0 "numNested") (Plus 1))))
  (Try "a type that is said not to be recursive" ((Record ("types" 0 "isRec") (This false))))
  (Try "a type that is said not to be reflexive" ((Record ("types" 0 "isReflexive") (This false))))
  (Try "an unsafe type" ((Record ("types" 0 "isUnsafe") (This true))))
  (Try "another name for the constructor" ((Record ("ctors" 0 "name") (Name ("Other")))))
  (Try "a universe parameter of the constructor" ((Record ("ctors" 0 "levelParams") (More 14))))
  (Try "a constructor of another type" ((Record ("ctors" 0 "induct") (Name ("A")))))
  (Try "another place among the constructors" ((Record ("ctors" 0 "cidx") (Plus 1))))
  (Try "one parameter more for the constructor" ((Record ("ctors" 0 "numParams") (Plus 1))))
  (Try "one field more" ((Record ("ctors" 0 "numFields") (Plus 1))))
  (Try "an unsafe constructor" ((Record ("ctors" 0 "isUnsafe") (This true))))
  (Try "a constructor that no type lists" ((Record ("ctors") Again) (Record ("ctors" 0 "name") (Name ("Other")))))
  (Try "another name for the recursor" ((Record ("recs" 0 "name") (Name ("Other")))))
  (Try "a universe parameter more" ((Record ("recs" 0 "levelParams") (More 1))))
  (Try "another type for the recursor" ((Record ("recs" 0 "type") (Term (Pi (Sort (Succ Zero)) (Sort (Succ Zero)))))))
  (Try "another block for the recursor" ((Record ("recs" 0 "all") (This (JsonArray ())))))
  (Try "another number of its parameters" ((Record ("recs" 0 "numParams") (Plus 1))))
  (Try "another number of its motives" ((Record ("recs" 0 "numMotives") (Plus 1))))
  (Try "another number of its minor premises" ((Record ("recs" 0 "numMinors") (Plus 1))))
  (Try "another number of its indices" ((Record ("recs" 0 "numIndices") (Plus 1))))
  (Try "a recursor that is said to compute for every proof" ((Record ("recs" 0 "k") (This true))))
  (Try "an unsafe recursor" ((Record ("recs" 0 "isUnsafe") (This true))))
  (Try "a recursor that belongs to no type" ((Record ("recs") Again) (Record ("recs" 0 "name") (Name ("Other")))))
  (Try "a recursor without its rule" ((Record ("recs" 0 "rules") (This (JsonArray ())))))
  (Try "a rule twice" ((Record ("recs" 0 "rules") Again)))
  (Try "the rule of another constructor" ((Record ("recs" 0 "rules" 0 "ctor") (Name ("Many" "none")))))
  (Try "another number of fields in the rule" ((Record ("recs" 0 "rules" 0 "nfields") (Plus 1))))
  (Try "another value of the rule" ((Record ("recs" 0 "rules" 0 "rhs") (Term (Lam (Sort (Succ Zero)) (Sort (Succ Zero))))))))))

(= (changed-containers) (quote (
  (Try "a container without a proof" ((Containers () (This ()))))
  (Try "a container with two" ((Containers () Twice)))
  (Try "a container without its parameter" ((Containers (0 1) (This ()))))
  (Try "with a parameter too many" ((Containers (0 1) Twice)))
  (Try "with another parameter" ((Containers (0 1 0) (Line-of (Const ("A") ())))))
  (Try "with an equation to its parameter" ((Containers (0 1 0) To)))
  (Try "with a parameter that rests on the container" ((Containers (0 1 0) (With 2))))
  (Try "with a parameter that rests on an assumption" ((Containers (0 1 0) (Assuming 5))))
  (Try "with a parameter at another name of its type" ((Containers (0 1 0) Hidden)))
  (Try "another type for the container" ((Containers (0 2) (Line-of (Const ("A") ())))))
  (Try "its type by an equation to it" ((Containers (0 2) To)))
  (Try "its type, resting on the block" ((Containers (0 2) (With 1))))
  (Try "its type with a hidden sort" ((Containers (0 2) Hidden))))))

(= (changed-fields) (quote (
  (Try "a field missing" ((Fields (0 2) (This ((Field 1 1 None))))))
  (Try "a field of another type" ((Fields (0 2 0 1) (Line-of (Const ("P") ())))))
  (Try "a field read as another type" ((Fields (0 2 0 2) (Line-of (Const ("P") ())))))
  (Try "a field read through an equation to its type" ((Fields (0 2 0 2) To)))
  (Try "a field read in a sort that is written otherwise" ((Fields (0 2 0 2) Other-sort)))
  (Try "a field that rests on an assumption" ((Fields (0 2 0 1) (Assuming 50))))
  (Try "a field read by an assumption" ((Fields (0 2 0 2) (Assuming 50))))
  (Try "a field with a hidden sort" ((Fields (0 2 0 1) Hidden) (Fields (0 2 0 2) Hidden)))
  (Try "a recursive field as one that is none" ((Fields (0 2 2 3) (This None))))
  (Try "a field as a recursive one" ((Fields (0 2 0 3) (This (At 0 0 ())))))
  (Try "a field of the container as one of the type" ((Fields (0 2 2 3 1) (This 0))))
  (Try "a function with no argument" ((Fields (0 2 3 3 2) (This 0))))
  (Try "a function with two arguments" ((Fields (0 2 3 3 2) (This 2))))
  (Try "a function with a word for the number of its arguments" ((Fields (0 2 3 3 2) (This one))))
  (Try "a function into a family with a word for its number" ((Fields (0 2 3 3 1) (This first))))
  (Try "a function into the type without the index" ((Fields (0 2 3 3 3) (This ()))))
  (Try "with an index too many" ((Fields (0 2 3 3 3) Twice)))
  (Try "with another index" ((Fields (0 2 3 3 3 0) (Line-of (Const ("a") ())))))
  (Try "with an index that rests on an assumption" ((Fields (0 2 3 3 3 0) (Assuming 50))))
  (Try "a result without its index" ((Fields (0 3) (This ()))))
  (Try "a result with an index too many" ((Fields (0 3) Twice)))
  (Try "a result at another index" ((Fields (0 3 0) (Line-of (Const ("a") ())))))
  (Try "with an equation to the index" ((Fields (0 3 0) To)))
  (Try "with an index of the result that rests on an assumption" ((Fields (0 3 0) (Assuming 50))))
  (Try "a claim that nobody made" ((Fields (0 1) (This (0))))))))

; ---- The messages of the export. Those of a block are held until its last one.
(= (again $message)
   (let $held (get-state &held)
     (case $message
       (((Record (JsonObject ((JsonPair "inductive" $_i)))) (change-state! &held ($message)))
        ((Proof $_i $_j $_ks)
         (if (== $held ()) (said $message)
             (let* (($k (get-state &block)) ($k1 (+ $k 1)) ($_k (change-state! &block $k1)) ($_h (change-state! &held ()))
                    ($all (kernel:append $held ($message))) ($_ (try-all (changes-of $k1) $all)))
               (say-all $all))))
        ($_ (if (== $held ()) (said $message)
                (let $all (kernel:append $held ($message)) (change-state! &held $all))))))))
(= (try-all $changes $messages)
   (case $changes
     ((() true)
      ((cons (Try $title $change) $more) (let $_ (try $title $change $messages) (try-all $more $messages))))))
(= (say-all $messages) (case $messages ((() true) ((cons $m $more) (let $_ (said $m) (say-all $more))))))
; Exercise reconstruction separately. Corrupt the decoded records of Many
; after the structural checks, keeping its actual witness and environment.
(= (extra-record $question $path)
   (let* (($records (get $question $path)) ($first (car-atom $records)))
     (put $question $path (cons $first $records))))
(= (after-reading $message $question)
   (case $message
     (((Record (JsonObject ((JsonPair "inductive" $info))))
       (let* (($owner (get $info ("types" 0))) ($rec (get $info ("recs" 0)))
              ($_raw (holds "read the historical type" (collapse (let $_ (kernel:do ReadType $owner) true))))
              ($_r (refused "a numeral in place of isRec"
                         (collapse (kernel:do ReadType (put $owner ("isRec") 1)))))
              ($_f (refused "a numeral in place of isReflexive"
                         (collapse (kernel:do ReadType (put $owner ("isReflexive") 0))))))
         (refused "an arbitrary K flag" (collapse (kernel:do ReadRecursor (put $rec ("k") Unknown))))))
      ((Types $lines)
       (let* (($_owner (refused "the constructor claims another owner"
                         (collapse (kernel:block (put $question (2 0 5 1) 0) $lines))))
              ($_index (refused "the constructor claims another position"
                         (collapse (kernel:block (put $question (2 0 5 2) 1) $lines))))
              ($_params (refused "the constructor claims more parameters"
                         (collapse (kernel:block (put $question (2 0 5 3) 2) $lines)))))
         (refused "extra decoded constructor" (collapse (kernel:block (extra-record $question (2)) $lines)))))
      ((Fields $proofs $containers)
       (let* (($_extra (refused "extra decoded recursor"
                          (collapse (kernel:generated (extra-record $question (3)) $proofs $containers))))
              ($_type (changed-fact "type family" $question (1 0 4 1) () $proofs $containers))
              ($_params (changed-fact "type parameters" $question (1 0 4 2) 2 $proofs $containers))
              ($_nested (changed-fact "type nesting" $question (1 0 4 4) 1 $proofs $containers))
              ($_idx (changed-fact "the type gained an index" $question (1 0 4 3) 1 $proofs $containers))
              ($_nf (changed-fact "the constructor gained a field" $question (9 0 3) 1 $proofs $containers))
              ($_nm (changed-fact "a different minor count" $question (3 0 4 4) 1 $proofs $containers))
              ($_ni (changed-fact "a different recursor index count" $question (3 0 4 5) 1 $proofs $containers))
              ($_k (changed-fact "a different recursor K flag" $question (3 0 4 6) true $proofs $containers))
              ($text (get $question (3 0 2 2))) ((Pi $domain $body) (kernel:form $text))
              ($prop (kernel:node (Sort Zero)))
              ($_ty (changed-fact "a different recursor body" $question (3 0 2 2)
                                (kernel:node (Pi $domain $prop)) $proofs $containers))
              ($_param (changed-fact "a different recursor parameter cannot add an unchecked claim"
                         $question (3 0 2 2) (kernel:node (Pi $prop $body)) $proofs $containers))
              ($other (get $question (3 0 3 1 "ctor")))
              ($_ctor (changed-fact "an equation for the other constructor" $question
                                  (3 0 3 0 "ctor") $other $proofs $containers))
              ($_fields (changed-fact "an equation for another field count" $question
                                    (3 0 3 0 "nfields") 1 $proofs $containers))
              ($_body (changed-fact "an equation with another body" $question
                                  (3 0 3 0 "rhs") (get $question (3 0 3 1 "rhs")) $proofs $containers))
              ($_family (changed-fact "recursor family" $question (3 0 4 1) () $proofs $containers))
              ($_rec (changed-fact "recursor parameters" $question (3 0 4 2) 2 $proofs $containers)))
         (changed-fact "recursor motives" $question (3 0 4 3) 2 $proofs $containers)))
      ($_ true))))
(= (changed-fact $what $question $path $other $proofs $containers)
   (let $different (put $question $path $other)
     (refused $what (collapse (kernel:generated $different $proofs $containers)))))
(= (said $message)
   (let $_checked (if (== (get-state &block) 1) (after-reading $message (get-state &kernel:asked)) true)
     (if (== (collapse (kernel:hear $message)) ()) (verdict (the-export $message) false) true)))
!(import! &self "data/blocks.metta")
!(summary blocks)
