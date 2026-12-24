; A small writer of exports for the tests of the kernel. It sends the records of names,
; levels and terms to the kernel, and the steps that type a term by its own form.
;
; Terms are written with numbers for the variables of binders:
;   (Sort L)  (Const NAME LS)  (App F A)  (Lam A B)  (Pi A B)  (Let A V B)
;   (Proj NAME I E)  (Nat N)  (Str CODES)
; NAME is a list of parts. Levels are written as the kernel writes them, (Param 0) is
; called u in the file and (Param 1) is called v.
!(import! &self "../../../lib/lean_kernel.metta")

(= (start)
   (let* (($_a (change-state! &ids 1)) ($_b (change-state! &right 0)) ($_c (change-state! &wrong ()))
          ($_d (change-state! &accepted 0)))
     (kernel:start)))

; ---- Records. Each thing is written once and has the number that this gives.
(= (entry $table $what $tag $x)
   (case (collapse (match &written (Written $table $what $n) $n))
     (((cons $n ()) $n)
      (() (let* (($n (get-state &ids)) ($next (+ $n 1)) ($_ (change-state! &ids $next))
                 (Stored (hear-entry $table $n $tag $x))
                 ($_w (add-atom &written (Written $table $what $n))))
            $n)))))

(= (hear-entry $table $n $tag $x)
   (kernel:hear (Record (JsonObject ((JsonPair $table $n) (JsonPair $tag $x))))))

(= (name $parts) (name-in 0 $parts))
(= (name-in $p $parts)
   (case $parts
     ((() $p)
      ((cons $s $more)
       (let $n (entry "in" (Name $p $s) "str" (JsonObject ((JsonPair "pre" $p) (JsonPair "str" $s))))
         (name-in $n $more))))))

(= (level $l)
   (case $l
     ((Zero 0)
      ((Succ $a) (let $i (level $a) (entry "il" (Succ $i) "succ" $i)))
      ((Max $a $b)
       (let* (($i (level $a)) ($j (level $b))) (entry "il" (Max $i $j) "max" (JsonArray ($i $j)))))
      ((IMax $a $b)
       (let* (($i (level $a)) ($j (level $b))) (entry "il" (IMax $i $j) "imax" (JsonArray ($i $j)))))
      ((Param $k) (let $n (parameter $k) (entry "il" (Param $n) "param" $n))))))

(= (parameter $k) (name ((index-atom ("u" "v" "w") $k))))
(= (parameters $count) (JsonArray (parameters-from 0 $count)))
(= (parameters-from $k $count)
   (if (== $k $count) () (cons (parameter $k) (parameters-from (+ $k 1) $count))))

(= (each-level $ls) (case $ls ((() ()) ((cons $l $more) (cons (level $l) (each-level $more))))))

(= (term $e)
   (case $e
     (((Sort $l) (let $i (level $l) (entry "ie" (Sort $i) "sort" $i)))
      ((Const $c $ls)
       (let* (($n (name $c)) ($us (each-level $ls)))
         (entry "ie" (Const $n $us) "const" (JsonObject ((JsonPair "name" $n) (JsonPair "us" (JsonArray $us)))))))
      ((App $f $a)
       (let* (($i (term $f)) ($j (term $a)))
         (entry "ie" (App $i $j) "app" (JsonObject ((JsonPair "arg" $j) (JsonPair "fn" $i))))))
      ((Lam $a $b)
       (let* (($i (term $a)) ($j (term $b)))
         (entry "ie" (Lam $i $j) "lam" (JsonObject ((JsonPair "body" $j) (JsonPair "type" $i))))))
      ((Pi $a $b)
       (let* (($i (term $a)) ($j (term $b)))
         (entry "ie" (Pi $i $j) "forallE" (JsonObject ((JsonPair "body" $j) (JsonPair "type" $i))))))
      ((Let $a $v $b)
       (let* (($i (term $a)) ($j (term $v)) ($k (term $b)))
         (entry "ie" (Let $i $j $k) "letE"
                (JsonObject ((JsonPair "body" $k) (JsonPair "type" $i) (JsonPair "value" $j))))))
      ((Proj $s $i $a)
       (let* (($n (name $s)) ($j (term $a)))
         (entry "ie" (Proj $n $i $j) "proj"
                (JsonObject ((JsonPair "idx" $i) (JsonPair "struct" $j) (JsonPair "typeName" $n))))))
      ((Nat $k) (entry "ie" (Nat $k) "natVal" $k))
      ((Str $codes) (entry "ie" (Str $codes) "strVal" $codes))
      ($i (entry "ie" (Bound $i) "bvar" $i)))))

; The kernel's own term for a closed one.
(= (known $e) (kernel:at "ie" (term $e)))

; ---- Steps.
(= (step $step) (kernel:hear (Step $step)))

; A line that types a term by its form. CTX are the lines of the variables outside,
; innermost first.
(= (typed $ctx $e)
   (case $e
     (((Sort $l) (step (Sort $l $l)))
      ((Const $c $ls) (let $n (name $c) (step (Const $n $ls $ls))))
      ((App $f $a) (let* (($i (typed $ctx $f)) ($j (typed $ctx $a))) (step (App $i $j))))
      ((Lam $a $b) (bound Lam $ctx $a $b))
      ((Pi $a $b) (bound Pi $ctx $a $b))
      ((Nat $n) (let* (($i (step (Successor $n))) ($j (step (Symm $i)))) (step (Trans $i $j))))
      ($i (index-atom $ctx $i)))))

(= (bound $head $ctx $a $b)
   (let* (($n (size-atom $ctx)) ($i (typed $ctx $a)) ($v (step (Var $n $i)))
          ($j (typed (cons $v $ctx) $b)))
     (step (Bind $head $v $i $j))))

; The line with this number proves A = B : T, for closed terms, and rests on nothing.
(= (proves $i $a $b $t)
   (== (kernel:line $i) (Proved () (known $a) (known $b) (known $t))))

; ---- Declarations.
(= (declare $kind $fields) (kernel:hear (Record (JsonObject ((JsonPair $kind (JsonObject $fields)))))))

(= (axiom-record $c $us $t)
   (let* (($n (name $c)) ($ps (parameters $us)) ($i (term $t)))
     (declare "axiom" ((JsonPair "isUnsafe" false) (JsonPair "levelParams" $ps) (JsonPair "name" $n)
                       (JsonPair "type" $i)))))

(= (assume $c $us $t)
   (let* (($_goal (axiom-record $c $us $t)) ($i (typed () $t))) (kernel:hear (Proof $i () ()))))

(= (value-record $kind $c $us $t $v)
   (let* (($n (name $c)) ($ps (parameters $us)) ($i (term $t)) ($j (term $v))
          ($fields ((JsonPair "levelParams" $ps) (JsonPair "name" $n) (JsonPair "type" $i) (JsonPair "value" $j))))
     (declare $kind (case $kind
       (("thm" $fields)
        ("def" (cons (JsonPair "safety" "safe") $fields))
        ("opaque" (cons (JsonPair "isUnsafe" false) $fields)))))))

; A definition, theorem or opaque constant whose value has its type by its form.
(= (give $kind $c $us $t $v)
   (let* (($_goal (value-record $kind $c $us $t $v)) ($i (typed () $t)) ($j (typed () $v)))
     (kernel:hear (Proof $i $j ()))))

; A definition whose type is proved by the line J.
(= (claim $c $us $t $v $j)
   (let $_goal (value-record "def" $c $us $t $v) (kernel:hear (Proof (typed () $t) $j ()))))

; ---- Messages that were recorded. Each must be answered, and proofs must be accepted.
(= (accepted-again $message)
   (case (collapse (kernel:hear $message))
     ((() (verdict (not-answered $message) false))
      ((Accepted) (let* (($n (get-state &accepted)) ($m (+ $n 1))) (change-state! &accepted $m)))
      ($_ true))))
; The file ends, at least so many proofs were accepted, and these names were assumed.
(= (ended $least $names)
   (let $cs (kernel:each FirstName $names)
     (if (== (collapse (kernel:hear End)) ((Assuming $cs))) (<= $least (get-state &accepted)) false)))
(= (kernel:do FirstName $name) (kernel:name ($name)))

; ---- All that the kernel keeps, space by space and cell by cell.
(= (contents)
   (let* (($a (collapse (match &kernel:pairs $x1 $x1))) ($b (collapse (match &kernel:nodes $x2 $x2)))
          ($c (collapse (match &kernel:terms $x3 $x3))) ($d (collapse (match &kernel:images $x4 $x4)))
          ($e (collapse (match &kernel:lines $x5 $x5))) ($f (collapse (match &kernel:constants $x6 $x6)))
          ($g (collapse (match &kernel:equations $x7 $x7))) ($h (collapse (match &kernel:inductives $x8 $x8)))
          ($i (collapse (match &kernel:assumptions $x9 $x9))) ($j (collapse (match &kernel:licences $y1 $y1)))
          ($k (collapse (match &kernel:file $y2 $y2))) ($l (collapse (match &kernel:expanded $y3 $y3)))
          ($m (collapse (match &kernel:holds $y4 $y4))) ($n (collapse (match &kernel:rendered $y5 $y5))))
     ($a $b $c $d $e $f $g $h $i $j $k $l $m $n)))
(= (cells)
   (let* (($a (get-state &kernel:next)) ($b (get-state &kernel:line)) ($c (get-state &kernel:claims))
          ($d (get-state &kernel:numbers)) ($e (get-state &kernel:asked)))
     ($a $b $c $d $e)))

; ---- Verdicts. FOUND is the collapse of a question to the kernel.
(= (refused $title $found) (verdict $title (== $found ())))
(= (holds $title $found) (verdict $title (== $found (true))))
(= (answers $title $found $answer) (verdict $title (== $found ($answer))))

(= (verdict $title $right)
   (if $right (let* (($n (get-state &right)) ($m (+ $n 1))) (change-state! &right $m))
       (let* (($ts (get-state &wrong)) ($more (cons $title $ts)) ($_ (println! (Wrong $title))))
         (change-state! &wrong $more))))

(= (summary $name)
   (let* (($n (get-state &right)) ($ts (get-state &wrong)) ($m (size-atom $ts)))
     (Summary $name right $n wrong $m)))
