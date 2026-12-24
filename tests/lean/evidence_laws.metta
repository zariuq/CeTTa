; Laws of the evidence-producing Lean program, checked without Lean.
; Each declaration is a closed term with de Bruijn indices, listed record
; by record as an export would list it. A small reader below replays the
; proposed graphs. It shares no code with the program, gives each step one
; telescope and compares terms literally. A graph can cite lines of earlier ones.
!(import! &self "../../lib/lean_packets.metta")

; ---- Writing a term as export records, each distinct term once.
; (At id) is a term already written, (C n) the n-th definition of the file. (N id)
; is the constant with the name id, and (N id l) the same at universe level l.
; (J name i s) is field i of s for the structure with the given name.
(= (field $k $v) (JsonPair $k $v))
(= (entry $id $tag $x) (JsonObject ((field "ie" $id) (field $tag $x))))
(= (scope-fields $a $b)
   (JsonObject ((field "binderInfo" "default") (field "body" $b) (field "name" 2) (field "type" $a))))

(= (citation $name $levels) (JsonObject ((field "name" $name) (field "us" (JsonArray $levels)))))

(= (written $out $term $tag $x)
   (let* (($id (size-atom (collapse (match $out (record $i $r) $i))))
          ($record (entry $id $tag $x))
          ($_a (add-atom $out (record $id $record)))
          ($_b (add-atom $out (known $term $id))))
     $id))

(= (write $out $term)
   (case (collapse (match $out (known $term $id) $id))
     ((($id) $id)
      (() (case $term
            (((At $id) $id)
             ((S $u) (written $out $term "sort" $u))
             ((V $i) (written $out $term "bvar" $i))
             ((C $n) (let* (($name (+ 10 $n)) ($x (citation $name ()))) (written $out $term "const" $x)))
             ((N $name) (let $x (citation $name ()) (written $out $term "const" $x)))
             ((N $name $l) (let $x (citation $name ($l)) (written $out $term "const" $x)))
             ((A $f $x) (let* (($i (write $out $f)) ($j (write $out $x)))
                          (written $out $term "app" (JsonObject ((field "fn" $i) (field "arg" $j))))))
             ((J $name $i $s)
              (let* (($j (write $out $s))
                     ($x (JsonObject ((field "typeName" $name) (field "idx" $i) (field "struct" $j)))))
                (written $out $term "proj" $x)))
             ((L $a $b) (let* (($i (write $out $a)) ($j (write $out $b)) ($x (scope-fields $i $j)))
                          (written $out $term "lam" $x)))
             ((P $a $b) (let* (($i (write $out $a)) ($j (write $out $b)) ($x (scope-fields $i $j)))
                          (written $out $term "forallE" $x)))
             ((Let $a $v $b)
              (let* (($i (write $out $a)) ($k (write $out $v)) ($j (write $out $b))
                     ($x (JsonObject ((field "name" 2) (field "type" $i) (field "value" $k) (field "body" $j)))))
                (written $out $term "letE" $x)))))))))

; One file: the names, the levels one and u, then the terms and declarations
; in order. Every theorem has the universe parameter u, and S 2 is Sort u.
(= (theorem $out $name $type $value) (theorem-over (4) $out $name $type $value))
(= (theorem-over $parameters $out $name $type $value)
   (let* (($t (write $out $type)) ($v (write $out $value)))
     (JsonObject ((field "thm" (JsonObject ((field "name" $name) (field "levelParams" (JsonArray $parameters))
                                            (field "type" $t) (field "value" $v))))))))

(= (definition $out $n (Def $type $value)) (definition-over () $out $n $type $value))
(= (definition $out $n (Over-u $type $value)) (definition-over (4) $out $n $type $value))
(= (definition-over $parameters $out $n $type $value)
   (let* (($name (+ 10 $n)) ($t (write $out $type)) ($v (write $out $value))
          ($hints (JsonObject ((field "regular" $n)))))
     (JsonObject ((field "def" (JsonObject ((field "name" $name) (field "levelParams" (JsonArray $parameters))
                                            (field "type" $t) (field "value" $v) (field "hints" $hints))))))))

(= (definition $out $_n Numbers) (numbers-record $out))
(= (definition $out $_n Claims) (structure-record $out (second-field (Claims)) false))
(= (definition $out $_n Chains) (structure-record $out (second-field (Chains)) true))
(= (definition $out $_n Holding) (held-record $out))
(= (definition $out $n (Theorem $type $value)) (theorem-over () $out (+ 10 $n) $type $value))
(= (definition $out $_n (Axiom $name $type))
   (let $t (write $out $type)
     (JsonObject ((field "axiom" (JsonObject ((field "name" $name) (field "levelParams" (JsonArray ()))
                                              (field "type" $t))))))))

(= (named $id $text) (named-under 0 $id $text))
(= (named-under $parent $id $text)
   (JsonObject ((field "in" $id) (field "str" (JsonObject ((field "pre" $parent) (field "str" $text)))))))

(= (after $n $xs) (if (== $n 0) $xs (let* (($m (- $n 1)) ($rest (cdr-atom $xs))) (after $m $rest))))

; Hand over the records written since the last time, in order.
(= (enter $out)
   (let* (($entered (size-atom (collapse (match $out (entered $i) $i))))
          ($records (collapse (match $out (record $i $r) ($i $r))))
          ($new (after $entered (msort $records))))
     (map-atom $new $e
       (let* ((($i $r) $e) ($_ (add-atom $out (entered $i))))
         (lean:record 2 (History 0 0) 0 $r)))))

; A file that begins with the given definitions.
(= (file $definitions)
   (let* (($_tables (lean:start)) ($out (new-space)) ($graphs (new-space))
          ($_g (change-state! &graphs $graphs)) ($_n (change-state! &count 0))
          ($_ (map-atom ((named 1 "first") (named 2 "x") (named 3 "second") (named 4 "u")
                         (named 11 "one") (named 12 "two") (named 13 "three") (named 20 "N")
                         (named-under 20 21 "z") (named-under 20 22 "s") (named-under 20 23 "rec")
                         (named 30 "T") (named-under 30 31 "mk")
                         (named 40 "Held") (named-under 40 41 "mk") (named-under 40 42 "rec")
                         (named 50 "propext")
                         (JsonObject ((field "il" 1) (field "succ" 0)))
                         (JsonObject ((field "il" 2) (field "param" 4))))
                        $r (lean:record 2 (History 0 0) 0 $r))))
     (defining (File $out (History 0 0)) 1 $definitions)))

(= (defining (File $out $history) $n $definitions)
   (if (== $definitions ()) (File $out $history)
       (let* ((($one $others) (decons-atom $definitions)) ($record (definition $out $n $one))
              ($_ (enter $out)) ($m (+ $n 1))
              ((Proposed $later $packet) (lean:record 2 $history 100000 $record)) ($_kept (kept $packet)))
         (defining (File $out $later) $m $others))))

; The graphs of the file are numbered in the order of the packets, and in a packet the
; formation, the proof, then the lets. What holds no lines has no number.
(= (kept (JsonArray $fields))
   (let* (($formation (keep (index-atom $fields 2))) ($proof (keep (index-atom $fields 3)))
          ((JsonArray $entries) (if (== (size-atom $fields) 5) (index-atom $fields 4) (JsonArray ())))
          ($lets (map-atom $entries $e (keep $e))))
     (Evidence $formation $proof $lets)))

(= (keep $entry)
   (case $entry
     (((JsonArray ()) None)
      ((JsonArray $steps)
       (case (car-atom $steps)
         (((JsonArray $_line)
           (let* (($g (get-state &count)) ($next (+ $g 1)) ($_ (change-state! &count $next))
                  ($graphs (get-state &graphs)) ($_row (add-atom $graphs (graph $g $steps))))
             $g))
          ($_ None)))))))

; The evidence proposed for one more theorem of the file, if any, with an
; allowance of so many questions.
(= (propose $file $name $type $value) (propose-within 100000 $file $name $type $value))
(= (propose-within $allowance (File $out $history) $name $type $value)
   (let* (($theorem (theorem $out $name $type $value))
          ($_ (enter $out))
          ((Proposed $_history $packet) (lean:record 2 $history $allowance $theorem)))
     (kept $packet)))

; ---- An inductive type N with the constructors z : N and s : N -> N. Its names are
; 20 to 22, and 23 is its recursor. S 2 is Sort u, where a motive M maps into.
(= (telescope $op $domains $body)
   (if (== $domains ()) $body
       (let* ((($a $others) (decons-atom $domains)) ($rest (telescope $op $others $body))) ($op $a $rest))))
(= (recursor-domains)   ; M : N -> Sort u, a proof of M z, and a step from M n to M (s n)
   ((P (N 20) (S 2)) (A (V 0) (N 21)) (P (N 20) (P (A (V 2) (V 0)) (A (V 3) (A (N 22) (V 1)))))))
(= (recursor-type)
   (let $domains (append (recursor-domains) ((N 20))) (telescope P $domains (A (V 3) (V 0)))))
(= (recursor-at $level $motive $base $step $n) (A (A (A (A (N 23 $level) $motive) $base) $step) $n))

; The equation of each constructor, which the reader knows by itself.
(= (equation $domains $left $right $type)
   (let* (($l (telescope L $domains $left)) ($r (telescope L $domains $right)) ($t (telescope P $domains $type)))
     (Eq $l $r $t)))
(= (equations Numbers)
   (let* (($z (equation (recursor-domains) (recursor-at 2 (V 2) (V 1) (V 0) (N 21)) (V 1) (A (V 2) (N 21))))
          ($domains (append (recursor-domains) ((N 20))))
          ($s (equation $domains (recursor-at 2 (V 3) (V 2) (V 1) (A (N 22) (V 0)))
                (A (A (V 1) (V 0)) (recursor-at 2 (V 3) (V 2) (V 1) (V 0))) (A (V 3) (A (N 22) (V 0))))))
     ($z $s)))

(= (block-record $family $ctors $recs)
   (JsonObject ((field "inductive" (JsonObject ((field "types" (JsonArray ($family))) (field "ctors" (JsonArray $ctors))
                                                (field "recs" (JsonArray $recs))))))))
(= (family-record $name $type $ctors $parameters $recursive)
   (JsonObject ((field "name" $name) (field "levelParams" (JsonArray ())) (field "type" $type)
                (field "ctors" (JsonArray $ctors))
                (field "numParams" $parameters) (field "numIndices" 0) (field "isRec" $recursive))))
(= (constructor-record $name $type $family $parameters $fields)
   (JsonObject ((field "name" $name) (field "levelParams" (JsonArray ())) (field "type" $type) (field "induct" $family)
                (field "numParams" $parameters) (field "numFields" $fields))))
(= (rule-record $ctor $fields $rhs) (JsonObject ((field "ctor" $ctor) (field "nfields" $fields) (field "rhs" $rhs))))
(= (recursor-record $name $type $parameters $rules)
   (JsonObject ((field "name" $name) (field "levelParams" (JsonArray (4))) (field "type" $type) (field "k" false)
                (field "numParams" $parameters) (field "numMotives" 1) (field "numMinors" (size-atom $rules))
                (field "numIndices" 0)
                (field "rules" (JsonArray $rules)))))

(= (numbers-record $out)
   (let* (($type (write $out (S 1))) ($z (write $out (N 20))) ($s (write $out (P (N 20) (N 20))))
          ($rec (write $out (recursor-type)))
          ((($_e $_l $for-z $_t) ($_f $_m $for-s $_u)) (equations Numbers))
          ($rule-z (write $out $for-z)) ($rule-s (write $out $for-s)))
     (block-record (family-record 20 $type (21 22) 0 true)
                   ((constructor-record 21 $z 20 0 0) (constructor-record 22 $s 20 0 1))
                   ((recursor-record 23 $rec 0 ((rule-record 21 0 $rule-z) (rule-record 22 1 $rule-s)))))))

; ---- A structure T : Type with the fields claim : Prop and proof : claim -> claim, or with
; claim : Prop and next : T. Its names are 30 and 31, for the constructor mk.
(= (claims-of $claim) (P $claim (lift 0 1 $claim)))
(= (second-field $definitions) (if (is-member Claims $definitions) (claims-of (V 0)) (N 30)))
(= (constructor-type $second) (P (S 0) (P $second (N 30))))
(= (field-type $_second 0 $_s) (S 0))
(= (field-type $second 1 $s) (put-in 0 (J 30 0 $s) $second))
(= (structure-record $out $second $recursive)
   (let* (($type (write $out (S 1))) ($mk (write $out (constructor-type $second))))
     (block-record (family-record 30 $type (31) 0 $recursive) ((constructor-record 31 $mk 30 0 2)) ())))

; ---- A predicate Held on propositions with the constructor mk : p -> (p -> p) -> Held p.
; Its names are 40 and 41, and 42 is its recursor: for M : Held p -> Sort u, a function m
; from the proofs h and k to M (mk p h k) gives an element of M t for each t : Held p.
(= (held $p) (A (N 40) $p))
(= (holds-by $p $h $k) (A (A (A (N 41) $p) $h) $k))
(= (held-rule-type) (telescope P ((S 0) (V 0) (claims-of (V 1))) (held (V 2))))
(= (held-domains)
   (let $step (telescope P ((V 1) (claims-of (V 2))) (A (V 2) (holds-by (V 3) (V 1) (V 0))))
     ((S 0) (P (held (V 0)) (S 2)) $step)))
(= (held-recursor-type) (telescope P (append (held-domains) ((held (V 2)))) (A (V 2) (V 0))))
(= (held-recursor-at $level $p $motive $step $t) (A (A (A (A (N 42 $level) $p) $motive) $step) $t))
(= (equations Holding)
   (let* (($domains (append (held-domains) ((V 2) (claims-of (V 3))))) ($major (holds-by (V 4) (V 1) (V 0)))
          ($left (held-recursor-at 2 (V 4) (V 3) (V 2) $major))
          ($e (equation $domains $left (A (A (V 2) (V 1)) (V 0)) (A (V 3) $major))))
     ($e)))
(= (held-record $out)
   (let* (($type (write $out (P (S 0) (S 0)))) ($mk (write $out (held-rule-type)))
          ($rec (write $out (held-recursor-type)))
          ((($_e $_l $right $_t)) (equations Holding)) ($rule (write $out $right)))
     (block-record (family-record 40 $type (41) 1 false) ((constructor-record 41 $mk 40 1 2))
                   ((recursor-record 42 $rec 1 ((rule-record 41 2 $rule)))))))

; ---- The reader. A judgment is (Eq left right type).
(= (lift $k $d $t)
   (case $t
     (((V $i) (if (< $i $k) $t (let $j (+ $i $d) (V $j))))
      ((A $f $x) (A (lift $k $d $f) (lift $k $d $x)))
      ((L $a $b) (L (lift $k $d $a) (lift (+ $k 1) $d $b)))
      ((P $a $b) (P (lift $k $d $a) (lift (+ $k 1) $d $b)))
      ((J $name $i $s) (J $name $i (lift $k $d $s)))
      ($_ $t))))

(= (put-in $k $v $t)
   (case $t
     (((V $i) (if (< $i $k) $t
                  (if (== $i $k) (lift 0 $k $v) (let $j (- $i 1) (V $j)))))
      ((A $f $x) (A (put-in $k $v $f) (put-in $k $v $x)))
      ((L $a $b) (L (put-in $k $v $a) (put-in (+ $k 1) $v $b)))
      ((P $a $b) (P (put-in $k $v $a) (put-in (+ $k 1) $v $b)))
      ((J $name $i $s) (J $name $i (put-in $k $v $s)))
      ($_ $t))))

; The levels that are replayed have no parameters, so a level is a number.
(= (level $l)
   (case $l
     (((JsonArray ("zero")) 0)
      ((JsonArray ("succ" $u)) (+ 1 (level $u)))
      ((JsonArray ("max" $u $v)) (max (level $u) (level $v)))
      ((JsonArray ("imax" $u $v)) (let $r (level $v) (if (== $r 0) 0 (max (level $u) $r)))))))

(= (levels $ls)
   (if (== $ls ()) ()
       (let* ((($l $more) (decons-atom $ls)) ($n (level $l)) ($ns (levels $more))) (cons-atom $n $ns))))

; A declaration over the parameter u, at a level.
(= (at-levels $ls $t) (if (== $ls ()) $t (let ($l) $ls (at-level $l $t))))
(= (at-level $l $t)
   (case $t
     (((S $n) (if (== $n 2) (S $l) $t))
      ((N $id $_u) (N $id $l))
      ((A $f $x) (A (at-level $l $f) (at-level $l $x)))
      ((L $a $b) (L (at-level $l $a) (at-level $l $b)))
      ((P $a $b) (P (at-level $l $a) (at-level $l $b)))
      ((J $name $i $s) (J $name $i (at-level $l $s)))
      ($_ $t))))

(= (constant-at $id $ls) (if (== $ls ()) (N $id) (let ($l) $ls (N $id $l))))
(= (declared $definitions $name)
   (case $name
     ((("one") (let (Over-u $type $_value) (index-atom $definitions 0) (Declared-as 11 $type)))
      (("N") (Declared-as 20 (S 1)))
      (("N" "z") (Declared-as 21 (N 20)))
      (("N" "s") (Declared-as 22 (P (N 20) (N 20))))
      (("N" "rec") (Declared-as 23 (recursor-type)))
      (("T") (Declared-as 30 (S 1)))
      (("T" "mk") (Declared-as 31 (constructor-type (second-field $definitions))))
      (("Held") (Declared-as 40 (P (S 0) (S 0))))
      (("Held" "mk") (Declared-as 41 (held-rule-type)))
      (("Held" "rec") (Declared-as 42 (held-recursor-type))))))

; The n-th of the definitions and theorems without a parameter.
(= (cited $definitions $n $place)
   (let* ((($one $others) (decons-atom $definitions)) ($next (+ $place 1)) ($before (- $n 1)))
     (case $one
       (((Def $type $_value) (if (== $n 1) (Cited $place $type) (cited $others $before $next)))
        ((Theorem $type $_value) (if (== $n 1) (Cited $place $type) (cited $others $before $next)))
        ($_ (cited $others $n $next))))))

(= (read $graph $at $address $context)
   (let* (((Graph $_g $steps $seen $_definitions) $graph) (true (< $address $at)))
     (case (collapse (match $seen (read-at $address $old $j) ($old $j)))
       ((($known) (let ($old $judgment) $known (let true (== $old $context) $judgment)))
        (() (let* (((JsonArray $step) (index-atom $steps $address))
                   ($judgment (if (== (car-atom $step) "Betas") (betas $graph $address $context (cdr-atom $step))
                                  (rule $graph $address $context $step)))
                   ($_ (add-atom $seen (read-at $address $context $judgment))))
              $judgment))))))

; The second field of T may depend on the first. Both fields of
; Held p are proofs, at p and p -> p, respectively. Their parameter
; comes from the type of the subject, including below binders.
(= (projection $definitions (N 30) 1 $n $x)
   (let* (($claims (is-member Claims $definitions))
          (true (or $claims (is-member Chains $definitions)))
          ($sort (if (and $claims (== $n 1)) (S 0) (S 1))))
     (Field 30 (field-type (second-field $definitions) $n $x) $sort)))
(= (projection $definitions (A (N 40) $p) 0 $n $_x)
   (let true (is-member Holding $definitions)
     (Field 40 (case $n ((0 $p) (1 (claims-of $p)))) (S 0))))

(= (reconstruction $definitions (N 30) $x)
   (let true (is-member Claims $definitions) (A (A (N 31) (J 30 0 $x)) (J 30 1 $x))))
(= (reconstruction $definitions (A (N 40) $p) $x)
   (let true (is-member Holding $definitions) (holds-by $p (J 40 0 $x) (J 40 1 $x))))

(= (rule $graph $at $context $step)
   (case $step
     ((("Var" $i) (let $a (lift 0 (+ $i 1) (index-atom $context $i)) (Eq (V $i) (V $i) $a)))
      (("SortEq" $u $v)
       (let* (($m (level $u)) ($n (level $v)) (true (== $m $n)) ($up (+ $m 1)))
         (Eq (S $m) (S $n) (S $up))))
      (("CitedConstant" $n)
       (let* (((Graph $_g $_steps $_seen $definitions) $graph) ((Cited $place $a) (cited $definitions $n 1)))
         (Eq (C $place) (C $place) $a)))
      (("ConstEq" (JsonArray $name) (JsonArray $ls) (JsonArray $ms))
       (let* (((Graph $_g $_steps $_seen $definitions) $graph) ((Declared-as $id $type) (declared $definitions $name))
              ($l (levels $ls)) (true (== $l (levels $ms))) ($c (constant-at $id $l)) ($a (at-levels $l $type)))
         (Eq $c $c $a)))
      (("DefEq" $i $j (JsonArray $ls))
       (let* (((Graph $_g $_steps $_seen $definitions) $graph) ($l (levels $ls)))
         (defining-equation $i $j $l (index-atom $definitions $i))))
      (("App" $i $j)
       (let* (((Eq $f $g (P $a $b)) (read $graph $at $i $context))
              ((Eq $x $y $a) (read $graph $at $j $context))
              ($t (put-in 0 $x $b)))
         (Eq (A $f $x) (A $g $y) $t)))
      (("Lam" $i $j)
       (let* (((Eq $a $c (S $_u)) (read $graph $at $i $context))
              ((Eq $p $q $t) (read $graph $at $j (cons-atom $a $context))))
         (Eq (L $a $p) (L $c $q) (P $a $t))))
      (("Pi" $i $j)
       (let* (((Eq $a $c (S $u)) (read $graph $at $i $context))
              ((Eq $p $q (S $v)) (read $graph $at $j (cons-atom $a $context)))
              ($w (if (== $v 0) 0 (max $u $v))))
         (Eq (P $a $p) (P $c $q) (S $w))))
      (("Conv" $i $j)
       (let* (((Eq $a $c (S $_u)) (read $graph $at $i $context))
              ((Eq $x $y $a) (read $graph $at $j $context)))
         (Eq $x $y $c)))
      (("Symm" $i)
       (let (Eq $x $y $a) (read $graph $at $i $context) (Eq $y $x $a)))
      (("Trans" $i $j)
       (let* (((Eq $x $y $a) (read $graph $at $i $context))
              ((Eq $y $z $a) (read $graph $at $j $context)))
         (Eq $x $z $a)))
      (("Eta" $i)
       (let* (((Eq $f $f (P $a $b)) (read $graph $at $i $context)) ($g (lift 0 1 $f)))
         (Eq (L $a (A $g (V 0))) $f (P $a $b))))
      (("ProofIrrel" $i $j $k)
       (let* (((Eq $a $a (S 0)) (read $graph $at $i $context))
              ((Eq $x $x $a) (read $graph $at $j $context))
              ((Eq $y $y $a) (read $graph $at $k $context)))
         (Eq $x $y $a)))
      (("ProjEq" $n $i $j $k)
       (let* (((Eq $t $t (S $u)) (read $graph $at $i $context))
              ((Eq $x $y $t) (read $graph $at $j $context))
              ((Graph $_g $_steps $_seen $definitions) $graph)
              ((Field $name $a $sort) (projection $definitions $t $u $n $x))
              ((Eq $a $a $sort) (read $graph $at $k $context)))
         (Eq (J $name $n $x) (J $name $n $y) $a)))
      (("ProjBeta" $i $j $k $l)
       (let* (((Eq (J 30 $n $x) (J 30 $n $x) $a) (read $graph $at $i $context)) ((Eq $v $v $a) (read $graph $at $j $context))
              ((Eq $p $p $_t) (read $graph $at $k $context)) ((Eq $q $q $_s) (read $graph $at $l $context))
              (true (== $x (A (A (N 31) $p) $q))) (true (== $v (if (== $n 0) $p $q))))
         (Eq (J 30 $n $x) $v $a)))
      ; Only an element of a structure that does not contain itself.
      (("StructEta" $i $j)
       (let* (((Graph $_g $_steps $_seen $definitions) $graph)
              ((Eq $x $x $t) (read $graph $at $i $context))
              ($y (reconstruction $definitions $t $x))
              ((Eq $y $y $t) (read $graph $at $j $context)))
         (Eq $x $y $t)))
      ; A line of an earlier graph, read again, at the scope without the k innermost variables.
      (("Earlier" $k $h $j)
       (let* (((Graph $g $_steps $_seen $definitions) $graph) (true (< $h $g)) (true (<= $k (size-atom $context)))
              ($steps (steps-of $h)) ($seen (new-space)) ($n (size-atom $steps))
              ((Eq $x $y $a) (read (Graph $h $steps $seen $definitions) $n $j (after $k $context))))
         (Eq (lift 0 $k $x) (lift 0 $k $y) (lift 0 $k $a))))
      (("Weak" $n $i)
       (let* ((true (<= $n (size-atom $context)))
              ((Eq $x $y $a) (read $graph $at $i (after $n $context))))
         (Eq (lift 0 $n $x) (lift 0 $n $y) (lift 0 $n $a)))))))

; A function of n arguments applied to all of them: the number k of variables that
; the scope of the function leaves out, the proofs of the domains and of the body,
; each below the binders before it, and those of the arguments.
(= (betas $graph $at $context $numbers)
   (let* ((($k $premises) (decons-atom $numbers)) (true (<= $k (size-atom $context)))
          (true (== (% (size-atom $premises) 2) 1))
          ($n (/ (- (size-atom $premises) 1) 2)) (true (> $n 0)) ($m (+ $n 1)) ($inputs (after $m $premises))
          ((Function $value $type) (abstraction $graph $at (after $k $context) $n $premises))
          ($f (lift 0 $k $value)) ($t (lift 0 $k $type)))
     (applied-to $graph $at $context $f $f $t $inputs)))

(= (abstraction $graph $at $context $n $premises)
   (let ($i $others) (decons-atom $premises)
     (if (== $n 0) (let (Eq $p $p $t) (read $graph $at $i $context) (Function $p $t))
         (let* (((Eq $a $a (S $_u)) (read $graph $at $i $context)) ($m (- $n 1))
                ((Function $p $t) (abstraction $graph $at (cons-atom $a $context) $m $others)))
           (Function (L $a $p) (P $a $t))))))

(= (applied-to $graph $at $context $term $value $type $inputs)
   (if (== $inputs ()) (Eq $term $value $type)
       (let* ((($i $others) (decons-atom $inputs)) ((P $a $b) $type) ((L $_c $p) $value)
              ((Eq $x $x $a) (read $graph $at $i $context))
              ($v (put-in 0 $x $p)) ($t (put-in 0 $x $b)))
         (applied-to $graph $at $context (A $term $x) $v $t $others))))

(= (defining-equation $i $j $ls $definition)
   (case $definition
     (((Def $a $v) (let* (((Pair 0 ()) (Pair $j $ls)) ($n (+ $i 1))) (Eq (C $n) $v $a)))
      ((Over-u $a $v)
       (let* (((Pair 0 ($l)) (Pair $j $ls)) ($id (+ 11 $i)) ($type (at-level $l $a)) ($value (at-level $l $v)))
         (Eq (N $id $l) $value $type)))
      ($block
       (let* ((($l) $ls) ((Eq $x $y $a) (index-atom (equations $block) $j)) ($left (at-level $l $x))
              ($right (at-level $l $y)) ($type (at-level $l $a)))
         (Eq $left $right $type))))))

; The last step is the root and every step is used.
(= (steps-of $g) (let $graphs (get-state &graphs) (match $graphs (graph $g $steps) $steps)))
(= (replay $g $definitions)
   (let* (($steps (steps-of $g)) ($seen (new-space)) ($n (size-atom $steps))
          ($judgment (read (Graph $g $steps $seen $definitions) $n (- $n 1) ()))
          (true (== $n (size-atom (collapse (match $seen (read-at $a $c $j) $a))))))
     $judgment))

; proved: both graphs replay to exactly the statement. refused: no evidence.
(= (verdict $file $definitions $name $type $value) (verdict-within 100000 $file $definitions $name $type $value))
(= (verdict-within $allowance $file $definitions $name $type $value)
   (case (collapse (propose-within $allowance $file $name $type $value))
     ((() refused)
      (((Evidence $formation $proof ()))
       (if (and (== (collapse (replay $formation $definitions)) ((Eq $type $type (S 0))))
                (== (collapse (replay $proof $definitions)) ((Eq $value $value $type))))
           proved wrong-evidence)))))

(= (given $definitions $type $value) (verdict (file $definitions) $definitions 1 $type $value))
(= (alone $type $value) (given () $type $value))

; ---- Statements. (Arrow a b) does not use its variable.
(= (arrow $a $b) (let $c (lift 0 1 $b) (P $a $c)))
(= (prop) (S 0))
(= (identity-type) (P (prop) (P (V 0) (V 1))))
(= (identity) (L (prop) (L (V 0) (V 0))))
!(test (alone (identity-type) (identity)) proved)
; The same value does not prove that every proposition holds.
!(test (alone (P (prop) (V 0)) (identity)) refused)

; Two variables of one type are two variables, however far apart.
!(test (alone (P (prop) (P (V 0) (P (prop) (P (V 0) (V 3))))) (L (prop) (L (V 0) (L (prop) (L (V 0) (V 2)))))) proved)
!(test (alone (P (prop) (P (V 0) (P (prop) (P (V 0) (V 3))))) (L (prop) (L (V 0) (L (prop) (L (V 0) (V 0)))))) refused)
!(test (alone (P (prop) (P (prop) (P (V 1) (P (V 1) (V 3))))) (L (prop) (L (prop) (L (V 1) (L (V 1) (V 1)))))) proved)
!(test (alone (P (prop) (P (prop) (P (V 1) (P (V 1) (V 3))))) (L (prop) (L (prop) (L (V 1) (L (V 1) (V 0)))))) refused)

; One closed fact serves scopes of different lengths. Its own variables
; must not be taken for those of the scope that uses it.
(= (nested-type) (let $i (identity-type) (P (prop) (P (V 0) (P $i (P $i $i))))))
(= (nested) (let* (($t (identity-type)) ($i (identity))) (L (prop) (L (V 0) (L $t (L $t $i))))))
!(test (alone (nested-type) (nested)) proved)
!(test (alone (let $i (identity-type) (P (prop) (P (V 0) (P $i (P $i (V 3)))))) (nested)) refused)
; The last hypothesis has the right type here, but so does the first.
!(test (alone (nested-type) (let $t (identity-type) (L (prop) (L (V 0) (L $t (L $t (V 1))))))) proved)
!(test (alone (nested-type) (let $t (identity-type) (L (prop) (L (V 0) (L $t (L $t (V 2))))))) refused)

; Every let is proved as it is written, although its body never uses it and
; two of them differ only in the type they claim.
(= (let-claims $value) (let-claims-of (identity-type) $value))
(= (let-claims-of $type $value)
   (let (Evidence $_formation $_proof $lets) (propose (file ()) 1 $type $value)
     (unique-atom (map-atom $lets $g (replay $g ())))))
(= (under-let $type $value $body) (Let $type $value (lift 0 1 $body)))
(= (redundant) (A (L (S 1) (prop)) (prop)))
!(test (let-claims (let $v (identity) (let $inner (under-let (S 1) (prop) $v) (under-let (S 1) (redundant) $inner))))
       (let $b (redundant) ((Eq $b $b (S 1)) (Eq (S 0) (S 0) (S 1)))))
!(test (let-claims (let* (($v (identity)) ($i (identity-type)) ($a (under-let $i $v $v))
                          ($b (under-let (A (L (prop) (V 0)) $i) $v $v)))
                     (under-let $i $v $b)))
       (let* (($v (identity)) ($i (identity-type)) ($t (A (L (prop) (V 0)) $i))) ((Eq $v $v $i) (Eq $v $v $t))))
; Below binders it is a closed statement about a function of the variables that the let
; mentions: for p : P this is the identity. Two lets with one claim need no second proof.
!(test (let-claims (L (prop) (L (V 0) (Let (V 1) (V 0) (V 1))))) ((Eq (identity) (identity) (identity-type))))
!(test (let-claims (L (prop) (L (V 0) (Let (V 1) (V 0) (Let (V 2) (V 1) (V 2)))))) ((Eq (identity) (identity) (identity-type))))
; The types of those variables can mention others: h : R a, for R : P -> Prop and a : P.
(= (about-a-proof $op $body) (telescope $op ((prop) (P (V 0) (prop)) (V 1) (A (V 1) (V 0))) $body))
!(test (let-claims-of (about-a-proof P (A (V 2) (V 1))) (about-a-proof L (Let (A (V 2) (V 1)) (V 0) (V 1))))
       (let* (($f (about-a-proof L (V 0))) ($t (about-a-proof P (A (V 2) (V 1))))) ((Eq $f $f $t))))
; One expression can make two claims, here about p : P and about x : D, for a type D.
!(test (let $e (Let (V 1) (V 0) (V 1))
         (let-claims-of (telescope P ((prop) (V 0) (S 1) (V 0)) (V 3))
                        (telescope L ((prop) (V 0)) (A (telescope L ((V 1) (S 1) (V 0)) (A (L (V 1) (V 4)) $e)) $e))))
       (let* (($f (telescope L ((S 1) (V 0)) (V 0))) ($t (telescope P ((S 1) (V 0)) (V 1))))
         ((Eq $f $f $t) (Eq (identity) (identity) (identity-type)))))

; What only the type of a let mentions counts as well. Here x0 stands in the type of the let and
; x in its value, both propositions, and the binder of x reads neither: two variables.
!(test (let $v (A (L (prop) (L (V 2) (V 0))) (V 0))
         (let-claims-of (P (prop) (P (prop) (identity-type)))
                        (L (prop) (L (prop) (Let (P (V 1) (V 2)) $v (identity))))))
       (let* (($v (A (L (prop) (L (V 2) (V 0))) (V 0))) ($f (L (prop) (L (prop) $v)))
              ($t (P (prop) (P (prop) (P (V 1) (V 2)))))) ((Eq $f $f $t))))
; One part in two scopes that differ in nothing but the variable that the type of its let mentions.
!(test (let* (($e (Let (P (V 0) (V 1)) (L (V 0) (V 0)) (identity))) ($i (identity-type)) ($q (redundant)))
         (let-claims (A (L (P (prop) $i) (A (L (P $q $i) (identity)) (L $q $e))) (L (prop) $e))))
       (let* (($q (redundant)) ($f (L $q (L (V 0) (V 0)))) ($t (P $q (P (V 0) (V 1)))))
         ((Eq $f $f $t) (Eq (identity) (identity) (identity-type)))))

; A fact found for one theorem never proves another that looks like it.
!(test (let* (($file (file ())) ($a (verdict $file () 1 (identity-type) (identity)))
              ($b (verdict $file () 3 (P (prop) (V 0)) (identity)))) ($a $b)) (proved refused))
!(test (let* (($file (file ())) ($a (verdict $file () 1 (nested-type) (nested)))
              ($b (verdict $file () 3 (identity-type) (identity)))) ($a $b)) (proved proved))

; What the allowance does not reach is refused. The next question has the whole
; allowance again.
!(test (let* (($file (file ())) ($a (verdict-within 2 $file () 1 (identity-type) (identity)))
              ($b (verdict $file () 3 (identity-type) (identity)))) ($a $b)) (refused proved))

; A type can compute. The predicate R holds of a proof that reduces to p,
; so it holds of p, and it says nothing about another proposition.
(= (predicate) (P (prop) (P (V 0) (prop))))
(= (computed) (A (A (identity) (V 1)) (V 0)))
(= (computing $from $to $body)
   (Pair (P (predicate) (P (prop) (P (V 0) (P (A (A (V 2) (V 1)) $from) (lift 0 1 $to)))))
         (L (predicate) (L (prop) (L (V 0) (L (A (A (V 2) (V 1)) $from) $body))))))
(= (computes $from $to $body)
   (let (Pair $type $value) (computing $from $to $body) (alone $type $value)))
!(test (computes (computed) (A (A (V 2) (V 1)) (V 0)) (V 0)) proved)
!(test (computes (computed) (V 1) (V 0)) refused)
!(test (computes (computed) (V 1) (V 1)) proved)

; Two binders of one function are two variables, also when terms are only
; compared. Q is a predicate on functions of two arguments of type D.
(= (two-place $d) (let $e (arrow $d $d) (arrow $d $e)))
(= (carries $f $g)
   (let* (($t (two-place (V 0))) ($q (arrow $t (prop))) ($goal (A (V 1) (lift 0 1 $g))))
     (alone (P (S 1) (P $q (P (A (V 0) $f) $goal))) (L (S 1) (L $q (L (A (V 0) $f) (V 0)))))))
(= (pick $i) (L (V 1) (L (V 2) (V $i))))
(= (redundant-pick $i) (L (V 1) (L (V 2) (A (L (V 3) (V 0)) (V $i)))))
!(test (carries (pick 1) (pick 1)) proved)
!(test (carries (pick 1) (pick 0)) refused)
!(test (carries (pick 1) (redundant-pick 1)) proved)
!(test (carries (pick 1) (redundant-pick 0)) refused)

; The variable of a binder is none of those that either side mentions. The scope is
; D : Type, x : D and a predicate Q on functions from D to D, which holds of f.
(= (of-one-argument $f $g)
   (let $q (P (P (V 1) (V 2)) (prop))
     (alone (P (S 1) (P (V 0) (P $q (P (A (V 0) $f) (A (V 1) (lift 0 1 $g))))))
            (L (S 1) (L (V 0) (L $q (L (A (V 0) $f) (V 0))))))))
(= (returns-it) (L (V 2) (V 0)))
(= (returns-x) (L (V 2) (V 2)))
!(test (of-one-argument (returns-it) (returns-it)) proved)
!(test (of-one-argument (returns-x) (returns-x)) proved)
!(test (of-one-argument (returns-it) (returns-x)) refused)
!(test (of-one-argument (returns-x) (returns-it)) refused)

; A function is equal to the abstraction that applies it. The scope is
; D : Type, f and g : D -> D -> D and the predicate Q.
(= (same-function $f $g)
   (let* (($t (two-place (V 0))) ($q (P (two-place (V 2)) (prop))) ($goal (A (V 1) (lift 0 1 $g)))
          ($u (two-place (V 1))))
     (alone (P (S 1) (P $t (P $u (P $q (P (A (V 0) $f) $goal)))))
            (L (S 1) (L $t (L $u (L $q (L (A (V 0) $f) (V 0)))))))))
(= (applied $f $x $y) (L (V 3) (L (V 4) (A (A $f $x) $y))))
!(test (same-function (V 2) (applied (V 4) (V 1) (V 0))) proved)
!(test (same-function (applied (V 4) (V 1) (V 0)) (V 2)) proved)
!(test (same-function (V 2) (L (V 3) (A (V 3) (V 0)))) proved)
!(test (same-function (V 2) (applied (V 3) (V 1) (V 0))) refused)
!(test (same-function (V 2) (applied (V 4) (V 0) (V 1))) refused)

; Products over different domains are different propositions.
(= (domains $i $j)
   (alone (P (S 1) (P (S 1) (P (P (prop) (prop))
            (P (prop) (P (A (V 1) (P (V $i) (V 1))) (let $k (+ $j 1) (A (V 2) (P (V $k) (V 2)))))))))
          (L (S 1) (L (S 1) (L (P (prop) (prop)) (L (prop) (L (A (V 1) (P (V $i) (V 1))) (V 0))))))))
!(test (domains 3 3) proved)
!(test (domains 3 2) refused)

; A function of four arguments whose type mentions its third argument below
; a further binder, applied where its type has to be inferred.
(= (dependent) (L (prop) (L (P (V 0) (prop)) (L (V 1) (L (A (V 1) (V 0)) (V 0))))))
(= (dependent-use $value)
   (alone (P (prop) (P (P (V 0) (prop)) (P (V 1) (P (V 2) (P (A (V 2) (V 1)) (A (V 3) (V 2)))))))
          (L (prop) (L (P (V 0) (prop)) (L (V 1) (L (V 2) (L (A (V 2) (V 1)) $value)))))))
!(test (dependent-use (A (A (A (A (dependent) (V 4)) (V 3)) (V 2)) (V 0))) proved)
!(test (dependent-use (A (A (A (A (dependent) (V 4)) (V 3)) (V 2)) (V 1))) refused)

; The type of a result can be an argument. The scope is P : Prop, D : Type, p : P, x and y : D
; and a predicate q on D, which holds of (fun (A : Type) (z : A) => z) D x. So it holds of x.
(= (at-its-type $goal)
   (let $h (A (V 0) (A (A (L (S 1) (L (V 0) (V 0))) (V 4)) (V 2)))
     (alone (P (prop) (P (S 1) (P (V 1) (P (V 1) (P (V 2) (P (P (V 3) (prop)) (P $h (A (V 1) $goal))))))))
            (L (prop) (L (S 1) (L (V 1) (L (V 1) (L (V 2) (L (P (V 3) (prop)) (L $h (V 0)))))))))))
!(test (at-its-type (V 3)) proved)
!(test (at-its-type (V 2)) refused)

; Two proofs of one proposition are equal. Two elements of a type are not.
(= (about-two $sort)
   (alone (P (S $sort) (P (P (V 0) (prop)) (P (V 1) (P (V 2) (P (A (V 2) (V 1)) (A (V 3) (V 1)))))))
          (L (S $sort) (L (P (V 0) (prop)) (L (V 1) (L (V 2) (L (A (V 2) (V 1)) (V 0))))))))
!(test (about-two 0) proved)
!(test (about-two 1) refused)

; A definition stands for its value and for nothing else. Here it says that a
; proposition implies itself, or that it holds.
(= (implies-itself) (Def (P (prop) (prop)) (L (prop) (P (V 0) (V 1)))))
(= (holds) (Def (P (prop) (prop)) (L (prop) (V 0))))
!(test (given ((implies-itself)) (P (prop) (A (C 1) (V 0))) (identity)) proved)
!(test (given ((holds)) (P (prop) (A (C 1) (V 0))) (identity)) refused)
!(test (given ((holds) (implies-itself)) (P (prop) (A (C 2) (V 0))) (identity)) proved)
!(test (given ((holds) (implies-itself)) (P (prop) (A (C 1) (V 0))) (identity)) refused)
!(test (given ((holds) (implies-itself)) (P (prop) (A (C 2) (A (C 1) (V 0))))
              (L (prop) (L (A (C 1) (V 0)) (V 0)))) proved)
!(test (given ((holds) (implies-itself)) (P (prop) (P (A (C 2) (V 0)) (A (C 1) (V 1))))
              (L (prop) (L (A (C 2) (V 0)) (V 0)))) refused)

; A definition over a universe u says that every predicate on Sort u holds of x if
; it holds of x. That is another proposition at each level.
(= (about-sorts) (Over-u (prop) (P (P (S 2) (prop)) (P (S 2) (P (A (V 1) (V 0)) (A (V 2) (V 1)))))))
(= (from-level $i $j) (given ((about-sorts)) (P (N 11 $i) (N 11 $j)) (L (N 11 $i) (V 0))))
!(test (from-level 0 0) proved)
!(test (from-level 1 1) proved)
!(test (from-level 0 1) refused)
!(test (from-level 1 0) refused)
; The parameter u of the theorem is no level in particular.
!(test (from-level 2 1) refused)
!(test (from-level 1 2) refused)

(= (times $n $f $x) (if (== $n 0) $x (let* (($m (- $n 1)) ($y ($f $x))) (times $m $f $y))))

; A proposition by recursion on a number n : N, for p and q : Prop. STEP may use the
; proposition for the number below, (V 0). It is claimed to imply GOAL.
(= (recursion $base $step $n) (recursor-at 1 (L (N 20) (prop)) $base (L (N 20) (L (prop) $step)) $n))
(= (by-recursion $base $step $n $goal)
   (let* (($h (recursion $base $step $n)) ($g (lift 0 1 $goal)))
     (given (Numbers) (P (prop) (P (prop) (P $h $g))) (L (prop) (L (prop) (L $h (V 0)))))))
(= (number $n) (times $n (|-> ($x) (A (N 22) $x)) (N 21)))
!(test (by-recursion (V 1) (V 2) (number 0) (V 1)) proved)
!(test (by-recursion (V 1) (V 2) (number 0) (V 0)) refused)
!(test (by-recursion (V 1) (V 2) (number 1) (V 0)) proved)
!(test (by-recursion (V 1) (V 2) (number 1) (V 1)) refused)
!(test (by-recursion (V 1) (V 0) (number 3) (V 1)) proved)
!(test (by-recursion (V 1) (P (V 0) (V 4)) (number 2) (P (P (V 1) (V 2)) (V 2))) proved)
!(test (by-recursion (V 1) (P (V 0) (V 4)) (number 2) (P (V 1) (V 2))) refused)
; For a variable n nothing computes. Then two recursions agree if their parts do.
(= (for-any-number $step)
   (let* (($h (recursion (V 2) (V 3) (V 0))) ($g (lift 0 1 (recursion (V 2) $step (V 0)))))
     (given (Numbers) (P (prop) (P (prop) (P (N 20) (P $h $g)))) (L (prop) (L (prop) (L (N 20) (L $h (V 0))))))))
!(test (for-any-number (A (L (prop) (V 0)) (V 3))) proved)
!(test (for-any-number (V 4)) refused)

; A field of an element x of the structure T. Its type can mention the field before
; it, and so x. The proof of x says that the claim of x implies itself.
(= (about-claims $type $value) (given (Claims) $type $value))
(= (proof-of $x) (A (L (N 30) (J 30 1 (V 0))) $x))
!(test (about-claims (P (N 30) (claims-of (J 30 0 (V 0)))) (L (N 30) (J 30 1 (V 0)))) proved)
!(test (about-claims (P (N 30) (P (N 30) (claims-of (J 30 0 (V 0))))) (L (N 30) (L (N 30) (proof-of (V 0))))) proved)
!(test (about-claims (P (N 30) (P (N 30) (claims-of (J 30 0 (V 1))))) (L (N 30) (L (N 30) (proof-of (V 1))))) proved)
!(test (about-claims (P (N 30) (P (N 30) (claims-of (J 30 0 (V 1))))) (L (N 30) (L (N 30) (proof-of (V 0))))) refused)
; The claim of mk p h is p, for p : Prop and h : p -> p.
(= (from-claim $goal)
   (let $claim (J 30 0 (A (A (N 31) (V 1)) (V 0)))
     (about-claims (P (prop) (P (claims-of (V 0)) (P $claim $goal)))
                   (L (prop) (L (claims-of (V 0)) (L $claim (V 0)))))))
!(test (from-claim (V 2)) proved)
!(test (from-claim (claims-of (V 2))) refused)
; An element is the structure of its fields, and no other one. The scope is x and y : T
; and a predicate Q on T, which holds of x.
(= (same-structure $kind $z)
   (let $bind (|-> ($op $body) (telescope $op ((N 30) (N 30) (P (N 30) (prop)) (A (V 0) (V 2))) $body))
     (given ($kind) ($bind P (A (V 1) $z)) ($bind L (V 0)))))
(= (rebuilt $x) (A (A (N 31) (J 30 0 $x)) (J 30 1 $x)))
!(test (same-structure Claims (V 3)) proved)
!(test (same-structure Claims (rebuilt (V 3))) proved)
!(test (same-structure Claims (V 2)) refused)
!(test (same-structure Claims (rebuilt (V 2))) refused)
; That does not hold for a type that contains itself. A field is its argument there as well:
; the second field of mk p x is x.
!(test (same-structure Chains (V 3)) proved)
!(test (same-structure Chains (rebuilt (V 3))) refused)
!(test (same-structure Chains (J 30 1 (A (A (N 31) (identity-type)) (V 3)))) proved)
!(test (same-structure Chains (J 30 1 (A (A (N 31) (identity-type)) (V 2)))) refused)

; Only the two proof fields of Held p are available. A recursive
; structure permits projection but has no corresponding eta step.
(= (from-held $i $goal)
   (given (Holding) (P (prop) (P (held (V 0)) $goal))
                    (L (prop) (L (held (V 0)) (J 40 $i (V 0))))))
!(test (from-held 0 (V 1)) proved)
!(test (from-held 0 (claims-of (V 1))) refused)
!(test (from-held 1 (claims-of (V 1))) proved)
!(test (from-held 1 (V 1)) refused)
!(test (collapse (projection (Holding) (held (V 1)) 0 2 (V 0))) ())
!(test (collapse (projection (Holding) (held (V 1)) 1 0 (V 0))) ())
!(test (collapse (reconstruction (Chains) (N 30) (V 0))) ())
!(test (collapse (reconstruction (Claims) (held (V 1)) (V 0))) ())

; A proposition by recursion on a proof t of Held p, for q and r : Prop. STEP may use
; the proofs h and k that t is made from. It is claimed to imply GOAL.
(= (by-proof $definitions $p $step $t $goal)
   (let $premise (held-recursor-at 1 $p (L (held $p) (S 0)) (L $p (L (claims-of $p) $step)) $t)
     (given $definitions (P (prop) (P (prop) (P $premise $goal))) (L (prop) (L (prop) (L $premise (V 0)))))))
(= (made) (holds-by (identity-type) (identity) (L (identity-type) (V 0))))
(= (by-constructor $step $goal) (by-proof (Holding) (identity-type) $step (made) $goal))
!(test (by-constructor (V 3) (V 2)) proved)
!(test (by-constructor (V 3) (V 1)) refused)
; A theorem has no equation. But all proofs of a proposition are equal, so the
; recursion gives the same for it as for a proof by the constructor.
(= (by-theorem $step $goal)
   (let $theorem (Theorem (held (identity-type)) (made))
     (by-proof (Holding $theorem) (identity-type) $step (C 2) $goal)))
!(test (by-theorem (V 3) (V 2)) proved)
!(test (by-theorem (V 3) (V 1)) refused)
; Nor does it matter that the theorem is applied to a variable, here to the r above.
(= (by-theorem-of-r $step $goal)
   (let $theorem (Theorem (P (prop) (held (identity-type))) (L (prop) (made)))
     (by-proof (Holding $theorem) (identity-type) $step (A (C 2) (V 0)) $goal)))
!(test (by-theorem-of-r (V 3) (V 2)) proved)
!(test (by-theorem-of-r (V 3) (V 1)) refused)

; An axiom is a claim, and the verifier decides about it. But one with the name of an
; axiom of Lean has to say the same. This one says that every proposition holds.
(= (file-with $definitions) (if (== (collapse (file $definitions)) ()) refused accepted))
!(test (file-with ((Axiom 1 (P (prop) (V 0))))) accepted)
!(test (file-with ((Axiom 50 (P (prop) (V 0))))) refused)

; ---- Two more definitions. The second one ignores its argument. The third
; takes 2^n steps to compute, when it is given the numeral n, and then returns
; its second argument. A numeral n repeats a function n times.
(= (ignores) (Def (P (prop) (prop)) (L (prop) (identity-type))))
(= (on-props) (P (prop) (prop)))
(= (numeral $type $n)
   (let* (($f (P $type (lift 0 1 $type))) ($t (lift 0 1 $type)))
     (L $f (L $t (times $n (|-> ($x) (A (V 1) $x)) (V 0))))))
(= (numeral-type) (let $f (arrow (on-props) (on-props)) (arrow $f $f)))
(= (takes-long)
   (Def (arrow (numeral-type) (on-props))
        (L (numeral-type) (L (prop) (A (A (A (V 1) (numeral (prop) 2)) (L (prop) (V 0))) (V 0))))))

; ---- Growth. Time is the measure that sees all the work. A family gives a
; theorem for each size, and what counts is the number of records that the
; theorem adds to the file. The time may grow with the square of that, ten
; times over. This leaves room for another program and for a busy machine, and
; none for work that doubles again and again.
(= (timed $definitions $family $size)
   (let* (($file (file $definitions)) ((File $out $history) $file)
          ($before (written-so-far $out)) ((Pair $type $value) ($family $file $size))
          ($theorem (theorem $out 1 $type $value)) ($_ (enter $out)) ($after (written-so-far $out))
          ($start (system:monotonic-ns))
          ($found (collapse (lean:record 2 $history 1000000 $theorem)))
          ($stop (system:monotonic-ns)))
     (Run (- $after $before) (- $stop $start) (if (== $found ()) refused proposed))))
(= (written-so-far $out) (size-atom (collapse (match $out (record $i $r) $i))))

(= (growth $run $sizes)
   (let* ((($first $others) (decons-atom $sizes))
          ((Run $n $a $answer) ($run $first)) ((Run $_n $b $_answer) ($run $first))
          ($time (max 1000000 (min $a $b))))
     (if (mild $run (Run $n $time $answer) $others) $answer steep)))

(= (mild $run $first $sizes)
   (if (== $sizes ()) true
       (let ($size $others) (decons-atom $sizes)
         (if (if (allowed $first ($run $size)) true (allowed $first ($run $size)))
             (mild $run $first $others) false))))

(= (allowed (Run $n $time $answer) (Run $m $more $same))
   (if (== $answer $same) (<= (* $more (* $n $n)) (* 10 (* $time (* $m $m)))) false))

(= (growing $family $sizes) (growing-in ((implies-itself) (ignores) (takes-long)) $family $sizes))
(= (growing-in $definitions $family $sizes) (growth (|-> ($size) (timed $definitions $family $size)) $sizes))

; Work that doubles with the size is not mild.
(= (doubled $n) (if (== $n 0) 1 (let* (($m (- $n 1)) ($a (doubled $m)) ($b (doubled $m))) (+ $a $b))))
(= (doubling $n)
   (let* (($start (system:monotonic-ns)) ($_ (doubled $n)) ($stop (system:monotonic-ns)))
     (Run $n (- $stop $start) proposed)))
!(test (growth doubling (8 12 16 20 24)) steep)

(= (indices $n) (if (== $n 0) () (let* (($m (- $n 1)) ($rest (indices $m))) (cons-atom $n $rest))))

; The same small theorem under unused binders. A domain of the given size
; mentions the proposition bound outermost, so every binder writes it with
; other indices. All binders have one domain, or each has its own.
(= (long $base $size) (times $size (|-> ($a) (P $a (lift 0 1 $base))) $base))
(= (chained $k $p) (times $k (|-> ($a) (P (V $p) (lift 0 1 $a))) (V $p)))
(= (under-domains $size $domain)
   (let* (($t (identity-type)) ($v (identity))
          ((Pair $type $value)
           (foldl-atom (indices $size) (Pair $t $v) $pair $k
             (let* (((Pair $u $w) $pair) ($depth (- $k 1)) ($d ($domain $k $depth)))
               (Pair (P $d $u) (L $d $w))))))
     (Pair (P (prop) $type) (L (prop) $value))))
(= (one-domain $_file $size)
   (under-domains $size (|-> ($_k $depth) (long (V $depth) $size))))
(= (own-domains $_file $size)
   (under-domains $size (|-> ($k $depth) (long (chained $k $depth) $size))))
!(test (growing one-domain (4 8 16)) proposed)
!(test (growing own-domains (3 6 12)) proposed)

; One argument used many times, or as many different arguments. The scope
; is P : Prop, f : P -> ... -> P, h : P -> P, k : P -> P, x : P.
(= (curried $n $i) (if (== $n 0) (V $i) (let* (($m (- $n 1)) ($j (+ $i 1)) ($rest (curried $m $j))) (P (V $i) $rest))))
(= (in-scope $n $body)
   (let* (($f (curried $n 0)) ($g (P (V 1) (V 2))) ($k (P (V 2) (V 3))))
     (Pair (P (prop) (P $f (P $g (P $k (P (V 3) (V 4))))))
           (L (prop) (L $f (L $g (L $k (L (V 3) $body))))))))
(= (apply-to $f $xs) (foldl-atom $xs $f $g $x (A $g $x)))
(= (h-times $n $x) (times $n (|-> ($y) (A (V 2) $y)) $x))
(= (one-argument $_file $size)
   (let* (($e (h-times $size (V 0))) ($es (map-atom (indices $size) $k $e)) ($body (apply-to (V 3) $es)))
     (in-scope $size $body)))
(= (own-arguments $_file $size)
   (let* (($es (map-atom (indices $size) $k (let $y (times $k (|-> ($z) (A (V 1) $z)) (V 0)) (h-times $size $y))))
          ($body (apply-to (V 3) $es)))
     (in-scope $size $body)))
!(test (growing one-argument (8 16 32)) proposed)
!(test (growing own-arguments (4 8 12)) proposed)

; A tower of applications doubles its tree at each level, not its work.
(= (level-of $out $size)
   (if (== $size 0) (write $out (V 0))
       (let* (($below (- $size 1)) ($t (level-of $out $below)))
         (write $out (A (A (V 3) (At $t)) (At $t))))))
(= (tower (File $out $_h) $size) (let $top (level-of $out $size) (in-scope 2 (At $top))))
!(test (growing tower (8 10 12 14 16 32)) proposed)

; A chain of pairs of lets. Both values of a level use both values of the
; level below, so the term written out would double at each level.
(= (paired $size $depth)
   (let* (($p (+ 4 $depth)) ($f (+ 3 $depth)) ($q (+ 5 $depth)) ($g (+ 4 $depth)))
     (if (== $size 0) (A (A (V $f) (V 1)) (V 0))
         (let* (($below (- $size 1)) ($deeper (+ $depth 2)) ($rest (paired $below $deeper)))
           (Let (V $p) (A (A (V $f) (V 1)) (V 0)) (Let (V $q) (A (A (V $g) (V 1)) (V 2)) $rest))))))
(= (lets $_file $size)
   (let* (($chain (paired $size 2)) ($body (Let (V 4) (A (V 2) (V 0)) (Let (V 5) (A (V 2) (V 1)) $chain))))
     (in-scope 2 $body)))
!(test (growing lets (2 4 8 16 32)) proposed)

; A let in a shared part. Each level is a let whose value uses the level below twice, so
; the lets double at each level where the term is written out, and each is proved once.
(= (let-level $out $size)
   (if (== $size 0) (write $out (V 0))
       (let* (($below (- $size 1)) ($t (let-level $out $below)))
         (write $out (Let (V 4) (A (A (V 3) (At $t)) (At $t)) (V 0))))))
(= (shared-lets (File $out $_h) $size) (let $top (let-level $out $size) (in-scope 2 (At $top))))
!(test (growing shared-lets (4 8 12 16 32)) proposed)

; The same chain around a proof r c : R c, which a function makes from its argument.
; The scope is P : Prop, R : P -> Prop, f : P -> P -> P, r : (y : P) -> R y and a : P, and
; below that k more binders. The chain begins with f x x and ends with H c, where H
; is R or r, so the type of the function's result contains all of it.
(= (chained-from $x $end $k $size)
   (let* (($f (+ 2 $k)) ($p (+ 4 $k)) ($y (+ $x 1)) ($g (+ 3 $k)) ($q (+ 5 $k)) ($deeper (+ $k 2))
          ($rest (linked $end $deeper $size)))
     (Let (V $p) (A (A (V $f) (V $x)) (V $x)) (Let (V $q) (A (A (V $g) (V $y)) (V 0)) $rest))))
(= (linked $end $k $size)
   (let* (($f (+ 2 $k)) ($p (+ 4 $k)) ($g (+ 3 $k)) ($q (+ 5 $k)) ($h (+ $end $k)))
     (if (== $size 0) (A (V $h) (A (A (V $f) (V 1)) (V 0)))
         (let* (($below (- $size 1)) ($deeper (+ $k 2)) ($rest (linked $end $deeper $below)))
           (Let (V $p) (A (A (V $f) (V 1)) (V 0)) (Let (V $q) (A (A (V $g) (V 1)) (V 2)) $rest))))))
(= (chain-in-type $_file $size)
   (let* (($goal (chained-from 0 3 0 $size)) ($function (L (V 4) (chained-from 0 1 1 $size))))
     (Pair (P (prop) (P (P (V 0) (prop)) (P (P (V 1) (P (V 2) (V 3))) (P (P (V 2) (A (V 2) (V 0))) (P (V 3) $goal)))))
           (L (prop) (L (P (V 0) (prop)) (L (P (V 1) (P (V 2) (V 3)))
             (L (P (V 2) (A (V 2) (V 0))) (L (V 3) (A $function (V 0))))))))))
!(test (growing chain-in-type (2 4 8 16 32)) proposed)

; Two ways to write one tower. Its leaf is h x, or a variable that stands
; for h x. Their equality is settled once for each pair of parts. A
; predicate that holds of the first holds of the second.
(= (raised $out $size $f $leaf)
   (if (== $size 0) (write $out $leaf)
       (let* (($below (- $size 1)) ($t (raised $out $below $f $leaf)))
         (write $out (A (A $f (At $t)) (At $t))))))
(= (two-towers (File $out $_h) $size)
   (let* (($a (raised $out $size (V 2) (A (V 1) (V 0))))
          ($b (raised $out $size (V 4) (V 0)))
          ($body (L (A (V 3) (At $a)) (V 0)))
          ($goal (A (V 4) (A (L (V 5) (At $b)) (A (V 2) (V 1))))))
     (Pair (P (prop) (P (P (V 0) (prop)) (P (P (V 1) (P (V 2) (V 3))) (P (P (V 2) (V 3))
             (P (V 3) (P (A (V 3) (At $a)) $goal))))))
           (L (prop) (L (P (V 0) (prop)) (L (P (V 1) (P (V 2) (V 3))) (L (P (V 2) (V 3)) (L (V 3) $body))))))))
!(test (growing two-towers (4 8 12 24)) proposed)

; One function used at many types. Each use opens its body once more. The
; body mentions nothing new, so the work inside it is done once.
; Scope: P : Prop, h : P -> P, f : (P -> T_1) -> .. -> P, where T_i is P
; written with a discarded argument P -> .. -> P of its own.
(= (wrapped $n $p $q)
   (if (== $n 0) (V $p)
       (let* (($m (- $n 1)) ($p1 (+ $p 1)) ($q1 (P $q (V $p1))) ($inner (+ $p 2))
              ($t (P (V $p) (A (L (prop) (V $inner)) (lift 0 1 $q1)))) ($rest (wrapped $m $p1 (lift 0 1 $q1))))
         (P $t $rest))))
(= (one-function $_file $size)
   (let* (($f (wrapped $size 1 (V 1))) ($g (L (V 2) (times $size (|-> ($y) (A (V 2) $y)) (V 0))))
          ($body (foldl-atom (indices $size) (V 0) $e $_k (A $e $g))))
     (Pair (P (prop) (P (P (V 0) (V 1)) (P $f (V 2)))) (L (prop) (L (P (V 0) (V 1)) (L $f $body))))))
!(test (growing one-function (4 8 16)) proposed)

; A function of many arguments, applied to all of them. Its type has to be
; inferred, one product for each argument.
(= (many-arguments $_file $size)
   (let* (($f (foldl-atom (indices $size) (let $top (- $size 1) (V $top)) $e $k (L (V $k) $e)))
          ($body (foldl-atom (indices $size) $f $e $_k (A $e (V 0)))))
     (Pair (P (prop) (P (V 0) (V 1))) (L (prop) (L (V 0) $body)))))
!(test (growing many-arguments (8 12 16 32)) proposed)

; The type A -> A -> .. -> A lives in the universe u of A itself. F is a
; predicate on types of that universe.
(= (arrows $_file $size)
   (let* (($f (P (S 2) (prop))) ($holds (A (V 0) (curried $size 1))))
     (Pair (P (S 2) (P $f (arrow $holds $holds))) (L (S 2) (L $f (L $holds (V 0)))))))
!(test (growing arrows (6 9 12 24)) proposed)

; The parts of a term below many binders of one type A. The scope of these
; families is A : Type, g : A -> (A -> A) -> (A -> A) -> A, h and k : A -> A -> A,
; P : Prop and p : P. The term is an argument that a function discards.
(= (below-binders $term)
   (let* (($a (arrow (V 0) (V 0))) ($g (arrow (V 0) (arrow $a (arrow $a (V 0))))) ($discard (L (P (V 5) (V 6)) (V 1))))
     (Pair (P (S 1) (P $g (P (two-place (V 1)) (P (two-place (V 2)) (P (prop) (P (V 0) (V 1)))))))
           (L (S 1) (L $g (L (two-place (V 1)) (L (two-place (V 2)) (L (prop) (L (V 0) (A $discard $term))))))))))
(= (outer-variable $name $depth) (let $i (+ $name $depth) (V $i)))
(= (A-at $d) (outer-variable 5 $d))
(= (g-at $d) (outer-variable 4 $d))
(= (h-at $d) (outer-variable 3 $d))
(= (k-at $d) (outer-variable 2 $d))

; Two functions of one argument contain one open term, level after level.
; Both also mention the argument of the function around them.
(= (twins (File $out $_h) $size)
   (let* (($t (twin $out $size 1)) ($a (A-at 0)) ($i (write $out (L $a (At $t))))) (below-binders (At $i))))
(= (twin $out $n $d)
   (if (== $n 0) (write $out (V 0))
       (let* (($m (- $n 1)) ($e (+ $d 1)) ($t (twin $out $m $e)) ($a (A-at $d)) ($h (h-at $e))
              ($k (k-at $e)) ($g (g-at $d))
              ($x (write $out (L $a (A (A $h (V 1)) (At $t))))) ($y (write $out (L $a (A (A $k (V 1)) (At $t))))))
         (write $out (A (A (A $g (V 0)) (At $x)) (At $y))))))
!(test (growing twins (5 7 9 11 13 20)) proposed)

; The same part is reached below binders that the term uses, and below others
; that it does not use, in every order.
(= (orders (File $out $_h) $size) (let (Both-parts $closed $_open) (parts $out $size 0) (below-binders (At $closed))))
(= (parts $out $n $d)
   (let $a (A-at $d)
     (if (== $n 0)
         (let* (($c (write $out (L $a (V 0)))) ($o (write $out (L $a (V 1))))) (Both-parts $c $o))
         (let* (($m (- $n 1)) ($e (+ $d 1)) ((Both-parts $closed $open) (parts $out $m $e)) ($g (g-at $e))
                ($c (write $out (L $a (A (A (A $g (V 0)) (At $closed)) (At $open)))))
                ($o (write $out (L $a (A (A (A $g (V 1)) (At $closed)) (At $open))))))
           (Both-parts $c $o)))))
!(test (growing orders (5 7 9 11 13)) proposed)

; One closed part below binders of two types, in every order.
(= (two-types (File $out $_h) $size)
   (let* (($a (arrow (V 0) (V 2))) ($b (arrow (V 1) (V 2))) ($j (arrow $a (arrow $b (V 2)))) ($t (mixed $out $size 0)))
     (Pair (P (S 1) (P (S 1) (P (prop) (P (two-typed) (P (V 1) (V 2))))))
           (L (S 1) (L (S 1) (L (prop) (L (two-typed) (L (V 1) (At $t)))))))))
(= (two-typed) (let* (($a (arrow (V 2) (V 0))) ($b (arrow (V 1) (V 0)))) (arrow $a (arrow $b (V 0)))))
(= (mixed $out $n $d)
   (if (== $n 0) (write $out (V $d))
       (let* (($m (- $n 1)) ($e (+ $d 1)) ($t (mixed $out $m $e)) ($j (+ $d 1)) ($a (+ $d 4)) ($b (+ $d 3))
              ($x (write $out (L (V $a) (At $t)))) ($y (write $out (L (V $b) (At $t)))))
         (write $out (A (A (V $j) (At $x)) (At $y))))))
!(test (growing two-types (5 7 9 11 13 20)) proposed)

; Numbers as iterations: 2 n steps of f are n steps after n steps. The scope
; is A : Type, the predicate R on A, f : A -> A and x : A.
(= (iteration $n $x)
   (let $steps (L (P (V 3) (V 4)) (L (V 4) (times $n (|-> ($y) (A (V 1) $y)) (V 0))))
     (A (A $steps (V 1)) $x)))
(= (iterations $_file $size)
   (let* (($double (* 2 $size)) ($whole (A (V 2) (iteration $double (V 0))))
          ($twice (A (V 2) (iteration $size (iteration $size (V 0))))))
     (Pair (P (S 1) (P (P (V 0) (prop)) (P (P (V 1) (V 2)) (P (V 2) (arrow $whole $twice)))))
           (L (S 1) (L (P (V 0) (prop)) (L (P (V 1) (V 2)) (L (V 2) (L $whole (V 0)))))))))
!(test (growing iterations (8 16 32)) proposed)

; A definition applied again and again. Two such terms are equal if the parts
; are. If they are not, this is found out once for each pair of parts.
(= (nested-uses $size $p) (times $size (|-> ($x) (A (C 1) $x)) $p))
(= (equal-uses $_file $size)
   (Pair (P (prop) (P (nested-uses $size (V 0)) (nested-uses $size (A (L (prop) (V 0)) (V 1)))))
         (L (prop) (L (nested-uses $size (V 0)) (V 0)))))
(= (unequal-uses $_file $size)
   (Pair (P (prop) (P (prop) (P (nested-uses $size (V 0)) (nested-uses $size (V 2)))))
         (L (prop) (L (prop) (L (nested-uses $size (V 0)) (V 0))))))
!(test (growing equal-uses (4 8 12 24)) proposed)
!(test (growing unequal-uses (4 8 12 16)) refused)

; Two uses of one definition are equal if their arguments are, also when the
; values take 2^n steps to compute. And they are equal if their values are,
; also when the arguments differ and take as long to tell apart.
(= (long-way $size $p) (A (A (C 3) (numeral (on-props) $size)) $p))
(= (equal-arguments $_file $size)
   (Pair (P (prop) (P (long-way $size (V 0)) (long-way $size (A (L (prop) (V 0)) (V 1)))))
         (L (prop) (L (long-way $size (V 0)) (V 0)))))
(= (unused-arguments $_file $size)
   (Pair (P (prop) (P (prop) (P (A (C 2) (long-way $size (V 0))) (A (C 2) (long-way $size (V 2))))))
         (L (prop) (L (prop) (L (A (C 2) (long-way $size (V 0))) (V 0))))))
!(test (growing equal-arguments (4 6 8 10 12)) proposed)
!(test (growing unused-arguments (4 6 8 10 12)) proposed)

; The same when that argument lies below other definitions, however many.
(= (buried-arguments $_file $size)
   (let $use (|-> ($i) (nested-uses $size (A (C 2) (long-way 8 (V $i)))))
     (Pair (P (prop) (P (prop) (P ($use 0) ($use 2)))) (L (prop) (L (prop) (L ($use 0) (V 0)))))))
!(test (growing buried-arguments (2 4 6 8 10)) proposed)

; An iteration costs the same each time.
(= (ticks $_file $size)
   (let $h (recursion (V 1) (V 0) (number $size))
     (Pair (P (prop) (P (prop) (P $h (V 2)))) (L (prop) (L (prop) (L $h (V 0)))))))
!(test (growing-in (Numbers) ticks (4 8 16 32)) proposed)

; A scope shares its tail. Two assumptions at one level still have different
; identities. Hiding either must leave the other visible.
(= (packet-scopes)
   (let* (($_start (lean:start)) ($a (Local 0 7)) ($b (Local 3 8)) ($c (Local 3 9))
          ($outer (lean:scope-cons $a ())) ($ab (lean:scope-cons $b $outer))
          ($ac (lean:scope-cons $c $outer)) ($set (lean:scope-union $ab $ac))
          ((Needed $k $rest) (lean:needed $ab $outer 0))
          ((Needed $closed $none) (lean:needed $ac () 0)))
     (Checks (== $outer $rest) $k $closed $none (== $ab $ac)
             (== $set (lean:scope-union $ac $ab))
             (== $ac (lean:hide-scope $set ($b)))
             (== $ab (lean:hide-scope $set ($c)))
             (lean:scope-index $ab $a) (collapse (lean:scope-index $ac $b)))))
!(test (packet-scopes) (Checks true 1 2 () false true true true 1 ()))
