; Evidence for observed types. A verdict of relay_observed_types.metta is turned
; into declarations of Relay's own dependent type theory and checked there:
;   Always  becomes a function from every value of the first type to a proof
;           that its result has the second type;
;   Except  becomes the exception paired with two proofs about it.
; The type checker sees an inductive type of values, an inductive type with
; one constructor per table row, ordinary definitions and case analysis. The
; receiver fixes the translation, and the checker validates the proposed term.
; Covered: types that ask about the value itself; programs with one recursive
; part, with at most one type test, at the top of a clause; constructors with
; at most two parts.
!(import-as! &self observed-types obs)
!(import! &self observed-types (is? lawful? subtype? typed?))
!(import! &self family-equations (tel:bind tel:cut tel:forall tel:fresh
                                  tel:slice tel:take))
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)
!(import-as! &self finite-model fm)

; ------------------------------------------------------ names and records
(= (obs-proof:join $a $b) (str:string->symbol (str:concat $a (str:symbol->string $b))))
(= (obs-proof:digits $n)
   (let $d (index-atom ("0" "1" "2" "3" "4" "5" "6" "7" "8" "9") (% $n 10))
     (if (< $n 10) $d (str:concat (obs-proof:digits (// $n 10)) $d))))
(= (obs-proof:state $i) (str:string->symbol (str:concat "s" (obs-proof:digits $i))))
(= (obs-proof:def $name $type $body) (quote (Record (: $name (Definition $type $body)))))
(= (obs-proof:thm $name $type $body) (quote (Record (: $name (Opaque $type $body)))))
(= (obs-proof:ref $name $args) (cons-atom Ref (cons-atom $name $args)))
; Lists of terms that may be open variables: never written as calls.
(= (obs-proof:list1 $a) (cons-atom $a ()))
(= (obs-proof:list3 $a $b $c) (cons-atom $a (cons-atom $b (cons-atom $c ()))))
(= (obs-proof:arrows $dom $k $end)
   (if (== $k 0) $end
     (let $rest (obs-proof:arrows $dom (- $k 1) $end) (quote (Pi x $dom $rest)))))
(= (obs-proof:family $name $ctors)
   (let $cs (cons-atom Constructors $ctors)
     (quote (Record (: $name (Inductive 0 (Sort 0) $cs))))))

; Case analysis on a table row. MOTIVE and all cases are closed terms.
(= (obs-proof:cases $xs)
   (cons-atom Cases (map-atom (range-atom 0 (size-atom $xs)) $i
     (let* (($s (obs-proof:state $i)) ($x (index-atom $xs $i))) (quote (Case $s $x))))))
(= (obs-proof:split $motive $xs)
   (let $cs (obs-proof:cases $xs)
     (quote (fn r State (IndG State (Params) $motive $cs (Indices) r)))))
(= (obs-proof:truth $bits)
   (obs-proof:split (quote (fn w State (Sort 0))) (map-atom $bits $b (if $b Unit Never))))

; ------------------------------------------------------------- the table
(= (obs-proof:table $n $k $vals)
   (if (== $k 0) (obs-proof:state (car-atom $vals))
     (let* (($step (// (size-atom $vals) $n)) ($out (obs-proof:arrows State (- $k 1) State)))
       (obs-proof:split (quote (fn w State $out))
         (map-atom (range-atom 0 $n) $i
           (obs-proof:table $n (- $k 1) (tel:slice $vals (* $i $step) (* (+ $i 1) $step))))))))
(= (obs-proof:look-case $c $k)
   (let $at (obs-proof:join "at." $c)
     (case $k
       ((0 (obs-proof:ref $at ()))
        (1 (quote (fn x Value (fn h State (Ref $at h)))))
        (2 (quote (fn x Value (fn y Value (fn h State (fn k State (Ref $at h k)))))))))))
(= (obs-proof:value-cases $fs $f)
   (cons-atom Cases (map-atom $fs ($c $k) (let $x (App (App $f $c) $k) (quote (Case $c $x))))))
(= (obs-proof:world $fs $n $fn)
   (let* (($values (obs-proof:family Value (map-atom $fs ($c $k)
                     (let $t (obs-proof:arrows Value $k Value) (quote ($c $t))))))
          ($states (obs-proof:family State (map-atom (range-atom 0 $n) $i
                     (let $s (obs-proof:state $i) (quote ($s State))))))
          ($tables (map-atom $fs ($c $k)
                     (obs-proof:def (obs-proof:join "at." $c) (obs-proof:arrows State $k State)
                       (obs-proof:table $n $k (foldl-atom $fn () $hit ($d $vs) (if (== $c $d) $vs $hit))))))
          ($cs (obs-proof:value-cases $fs (fn c (fn k (obs-proof:look-case c k)))))
          ($look (obs-proof:def look (quote (Pi v Value State))
                   (quote (fn v Value (IndG Value (Params) (fn x Value State) $cs (Indices) v)))))
          ($never (obs-proof:family Never ()))
          ($from (obs-proof:def from-never (quote (Pi A (Sort 0) (Pi v Never A)))
                   (quote (fn A (Sort 0) (fn v Never
                     (IndG Never (Params) (fn x Never A) (Cases) (Indices) v)))))))
     (obs:append ($values $states $never $from) (obs:append $tables ($look)))))

; ------------------------------------------------------------ the program
; A clause body over marked parts becomes a term over given parts and given
; results of the recursive call.
(= (obs-proof:term $f $xs $ys $b)
   (case $b
     (((Hole $i) (index-atom $xs $i))
      (($g (Hole $i)) (if (== $g $f) (index-atom $ys $i)
                          (cons-atom $g (cons-atom (index-atom $xs $i) ()))))
      ($node (obs:node (obs:head $node)
               (map-atom (obs:kids $node) $k (obs-proof:term $f $xs $ys $k)))))))
; The same body as a table expression.
(= (obs-proof:seen $f $rs $ss $b)
   (case $b
     (((Hole $i) (index-atom $rs $i))
      (($g (Hole $i)) (if (== $g $f) (index-atom $ss $i)
                          (obs-proof:ref (obs-proof:join "at." $g) (cons-atom (index-atom $rs $i) ()))))
      ($node (obs-proof:ref (obs-proof:join "at." (obs:head $node))
               (map-atom (obs:kids $node) $k (obs-proof:seen $f $rs $ss $k)))))))
(= (obs-proof:clause $f $c)
   (foldl-atom (obs:clauses $f) None $hit (Clause $p $b)
     (if (== (obs:head $p) $c) (Body $b) $hit)))
(= (obs-proof:tested $b) (case $b (((if $t $y $n) True) ($other False))))
; Which rows pass the test of a clause.
(= (obs-proof:bits $w $rows $b)
   (let (if (is? $v (Hole $i) $T) $y $n) $b
     (map-atom $rows (At $q $t $s) (obs:in (obs:ready $w $T) Base $q))))
(= (obs-proof:choice $bits $dom)
   (let $motive (quote (fn w State (Pi a $dom (Pi b $dom $dom))))
     (obs-proof:split $motive (map-atom $bits $x
       (if $x (quote (fn a $dom (fn b $dom a))) (quote (fn a $dom (fn b $dom b))))))))
(= (obs-proof:body $f $c $xs $ys $b)
   (case $b
     (((if (is? $v (Hole $i) $T) $yes $no)
        (let $x (index-atom $xs $i)
          (obs-proof:ref (obs-proof:join "pick." $c)
            (obs-proof:list3 (obs-proof:ref look (obs-proof:list1 $x))
                      (obs-proof:term $f $xs $ys $yes) (obs-proof:term $f $xs $ys $no)))))
      ($plain (obs-proof:term $f $xs $ys $b)))))
(= (obs-proof:sight $f $c $rs $ss $b)
   (case $b
     (((if (is? $v (Hole $i) $T) $yes $no)
        (obs-proof:ref (obs-proof:join "sel." $c)
          (obs-proof:list3 (index-atom $rs $i) (obs-proof:seen $f $rs $ss $yes) (obs-proof:seen $f $rs $ss $no))))
      ($plain (obs-proof:seen $f $rs $ss $b)))))
(= (obs-proof:method $f $c $k)
   (let* (((Body $b) (obs-proof:clause $f $c)) ($vs (tel:fresh (* 2 $k))))
     (tel:bind $vs 0 (obs-proof:body $f $c (tel:slice $vs 0 $k) (tel:slice $vs $k (* 2 $k)) $b))))
(= (obs-proof:run $f $fs)
   (let $cs (obs-proof:value-cases $fs (fn c (fn k (obs-proof:method $f c k))))
     (obs-proof:def run (quote (Pi v Value Value))
       (quote (fn v Value (IndG Value (Params) (fn x Value Value) $cs (Indices) v))))))
; For a clause with a test: the choice on values, on rows, and the fact
; that looking at the chosen value is choosing between the looks.
(= (obs-proof:choices $w $rows $f $fs)
   (foldl-atom $fs () $acc ($c $k)
     (let (Body $b) (obs-proof:clause $f $c)
       (if (obs-proof:tested $b)
         (let* (($bits (obs-proof:bits $w $rows $b))
                ($pick (obs-proof:join "pick." $c)) ($sel (obs-proof:join "sel." $c)))
           (obs:append $acc
             ((obs-proof:def $pick (quote (Pi r State (Pi a Value (Pi b Value Value)))) (obs-proof:choice $bits Value))
              (obs-proof:def $sel (quote (Pi r State (Pi a State (Pi b State State)))) (obs-proof:choice $bits State)))))
         $acc))))
(= (obs-proof:pulls $f $fs $n)
   (foldl-atom $fs () $acc ($c $k)
     (let (Body $b) (obs-proof:clause $f $c)
       (if (obs-proof:tested $b)
         (let* (($pick (obs-proof:join "pick." $c)) ($sel (obs-proof:join "sel." $c)))
           (obs:append $acc
             ((obs-proof:thm (obs-proof:join "pull." $c)
                (quote (Pi r State (Pi a Value (Pi b Value (Pi q State
                  (Pi g (Ref good q (Ref $sel r (Ref look a) (Ref look b)))
                        (Ref good q (Ref look (Ref $pick r a b)))))))))
                (obs-proof:split
                  (quote (fn w State (Pi a Value (Pi b Value (Pi q State
                    (Pi g (Ref good q (Ref $sel w (Ref look a) (Ref look b)))
                          (Ref good q (Ref look (Ref $pick w a b)))))))))
                  (map-atom (range-atom 0 $n) $i
                    (quote (fn a (fn b (fn q (fn g g)))))))))))
         $acc))))

; ----------------------------------------------- the reachable row pairs
(= (obs-proof:good $n $pairs)
   (obs-proof:def good (quote (Pi r State (Pi s State (Sort 0))))
     (obs-proof:split (quote (fn w State (Pi s State (Sort 0))))
       (map-atom (range-atom 0 $n) $i
         (obs-proof:truth (map-atom (range-atom 0 $n) $j (obs:has $pairs ($i $j))))))))
; rest.c.J: what remains to be shown for constructor c once J parts have
; been replaced by pairs of rows.
(= (obs-proof:rest-name $c $j) (obs-proof:join (str:concat "rest" (str:concat (obs-proof:digits $j) ".")) $c))
(= (obs-proof:rests $f $fs)
   (foldl-atom $fs () $acc ($c $k)
     (if (== $k 0) $acc
       (obs:append $acc (map-atom (range-atom 0 (+ $k 1)) $back (obs-proof:rest $f $c $k (- $k $back)))))))
(= (obs-proof:rest $f $c $k $j)
   (let* (($vs (tel:fresh (* 2 $j))) ($type (obs-proof:arrows State (* 2 $j) (Sort 0))))
     (obs-proof:def (obs-proof:rest-name $c $j) $type
       (tel:bind $vs 0
         (if (== $j $k)
           (let* (((Body $b) (obs-proof:clause $f $c))
                  ($rs (map-atom (range-atom 0 $k) $i (index-atom $vs (* 2 $i))))
                  ($ss (map-atom (range-atom 0 $k) $i (index-atom $vs (+ 1 (* 2 $i))))))
             (obs-proof:ref good (cons-atom (obs-proof:ref (obs-proof:join "at." $c) $rs)
                            (obs-proof:list1 (obs-proof:sight $f $c $rs $ss $b)))))
           (let $more (obs-proof:ref (obs-proof:rest-name $c (+ $j 1)) $vs)
             (quote (Pi r State (Pi s State (Pi g (Ref good r s) (App (App $more r) s)))))))))))
(= (obs-proof:steps $n $pairs $c $k $j $prefix)
   (if (== $j $k) ()
     (let $more (obs-proof:ref (obs-proof:rest-name $c (+ $j 1)) $prefix)
       (obs-proof:split (quote (fn w State (Pi s State (Pi g (Ref good w s) (App (App $more w) s)))))
         (map-atom (range-atom 0 $n) $a
           (let $r (obs-proof:state $a)
             (obs-proof:split (quote (fn w State (Pi g (Ref good $r w) (App (App $more $r) w))))
               (map-atom (range-atom 0 $n) $b
                 (let $s (obs-proof:state $b)
                   (if (obs:has $pairs ($a $b))
                     (let $next (obs-proof:steps $n $pairs $c $k (+ $j 1) (obs:append $prefix ($r $s)))
                       (quote (fn g $next)))
                     (quote (fn g (Ref from-never (App (App $more $r) $s) g)))))))))))))
(= (obs-proof:step-thms $n $pairs $fs)
   (foldl-atom $fs () $acc ($c $k)
     (if (== $k 0) $acc
       (let $all (obs-proof:rest-name $c 0)
         (obs:append $acc ((obs-proof:thm (obs-proof:join "step." $c) (quote (Ref $all))
                             (obs-proof:steps $n $pairs $c $k 0 ()))))))))
(= (obs-proof:keep-case $f $c $k)
   (if (== $k 0) ()
     (let* (((Body $b) (obs-proof:clause $f $c)) ($vs (tel:fresh (* 2 $k)))
            ($xs (tel:slice $vs 0 $k)) ($hs (tel:slice $vs $k (* 2 $k)))
            ($ys (map-atom $xs $x (obs-proof:ref run (obs-proof:list1 $x))))
            ($looks (map-atom $xs $x (obs-proof:ref look (obs-proof:list1 $x))))
            ($args (foldl-atom (range-atom 0 $k) () $acc $i
                     (obs:append $acc
                       (obs-proof:list3 (index-atom $looks $i)
                                 (obs-proof:ref look (obs-proof:list1 (index-atom $ys $i)))
                                 (index-atom $hs $i)))))
            ($step (obs-proof:ref (obs-proof:join "step." $c) $args)))
       (tel:bind $vs 0
         (case $b
           (((if (is? $v (Hole $i) $T) $yes $no)
              (obs-proof:ref (obs-proof:join "pull." $c)
                (cons-atom (index-atom $looks $i)
                  (cons-atom (obs-proof:term $f $xs $ys $yes)
                    (obs-proof:list3 (obs-proof:term $f $xs $ys $no)
                              (obs-proof:ref (obs-proof:join "at." $c) $looks) $step)))))
            ($plain $step)))))))
(= (obs-proof:keeps $f $fs)
   (let $cs (obs-proof:value-cases $fs (fn c (fn k (obs-proof:keep-case $f c k))))
     (obs-proof:thm keeps (quote (Pi v Value (Ref good (Ref look v) (Ref look (Ref run v)))))
       (quote (fn v Value (IndG Value (Params)
         (fn x Value (Ref good (Ref look x) (Ref look (Ref run x)))) $cs (Indices) v))))))

; ---------------------------------------------------------- the last step
(= (obs-proof:types $from $into)
   ((obs-proof:def from (quote (Pi r State (Sort 0))) (obs-proof:truth $from))
    (obs-proof:def into (quote (Pi r State (Sort 0))) (obs-proof:truth $into))))
(= (obs-proof:holds $from $into)
   (obs-proof:thm holds (quote (Pi r State (Pi h (Ref from r) (Ref into r))))
     (obs-proof:split (quote (fn w State (Pi h (Ref from w) (Ref into w))))
       (map-atom $into $yes (if $yes (quote (fn h ())) (quote (fn h h)))))))
(= (obs-proof:pair-holds $n $pairs $into)
   (obs-proof:thm holds (quote (Pi r State (Pi s State (Pi g (Ref good r s) (Pi h (Ref from r) (Ref into s))))))
     (obs-proof:split (quote (fn w State (Pi s State (Pi g (Ref good w s) (Pi h (Ref from w) (Ref into s))))))
       (map-atom (range-atom 0 $n) $a
         (let $r (obs-proof:state $a)
           (obs-proof:split (quote (fn w State (Pi g (Ref good $r w) (Pi h (Ref from $r) (Ref into w)))))
             (map-atom (range-atom 0 $n) $b
               (let $s (obs-proof:state $b)
                 (if (obs:has $pairs ($a $b))
                   (if (index-atom $into $b) (quote (fn g (fn h ()))) (quote (fn g (fn h h))))
                   (quote (fn g (Ref from-never (Pi h (Ref from $r) (Ref into $s)) g))))))))))))

; ------------------------------------------------------------- questions
; (Evidence ANSWER DOCUMENT TERM CLAIM): a source document of declarations,
; a term and the claim it should prove. ANSWER is what the library said.
(= (obs-proof:in-rows $w $rows $T)
   (let $t (obs:ready $w $T) (map-atom $rows (At $q $x $n) (obs:in $t Base $q))))
(= (obs-proof:pack $answer $records $claim $term)
   (let $doc (cons-atom Source $records) (Evidence $answer $doc $term $claim)))
; The claim S <= T, for types that ask only about the value itself.
(= (subtype-evidence $w $S $T)
   (if (obs-proof:request (Subset $w $S $T))
     (obs-proof:subset (subtype? $w $S $T) $w $S $T) (Outside fragment)))
(= (obs-proof:subset $answer $w $S $T)
   (let* (((World (Signature $fs $ps) $see $laws) $w)
          ((Rows $rows) (obs:rows $w Base)) ($n (size-atom $rows))
          ((Model $size $fn $pred) (obs:model $w Base $rows))
          ($from (obs-proof:in-rows $w $rows $S)) ($into (obs-proof:in-rows $w $rows $T))
          ($base (obs:append (obs-proof:world $fs $n $fn) (obs-proof:types $from $into))))
     (case $answer
       (((Always $k)
          (obs-proof:pack Proved (obs:append $base (obs-proof:list1 (obs-proof:holds $from $into)))
            (quote (Pi v Value (Pi h (Ref from (Ref look v)) (Ref into (Ref look v)))))
            (quote (fn v Value (Ref holds (Ref look v))))))
        ((Except $x)
          (obs-proof:pack (Refuted $x) $base
            (quote (Sigma v Value (Sigma yes (Ref from (Ref look v))
                     (Pi no (Ref into (Ref look v)) Never))))
            (quote (Pair $x (Pair () (fn h h))))))
        ($other $other)))))
; The claim f : S -> T for one recursive program.
(= (typed-evidence $w $f $S $T)
   (if (obs-proof:request (Maps $w $f $S $T))
     (obs-proof:maps (typed? $w $f $S $T) $w $f $S $T) (Outside fragment)))
(= (obs-proof:maps $answer $w $f $S $T)
   (let* (((World (Signature $fs $ps) $see $laws) $w)
          ((Rows $rows) (obs:rows $w Base)) ($n (size-atom $rows))
          ((Model $size $fn $pred) (obs:model $w Base $rows))
          ($from (obs-proof:in-rows $w $rows $S)) ($into (obs-proof:in-rows $w $rows $T))
          ((Rows $both) (obs:rows $w (obs:via $w $f Base)))
          ($pairs (map-atom $both (At (Thru $x ($y)) $t $s)
                    ((obs:index $rows $x) (obs:index $rows $y)))))
     (obs-proof:typed $answer $w $f $fs $n $fn $rows $from $into $pairs)))
; PAIRS is a proposal. A missing or added pair makes a declaration fail.
(= (obs-proof:typed $answer $w $f $fs $n $fn $rows $from $into $pairs)
   (let $base (obs:append (obs-proof:world $fs $n $fn)
                (obs:append (obs-proof:choices $w $rows $f $fs)
                  (cons-atom (obs-proof:run $f $fs) (obs-proof:types $from $into))))
     (case $answer
       (((Always $k)
          (obs-proof:pack Proved
            (obs:append $base (cons-atom (obs-proof:good $n $pairs)
              (obs:append (obs-proof:pulls $f $fs $n)
                (obs:append (obs-proof:rests $f $fs)
                  (obs:append (obs-proof:step-thms $n $pairs $fs)
                    (cons-atom (obs-proof:keeps $f $fs)
                      (obs-proof:list1 (obs-proof:pair-holds $n $pairs $into))))))))
            (quote (Pi v Value (Pi h (Ref from (Ref look v)) (Ref into (Ref look (Ref run v))))))
            (quote (fn v Value (Ref holds (Ref look v) (Ref look (Ref run v)) (Ref keeps v))))))
        ((Except $x gives $y)
          (obs-proof:pack (Refuted $x gives $y) $base
            (quote (Sigma v Value (Sigma yes (Ref from (Ref look v))
                     (Pi no (Ref into (Ref look (Ref run v))) Never))))
            (quote (Pair $x (Pair () (fn h h))))))
        ($other $other)))))
; --------------------------------------------------- types respect laws
; Same x y: the least equality that contains the laws, a family of proofs.
; The claim: values with a proof of Same look the same. So every type of the
; world is a set of values UP TO the laws. Each law is settled by cases on
; the rows of its variables; the rest is an induction over proofs of Same.
(= (obs-proof:law-body $law)
   (let* (((Contextual $n $x) $law)
          ($marks (map-atom (range-atom 0 $n) $i (Hole $i)))
          (((Pos (eq $l $r))) (fm:open $law $marks)))
     (Law $n $l $r)))
(= (obs-proof:nth $stem $i) (str:string->symbol (str:concat $stem (obs-proof:digits $i))))
(= (obs-proof:every $m)
   (let* (($type (obs-proof:arrows State $m (Sort 0))) ($less (obs-proof:nth "every" (- $m 1))))
     (obs-proof:def (obs-proof:nth "every" $m) (quote (Pi P $type (Sort 0)))
       (if (== $m 1) (quote (fn P $type (Pi r State (App P r))))
           (quote (fn P $type (Pi r State (Ref $less (App P r)))))))))
(= (obs-proof:law-family $i (Law $n $l $r))
   (let* (($vs (tel:fresh $n)) ($a (obs-proof:seen None $vs () $l)) ($b (obs-proof:seen None $vs () $r)))
     (obs-proof:def (obs-proof:nth "law" $i) (obs-proof:arrows State $n (Sort 0))
       (tel:bind $vs 0 (quote (Id State $a $b))))))
; All rows of all variables; the table supplies the common row.
(= (obs-proof:law-cases $m $i (Law $n $l $r) $rows $j $prefix)
   (if (== $j $n)
     (let $s (obs-proof:state (obs-proof:value $m $prefix $l)) (quote (Refl $s)))
     (let* (($g (obs-proof:ref (obs-proof:nth "law" $i) (map-atom $prefix $p (obs-proof:state $p))))
            ($rest (obs-proof:nth "every" (- (- $n $j) 1)))
            ($motive (if (== (+ $j 1) $n) (quote (fn w State (App $g w)))
                         (quote (fn w State (Ref $rest (App $g w)))))))
       (obs-proof:split $motive
         (map-atom (range-atom 0 $rows) $row
           (obs-proof:law-cases $m $i (Law $n $l $r) $rows (+ $j 1) (obs:append $prefix (obs-proof:list1 $row))))))))
(= (obs-proof:value $m $prefix $t)
   (let (Model $n $fn $pred) $m
     (case $t
       (((Hole $i) (index-atom $prefix $i))
        ($node (fm:lookup $n $fn (obs:head $node)
                 (map-atom (obs:kids $node) $k (obs-proof:value $m $prefix $k))))))))
(= (obs-proof:law-thm $m $i (Law $n $l $r) $rows)
   (let* (($goal (obs-proof:ref (obs-proof:nth "law" $i) ())) ($every (obs-proof:nth "every" $n)))
     (obs-proof:thm (obs-proof:nth "rows" $i) (if (== $n 0) $goal (quote (Ref $every $goal)))
       (obs-proof:law-cases $m $i (Law $n $l $r) $rows 0 ()))))
; Constructors of Same: one per law, the three rules of equality, and one
; per constructor of values with parts.
(= (obs-proof:same-laws $laws)
   (map-atom (range-atom 0 (size-atom $laws)) $i
     (let* (((Law $n $l $r) (index-atom $laws $i)) ($vs (tel:fresh $n))
            ($a (obs-proof:term None $vs () $l)) ($b (obs-proof:term None $vs () $r))
            ($domains (map-atom (range-atom 0 $n) $k (tel:cut (tel:take $vs $k) Value)))
            ($type (tel:forall $domains (tel:cut $vs (quote (Same $a $b)))))
            ($name (obs-proof:nth "by" $i)))
       (quote ($name $type)))))
(= (obs-proof:same-part $c $k)
   (let $in (obs-proof:join "in." $c)
     (if (== $k 1)
       (quote ($in (Pi x Value (Pi y Value (Pi p (Same x y) (Same ($c x) ($c y)))))))
       (quote ($in (Pi x Value (Pi y Value (Pi p (Same x y)
                (Pi u Value (Pi v Value (Pi q (Same u v) (Same ($c x u) ($c y v)))))))))))))
(= (obs-proof:parts $fs) (filter-atom $fs ($c $k) (> $k 0)))
(= (obs-proof:same $fs $laws)
   (let* (($rules (quote ((again (Pi x Value (Same x x)))
                          (back (Pi x Value (Pi y Value (Pi p (Same x y) (Same y x)))))
                          (chain (Pi x Value (Pi y Value (Pi z Value
                            (Pi p (Same x y) (Pi q (Same y z) (Same x z))))))))))
          ($cs (cons-atom Constructors (obs:append (obs-proof:same-laws $laws)
                 (obs:append $rules (map-atom (obs-proof:parts $fs) ($c $k) (obs-proof:same-part $c $k)))))))
     (quote (Record (: Same (Inductive 0 (Pi x Value (Pi y Value (Sort 0))) $cs))))))
(= (obs-proof:same-case $c $k)
   (let* (($in (obs-proof:join "in." $c)) ($at (obs-proof:join "at." $c)))
     (if (== $k 1)
       (quote (Case $in (fn x (fn y (fn p (fn h
         (Ref id-cong (fn r State (Ref $at r)) (Ref look x) (Ref look y) h)))))))
       (quote (Case $in (fn x (fn y (fn p (fn u (fn v (fn q (fn h (fn k
         (Ref id-trans (Ref $at (Ref look x) (Ref look u)) (Ref $at (Ref look y) (Ref look u))
                       (Ref $at (Ref look y) (Ref look v))
           (Ref id-cong (fn r State (Ref $at r (Ref look u))) (Ref look x) (Ref look y) h)
           (Ref id-cong (fn r State (Ref $at (Ref look y) r)) (Ref look u) (Ref look v) k)))))))))))))))
(= (obs-proof:law-case $i (Law $n $l $r))
   (let* (($vs (tel:fresh $n)) ($name (obs-proof:nth "by" $i))
          ($m (tel:bind $vs 0 (obs-proof:ref (obs-proof:nth "rows" $i)
                (map-atom $vs $v (obs-proof:ref look (obs-proof:list1 $v)))))))
     (quote (Case $name $m))))
(= (obs-proof:identity)
   ((obs-proof:def id-cong
      (quote (Pi f (Pi r State State) (Pi x State (Pi y State (Pi p (Id State x y)
        (Id State (App f x) (App f y)))))))
      (quote (fn f (fn x (fn y (fn p
        (J State x (fn z State (fn h (Id State x z) (Id State (App f x) (App f z))))
           (Refl (App f x)) y p)))))))
    (obs-proof:def id-sym
      (quote (Pi x State (Pi y State (Pi p (Id State x y) (Id State y x)))))
      (quote (fn x (fn y (fn p
        (J State x (fn z State (fn h (Id State x z) (Id State z x))) (Refl x) y p))))))
    (obs-proof:def id-trans
      (quote (Pi x State (Pi y State (Pi z State
        (Pi p (Id State x y) (Pi q (Id State y z) (Id State x z)))))))
      (quote (fn x (fn y (fn z (fn p (fn q
        (J State y (fn w State (fn h (Id State y w) (Id State x w))) p z q))))))))))
(= (lawful-evidence $w)
   (if (obs-proof:request (Laws $w))
     (obs-proof:lawful (lawful? $w) $w) (Outside fragment)))
(= (obs-proof:lawful $answer $w)
   (let* (((World (Signature $fs $ps) $see $laws) $w)
          ((Rows $rows) (obs:rows $w Base)) ($n (size-atom $rows))
          ($m (obs:model $w Base $rows)) ((Model $size $fn $pred) $m)
          ($ls (map-atom (cl:pack $laws) $law (obs-proof:law-body $law)))
          ($is (range-atom 0 (size-atom $ls)))
          ($most (foldl-atom $ls 1 $max (Law $k $l $r) (if (> $k $max) $k $max)))
          ($cases (cons-atom Cases (obs:append
             (map-atom $is $i (obs-proof:law-case $i (index-atom $ls $i)))
             (obs:append (quote (
                (Case again (fn x (Refl (Ref look x))))
                (Case back (fn x (fn y (fn p (fn h (Ref id-sym (Ref look x) (Ref look y) h))))))
                (Case chain (fn x (fn y (fn z (fn p (fn q (fn h (fn k
                  (Ref id-trans (Ref look x) (Ref look y) (Ref look z) h k)))))))))))
               (map-atom (obs-proof:parts $fs) ($c $k) (obs-proof:same-case $c $k))))))
          ($claim (quote (Pi x Value (Pi y Value (Pi p (Same x y)
                    (Id State (Ref look x) (Ref look y))))))))
     (case $answer
       (((Always $k)
          (obs-proof:pack Lawful
            (obs:append (obs-proof:world $fs $n $fn) (obs:append (obs-proof:identity)
              (obs:append (map-atom (range-atom 1 (+ $most 1)) $j (obs-proof:every $j))
                (obs:append (map-atom $is $i (obs-proof:law-family $i (index-atom $ls $i)))
                  (obs:append (map-atom $is $i (obs-proof:law-thm $m $i (index-atom $ls $i) $n))
                    (obs-proof:list1 (obs-proof:same $fs $ls)))))))
            $claim
            (quote (fn x Value (fn y Value (fn p (Same x y)
              (IndG Same (Params)
                (fn a (fn b (fn q (Id State (Ref look a) (Ref look b)))))
                $cases (Indices x y) p)))))))
        ($other $other)))))
(= (prove-lawful $w) (check-evidence (Laws $w) (lawful-evidence $w)))

; A document is not a request. Rebuild the declaration environment and
; target independently of proof search. Only the proof is supplied; in
; a dependent pair the displayed counterexample must be its first field.
(= (obs-proof:domain $w)
   (case $w
     (((World (Signature $fs $ps) $see $laws)
        (and (check:valid-input (Signature $fs $ps) $laws)
          (and (foldl-atom $laws True $ok $law
                 (and $ok (case $law ((((Pos (eq $l $r))) True) ($bad False)))))
            (and (foldl-atom $fs True $ok ($c $k) (and $ok (<= $k 2)))
                 (== (obs:active $w) ())))))
      ($bad False))))
; No partial sort may be smuggled into the inductive type of all terms.
(= (obs-proof:total $w)
   (case (obs:rows $w Base)
     (((Rows $rows)
        (let (Model $n $op $pred) (obs:model $w Base $rows)
          (and (> $n 0) (== $n (size-atom $rows)))))
      ($other False))))
(= (obs-proof:simple $f)
   (foldl-atom (obs:clauses $f) True $ok (Clause $p $b)
     (and $ok (<= (cl:occurs if $b) (if (obs-proof:tested $b) 1 0)))))
(= (obs-proof:fragment $request)
   (case $request
     (((Laws $w) (obs-proof:domain $w))
      ((Subset $w $S $T) (obs-proof:plain $w $S $T))
      ((Maps $w $f $S $T)
        (and (obs-proof:plain $w $S $T)
             (and (== (obs:via $w $f Base) (Via ($f) () Base))
                  (obs-proof:simple $f))))
      ($bad False))))
(= (obs-proof:admit $request $w)
   (if (obs-proof:fragment $request) (obs-proof:total $w) False))
(= (obs-proof:request $request)
   (case $request
     (((Laws $w) (obs-proof:admit $request $w))
      ((Subset $w $S $T) (obs-proof:admit $request $w))
      ((Maps $w $f $S $T) (obs-proof:admit $request $w))
      ($bad False))))
(= (obs-proof:plain $w $S $T)
   (and (obs-proof:domain $w)
        (== (obs:join (obs:plan $w $S) (obs:plan $w $T)) Base)))
(= (obs-proof:witness (World (Signature $fs $ps) $see $laws) $x $term)
   (and (cl:term $fs $x)
        (case $term (((Pair $a $rest) (== $a $x)) ($other False)))))
(= (obs-proof:expected $request $answer $term)
   (case $request
     (((Laws $w)
        (if (and (obs-proof:domain $w) (== $answer Lawful))
          (obs-proof:lawful (Always 0) $w) Unsupported))
      ((Subset $w $S $T)
        (if (obs-proof:plain $w $S $T)
          (case $answer
            ((Proved (obs-proof:subset (Always 0) $w $S $T))
             ((Refuted $x) (if (obs-proof:witness $w $x $term)
               (obs-proof:subset (Except $x) $w $S $T) WrongWitness))
             ($bad WrongAnswer))) Unsupported))
      ((Maps $w $f $S $T)
        (if (and (obs-proof:plain $w $S $T)
                 (== (obs:via $w $f Base) (Via ($f) () Base)))
          (case $answer
            ((Proved (obs-proof:maps (Always 0) $w $f $S $T))
             ((Refuted $x gives $y)
               (if (obs-proof:witness $w $x $term)
                 (if (== (answers:values (reify ($f $x))) (cons-atom $y ()))
                   (obs-proof:maps (Except $x gives $y) $w $f $S $T) WrongResult)
                 WrongWitness))
             ($bad WrongAnswer))) Unsupported))
      ($bad Unsupported))))
(= (check-evidence $request $evidence)
   (case $evidence
     (((Evidence $answer $doc $term $claim)
        (if (sp:closed $evidence)
          (case (if (obs-proof:request $request) (obs-proof:expected $request $answer $term) Unsupported)
            (((Evidence $a $d $unused $ty)
               (if (== ($a $d $ty) ($answer $doc $claim))
                 (let $m (module:install $d)
                   (case (module:query $m (quote (type:check $term $ty)))
                     (((Answers ((Checked $T))) (Checked $a (Declarations (- (size-atom $d) 1))))
                      ($other (NotChecked $answer)))))
                 (NotChecked $answer)))
             ($bad (NotChecked $answer))))
          (NotChecked open)))
      ($other (NotChecked malformed)))))
(= (prove-subtype $w $S $T)
   (check-evidence (Subset $w $S $T) (subtype-evidence $w $S $T)))
(= (prove-typed $w $f $S $T)
   (check-evidence (Maps $w $f $S $T) (typed-evidence $w $f $S $T)))
