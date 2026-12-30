; Developments written as programs. Types are given once, functions by
; equations, proofs by the name of the induction. Everything left out is
; found here and written into full terms, which Relay's checker judges.
; Nothing in this file is trusted.
!(import! &self relay (reverse))
!(import-as! &self numerals nat)
!(import! &self str)
!(import-as! &self family-equations ind)
!(import! &self family-equations (tel:spine tel:split tel:apply tel:fresh tel:cut tel:take tel:clauses tel:forall tel:discharge))

; Names kept for generated binders: p.1 y.1 h.1 z.1 and so on, code, ?e.

; Plain data. The symbol _ names nothing, so nothing is put in its place.
(= (dev:expr $t) (if (== (get-metatype $t) Expression) (not (== $t ())) False))
(= (dev:one $x) (cons-atom $x ()))
(= (dev:get $table $key $else)
   (foldl-atom $table $else $found $row (let ($k $v) $row (if (== $k $key) $v $found))))
(= (dev:drop $xs $n) (if (== $n 0) $xs (dev:drop (cdr-atom $xs) (- $n 1))))
(= (dev:zip $xs $ys)
   (if (or (== $xs ()) (== $ys ())) () (cons-atom (Zip (car-atom $xs) (car-atom $ys)) (dev:zip (cdr-atom $xs) (cdr-atom $ys)))))
(= (dev:put $x $v $t)
   (if (or (== $x _) (== (get-metatype $t) Variable)) $t
     (if (== $t $x) $v (if (dev:expr $t) (map-atom $t $u (dev:put $x $v $u)) $t))))
(= (dev:puts $xs $vs $t) (foldl-atom (dev:zip $xs $vs) $t $s (Zip $x $v) (dev:put $x $v $s)))
(= (dev:leaves $t)
   (if (dev:expr $t) (foldl-atom $t () $all $u (union-atom $all (dev:leaves $u)))
     (if (== $t ()) () (dev:one $t))))
(= (dev:app $h $args) (if (== $args ()) $h (cons-atom $h $args)))
(= (dev:over $rows $body $how)
   (foldl-atom (reverse $rows) $body $b $row (let ($x $T) $row ($how $x $T $b))))

; A development: the given variables with their types, a space with what
; has been declared, a space with the equations, and the next rank.
(= (dev:entry (Dev $ctx $sig $eqs $n) $name)
   (case (match $sig (entry $name $e) $e) ((Empty none) ($e $e))))
(= (dev:given (Dev $ctx $sig $eqs $n)) $ctx)
(= (dev:order (Dev $ctx $sig $eqs $n) $name)
   (let $_ (add-atom $sig (quote (rank $name $n)))
     (Dev $ctx $sig $eqs (+ $n 1))))
(= (dev:declare $G $name $entry)
   (let* (((Dev $_ctx $sig $_eqs $_n) $G)
          ($_ (add-atom $sig (quote (entry $name $entry)))))
     (dev:order $G $name)))
(= (dev:needs $G $name)
   (case (dev:entry $G $name)
     (((Data $deps $own $ctors) $deps)
      ((Def $deps $type) $deps)
      ((Ctor $D $fields) (dev:needs $G $D))
      ($other (let $T (dev:get (dev:given $G) $name none)
                (if (== $T none) () (cons-atom $name (dev:uses $G $T))))))))
(= (dev:uses $G $t)
   (let $names (foldl-atom (dev:leaves $t) () $all $x (union-atom $all (dev:needs $G $x)))
     (foldl-atom (dev:given $G) () $keep $row
       (let ($x $T) $row (if (dev:has $names $x) (union-atom $keep (dev:one $x)) $keep)))))
(= (dev:has $xs $x) (foldl-atom $xs False $yes $y (or $yes (== $y $x))))
(= (dev:rows $G $names) (map-atom $names $x ($x (dev:get (dev:given $G) $x none))))

; Notation. (x y : T) stands for (: x T) (: y T), and A -> B -> C for
; (-> A B C). An application needs no parentheses of its own after the
; colon or between arrows: (xs ys : List A), (append : List A -> List A).
(= (dev:cut $xs $mark)
   (foldl-atom (reverse $xs) (dev:one ()) $pieces $x
     (if (== $x $mark) (cons-atom () $pieces)
       (let ($p $ps) (decons-atom $pieces) (cons-atom (cons-atom $x $p) $ps)))))
(= (dev:whole $piece) (if (== (size-atom $piece) 1) (car-atom $piece) $piece))
(= (dev:binder $t) (if (dev:expr $t) (dev:has $t :) False))
(= (dev:typed $binder)
   (if (== (car-atom $binder) :) (dev:one $binder)
     (let* ((($names $type) (dev:cut $binder :)) ($T (dev:whole $type)))
       (map-atom $names $x (dev:tuple : ($x $T))))))
(= (dev:binders $ts) (foldl-atom $ts () $all $t (union-atom $all (dev:typed $t))))

; Types: arrows, Type, and applications of declared or given names.
(= (dev:type $G $t)
   (if (== $t Type) (srt 0)
     (if (dev:expr $t)
       (let ($h $args) (decons-atom $t)
         (if (== $h ->) (dev:arrow $G $args)
           (if (dev:has $args ->) (dev:arrow $G (map-atom (dev:cut $t ->) $p (dev:whole $p)))
             (dev:family $G $h (map-atom $args $a (dev:type $G $a))))))
       (dev:family $G $t ()))))
(= (dev:arrow $G $ts)
   (let ($a $rest) (decons-atom $ts)
     (if (== $rest ()) (dev:type $G $a) (all _ (dev:type $G $a) (dev:arrow $G $rest)))))
(= (dev:family $G $h $args)
   (case (dev:entry $G $h)
     (((Data $deps $own $ctors) (dev:app $h (union-atom $deps $args)))
      ($other (foldl-atom $args $h $f $a (app $f $a))))))

; Terms. Got pairs a full term with its type. A constructor's own
; parameters come from the type that is wanted, or from an argument.
(= (dev:infer $G $env $e $want)
   (if (dev:expr $e)
     (let ($h $args) (decons-atom $e)
       (case (dev:entry $G $h)
         (((Ctor $D $fields) (dev:construct $G $env $h $D $fields $args $want))
          ((Def $deps $type) (dev:call $G $env $h $deps $type $args))
          ($other (dev:application $G $env $h $args)))))
     (let $T (dev:get $env $e none)
       (if (== $T none)
         (case (dev:entry $G $e)
           (((Ctor $D $fields) (dev:construct $G $env $e $D $fields () $want))
            ((Def $deps $type) (Got (ref $e $deps) $type))
            ($other (if (nat:integer? $e) (Got $e Nat) (Unknown $e)))))
         (Got $e $T)))))
; Preserve the primitive operator for the ordinary type checker. Its
; natural-number elaboration uses a different eliminator from a named
; binary recursion. A declared head still goes through dev:call.
(= (dev:application $G $env $h $args)
   (if (and (or (== $h +) (== $h *)) (== (size-atom $args) 2))
     (let* ((($l $r) $args)
            ($a (dev:check $G $env $l Nat))
            ($b (dev:check $G $env $r Nat)))
       (Got (primitive $h $a $b) Nat))
     (let (Got $f $ft) (dev:infer $G $env $h none)
       (dev:apply $G $env $f $ft $args))))
(= (dev:check $G $env $e $T)
   (case $e
     (((\ $x $b) (let (all $y $A $B) $T
         (lam $x $A (dev:check $G (union-atom $env (dev:one ($x $A))) $b (dev:put $y $x $B)))))
      ($other (let (Got $t $S) (dev:infer $G $env $e $T) $t)))))
(= (dev:apply $G $env $f $ft $args)
   (foldl-atom $args (Got $f $ft) $acc $a
     (let (Got $g (all $x $A $B)) $acc
       (let $v (dev:check $G $env $a $A) (Got (app $g $v) (dev:put $x $v $B))))))
(= (dev:call $G $env $h $deps $type $args)
   (case (dev:get $env @rec none)
     (((Rec $f $j $vary $hyps $R)
        (if (== $f $h)
          (let (Got $t $S) (dev:again $G $env (index-atom $args $j) $hyps $R)
            (Got (foldl-atom $vary $t $g ($i $A) (app $g (dev:check $G $env (index-atom $args $i) $A))) $R))
          (dev:given-call $G $env $h $deps $type $args)))
      ($other (dev:given-call $G $env $h $deps $type $args)))))
(= (dev:given-call $G $env $h $deps $type $args)
   (let (Got $done $T)
     (foldl-atom $args (Got () $type) $acc $a
       (let (Got $xs (all $x $A $B)) $acc
         (let $v (dev:check $G $env $a $A) (Got (union-atom $xs (dev:one $v)) (dev:put $x $v $B)))))
     (Got (ref $h (union-atom $deps $done)) $T)))
; A call on a part of the argument is the hypothesis for that part.
(= (dev:again $G $env $part $hyps $R)
   (if (dev:expr $part)
     (let ($y $es) (decons-atom $part)
       (let* (($h (dev:smaller $hyps $y)) ((Got $t $T) (dev:infer $G $env (car-atom $es) none))) (Got (app $h $t) $R)))
     (let $h (dev:smaller $hyps $part) (Got $h $R))))
(= (dev:smaller $hyps $y) (let $h (dev:get $hyps $y none) (if (== $h none) (empty) $h)))
(= (dev:construct $G $env $c $D $fields $args $want)
   (let* (((Data $deps $own $ctors) (dev:entry $G $D))
          ($vals (if (== $own ()) () (dev:solve $G $env $D $deps $own $fields $args $want)))
          ((Did $done $rest)
             (foldl-atom $args (Did () (dev:puts $own $vals $fields)) $acc $a
               (let* (((Did $xs $fs) $acc) ((($n $T) $more) (decons-atom $fs)) ($v (dev:check $G $env $a $T)))
                 (Did (union-atom $xs (dev:one $v)) (dev:put $n $v $more))))))
     (Got (dev:app $c (union-atom $deps (union-atom $vals $done))) (dev:app $D (union-atom $deps $vals)))))
(= (dev:solve $G $env $D $deps $own $fields $args $want)
   (if (if (dev:expr $want) (== (car-atom $want) $D) False)
     (dev:drop (cdr-atom $want) (size-atom $deps))
     (foldl-atom (dev:zip $fields $args) none $vals (Zip ($n $F) $a)
       (if (== $vals none)
         (if (== $F (car-atom $own))
           (let (Got $t $T) (dev:infer $G $env $a none) (dev:one $T))
           (if (== $F (dev:app $D (union-atom $deps $own)))
             (let (Got $t $T) (dev:infer $G $env $a none) (dev:drop (cdr-atom $T) (size-atom $deps)))
             none))
         $vals))))

; Equations. Ask them what the function does on each constructor.
(= (dev:spine $T)
   (case $T (((all $x $A $B) (let (Spine $As $R) (dev:spine $B) (Spine (cons-atom $A $As) $R)))
             ($R (Spine () $R)))))
(= (dev:names $pool $n) (map-atom (range-atom 0 $n) $i (index-atom $pool $i)))
(= (dev:labels $form $n)
   (map-atom (range-atom 1 (+ $n 1)) $i (str:string->symbol (format-args $form ($i)))))
(= (dev:params $n) (dev:labels "p.{}" $n))
(= (dev:parts $n) (dev:labels "y.{}" $n))
(= (dev:hyps $n) (dev:labels "h.{}" $n))
(= (dev:asks (Dev $ctx $sig $eqs $n) $lhs)
   (let $f (car-atom $lhs) (case (match $eqs (rule $f $lhs $r) $r) ((Empty none) ($r (Says $r))))))
(= (dev:at $xs $i $v) (map-atom (range-atom 0 (size-atom $xs)) $k (if (== $k $i) $v (index-atom $xs $k))))

; One arm for each constructor of the type of the argument taken apart:
; its parts with their types, and which of them are smaller arguments.
(= (dev:arms $G $S)
   (let* (($D (if (dev:expr $S) (car-atom $S) $S))
          ((Data $deps $own $ctors) (dev:entry $G $D))
          ($vals (if (dev:expr $S) (dev:drop (cdr-atom $S) (size-atom $deps)) ())))
     (map-atom $ctors $c
       (let* (((Ctor $D2 $fields) (dev:entry $G $c))
              ($ys (dev:parts (size-atom $fields)))
              ($fs (dev:puts (map-atom $fields $f (let ($n $T) $f $n)) $ys (dev:puts $own $vals $fields)))
              ($parts (map-atom (dev:zip $ys $fs) (Zip $y ($n $T)) ($y $T)))
              ($smaller (foldl-atom (dev:zip $parts (dev:hyps (size-atom $ys))) () $hs (Zip ($y $T) $h)
                 (if (== $T $S) (union-atom $hs (dev:one ($y $h Itself)))
                   (case $T (((all $x $B $E) (if (== $E $S) (union-atom $hs (dev:one ($y $h (Each $x $B)))) $hs))
                             ($other $hs)))))))
         (Arm $c (dev:app $c $ys) $parts $smaller)))))
(= (dev:induction $G $S $motive $arms $x)
   (let* (($D (if (dev:expr $S) (car-atom $S) $S)) ($ps (if (dev:expr $S) (cdr-atom $S) ())))
     (ind $D $ps (lam code $S $motive) $arms $x)))
(= (dev:arm $c $parts $smaller $body)
   (let $binders (union-atom (map-atom $parts ($y $T) $y) (map-atom $smaller ($y $h $k) $h))
     (Case $c (foldl-atom (reverse $binders) $body $b $x (abs $x $b)))))

(= (dev:define $G $f $type)
   (let* (($T (dev:type $G $type)) ((Spine $As $R) (dev:spine $T))
          ($n (size-atom $As)) ($ps (dev:params $n)) ($rows (map-atom (dev:zip $ps $As) (Zip $p $A) ($p $A)))
          ($plain (dev:asks $G (cons-atom $f $ps))))
     (case $plain
       (((Says $body)
           (dev:close $G $f (dev:uses $G (cons-atom $type (dev:one $body))) $T
             (dev:over $rows (dev:check $G (union-atom (dev:given $G) $rows) $body $R) lam)))
        (none
          (let* (($j (dev:taken $G $f $ps $As)) ($S (index-atom $As $j)) ($arms (dev:arms $G $S))
                 ($bodies (map-atom $arms (Arm $c $pat $parts $smaller)
                    (let (Says $b) (dev:asks $G (cons-atom $f (dev:at $ps $j $pat))) $b)))
                 ($deps (dev:uses $G (cons-atom $type $bodies)))
                 ($vary (dev:varying $f $j $ps $As $bodies))
                 ($more (map-atom $vary ($i $A) ((index-atom $ps $i) $A)))
                 ($Gf (dev:declare $G $f (Def $deps $T)))
                 ($cases (map-atom (dev:zip $arms $bodies) (Zip (Arm $c $pat $parts $smaller) $b)
                    (let* (($hyps (map-atom $smaller ($y $h $k) ($y $h)))
                           ($env (union-atom (dev:given $G) (union-atom $rows
                              (union-atom $parts (dev:one (@rec (Rec $f $j $vary $hyps $R))))))))
                      (dev:arm $c $parts $smaller (dev:over $more (dev:check $Gf $env $b $R) lam))))))
            (dev:close $Gf $f $deps $T
              (dev:over $rows (foldl-atom $more (dev:induction $G $S (dev:over $more $R all) $cases (index-atom $ps $j))
                                $g ($p $A) (app $g $p)) lam))))))))
; The source reader returns a function of every argument after the
; split. Carry that same telescope in the induction even when a recursive
; call passes these arguments unchanged. Otherwise the two eliminators
; can agree on closed values yet disagree on a variable list.
(= (dev:varying $f $j $ps $As $bodies)
   (let $calls (foldl-atom $bodies () $all $b (union-atom $all (dev:calls $f $b)))
     (foldl-atom (range-atom 0 (size-atom $ps)) () $vary $i
       (if (if (>= $i $j) (== $i $j)
             (foldl-atom $calls True $same $c (if $same (== (index-atom $c (+ $i 1)) (index-atom $ps $i)) False)))
         $vary (union-atom $vary (dev:one ($i (index-atom $As $i))))))))
(= (dev:calls $f $t)
   (if (dev:expr $t)
     (foldl-atom $t (if (== (car-atom $t) $f) (dev:one $t) ()) $all $u (union-atom $all (dev:calls $f $u)))
     ()))
(= (dev:taken $G $f $ps $As)
   (foldl-atom (range-atom 0 (size-atom $As)) none $j $i
     (if (== $j none)
       (let* (($A (index-atom $As $i)) ($D (if (dev:expr $A) (car-atom $A) $A)))
         (case (dev:entry $G $D)
           (((Data $deps $own $ctors)
              (foldl-atom (dev:arms $G $A) none $r (Arm $c $pat $parts $smaller)
                (if (== $r none)
                  (case (dev:asks $G (cons-atom $f (dev:at $ps $i $pat))) ((none none) ($o $i)))
                  $r)))
            ($other none))))
       $j)))
(= (dev:close $G $f $deps $T $body)
   (let* (($given (dev:rows $G $deps))
          ($G1 (case (dev:entry $G $f) ((none (dev:declare $G $f (Def $deps $T))) ($known $G)))))
     (Made $G1 $f (dev:over $given $T all) (dev:over $given $body lam))))

; Rewriting with the same equations, and the one step of a function.
(= (dev:run $G $t)
   (if (dev:expr $t)
     (let $u (map-atom $t $s (dev:run $G $s))
       (case $u
         ((((\ $x $b) $a) (dev:run $G (dev:put $x $a $b)))
          ($other (case (dev:asks $G $u) (((Says $r) (dev:run $G $r)) (none $u)))))))
     $t))

; Rewriting with laws that have proofs: hypotheses, and earlier theorems
; that the user names. A law is used in the direction that makes the term
; smaller, so that every search ends, also from a false statement. Later
; declarations count as larger (the lexicographic path order).
(= (dev:slots $n)
   (map-atom (range-atom 0 $n) $i (scope:fresh (Contextual 1 (lam (idx 0))))))
(= (dev:rank (Dev $ctx $sig $eqs $n) $env $x)
   (case (match $sig (rank $x $r) $r)
     ((Empty (foldl-atom (range-atom 0 (size-atom $env)) 0 $r $i
               (let ($y $T) (index-atom $env $i) (if (== $y $x) (+ $i 1) $r))))
      ($r $r))))
(= (dev:head $t) (if (dev:expr $t) (car-atom $t) $t))
(= (dev:rest $t) (if (dev:expr $t) (cdr-atom $t) ()))
(= (dev:above $G $env $s $t)
   (if (== $s $t) False
     (let* (($f (dev:head $s)) ($g (dev:head $t)))
       (if (== $f $g) (dev:first $G $env $s (dev:rest $s) $t (dev:rest $t))
         (if (> (dev:rank $G $env $f) (dev:rank $G $env $g)) (dev:above-all $G $env $s (dev:rest $t))
           (dev:some-above $G $env (dev:rest $s) $t))))))
(= (dev:above-all $G $env $s $ts) (foldl-atom $ts True $all $u (if $all (dev:above $G $env $s $u) False)))
(= (dev:some-above $G $env $ss $t)
   (foldl-atom $ss False $yes $u (if $yes True (if (== $u $t) True (dev:above $G $env $u $t)))))
(= (dev:first $G $env $s $ss $t $ts)
   (if (or (== $ss ()) (== $ts ())) False
     (let* ((($a $more) (decons-atom $ss)) (($b $others) (decons-atom $ts)))
       (if (== $a $b) (dev:first $G $env $s $more $t $others)
         (if (dev:above $G $env $a $b) (dev:above-all $G $env $s $others)
           (dev:some-above $G $env $more $t))))))
(= (dev:settled $t)
   (if (dev:expr $t) (foldl-atom $t True $ok $u (if $ok (dev:settled $u) False)) (not (== (get-metatype $t) Variable))))
(= (dev:turned $G $env $xs $from $to $how $t)
   (let* (($names (map-atom $xs ($x $T) $x)) ($vs (dev:slots (size-atom $xs)))
          ($pattern (dev:puts $names $vs $from)) ($result (dev:puts $names $vs $to)))
     (unify $pattern $t
       (if (if (dev:settled $result) (dev:above $G $env $t $result) False) (Hit $result $how (dev:zip $xs $vs)) none)
       none)))
(= (dev:root $G $env $laws $t)
   (foldl-atom $laws none $hit (Law $xs $l $r $by)
     (if (== $hit none)
       (case (dev:turned $G $env $xs $l $r (Ahead $by) $t)
         ((none (dev:turned $G $env $xs $r $l (Back $by) $t)) ($found $found)))
       $hit)))
(= (dev:redex $G $env $laws $t)
   (case (dev:root $G $env $laws $t)
     (((Hit $u $by $vs) (Redex z.1 $t $u $by $vs))
      (none (if (if (dev:expr $t) (not (== (car-atom $t) \)) False)
        (foldl-atom (range-atom 0 (size-atom $t)) none $r $i
          (if (== $r none)
            (case (dev:redex $G $env $laws (index-atom $t $i))
              (((Redex $C $a $b $by $vs) (Redex (dev:at $t $i $C) $a $b $by $vs)) ($o none)))
            $r))
        none)))))
(= (dev:reason $G $env $by $vs)
   (let $es (foldl-atom $vs () $done (Zip ($x $T) $v)
               (let $T1 (foldl-atom (dev:zip $vs $done) $T $s (Zip (Zip ($y $S) $w) $e) (dev:put $y $e $s))
                 (union-atom $done (dev:one (dev:check $G $env $v $T1)))))
     (case $by
       (((Hypothesis $h) (foldl-atom $es $h $f $e (app $f $e)))
        ((Theorem $name $deps) (ref $name (union-atom $deps $es)))))))
; From a proof that $start equals C[a] and a reason for a = b, one path
; induction gives that $start equals C[b]. No lemma is needed.
(= (dev:simplify $G $env $laws $t $T $start $proof)
   (let $u (dev:run $G $t)
     (case (dev:redex $G $env $laws $u)
       (((Redex $C $a $b $by $vs)
          (let* (((Got $a1 $A) (dev:infer $G $env $a none)) ($b1 (dev:check $G $env $b $A))
                 ($C1 (dev:check $G (union-atom $env (dev:one (z.1 $A))) $C $T)))
            (dev:simplify $G $env $laws (dev:put z.1 $b $C) $T $start
              (path $A $a1 z.1 (idt $T $start $C1) $proof $b1
                (case $by (((Ahead $law) (dev:reason $G $env $law $vs))
                           ((Back $law) (path $A $b1 z.1 (idt $A z.1 $b1) (rfl $b1) $a1 (dev:reason $G $env $law $vs)))))))))
        (none (To $u $proof))))))
; Rewriting can stop at two spellings of the same term, such as a
; decimal and its constructor form. Test conversion under the actual
; local telescope. A successful attempt still needs the complete proof.
(= (dev:convert $G $env $A $l $r)
   (let* (($x (dev:check $G $env $l $A))
          ($y (dev:check $G $env $r $A))
          ($T (dev:spell (dev:over $env (idt $A $x $y) all)))
          ($t (dev:spell (dev:over $env (rfl $x) lam)))
          ((Contextual 0 (Candidate $claim $proof)) (dev:scope (quote (Candidate $T $t)))))
     (type:check $proof $claim)))
(= (dev:agree $G $env $A $l $r)
   (if (== $l $r) True
     (case (dev:convert $G $env $A $l $r)
       (((Checked $_) True) ($_ False)))))

; A decreasing rewrite can leave an induction hypothesis facing
; the other way. Use a fully instantiated hypothesis once, only if
; conversion then closes the branch. Never restart simplification
; from the larger expression.
(= (dev:finish-step $G $env $T $start $p $u $v $a $b $h)
   (let* (($C (dev:put $a z.1 $u))
          (False (== $C $u))
          (True (== (dev:put z.1 $a $C) $u))
          (True (dev:agree $G $env $T (dev:put z.1 $b $C) $v))
          ((Got $x $A) (dev:infer $G $env $a none))
          ($y (dev:check $G $env $b $A))
          ($target (dev:check $G (union-atom $env (dev:one (z.1 $A))) $C $T)))
     (Closed (path $A $x z.1 (idt $T $start $target) $p $y $h))))

(= (dev:finish $G $env $laws $T $L $p $u $v)
   (if (dev:agree $G $env $T $u $v) (Closed $p)
     (foldl-atom $laws Missing $result $rule
       (if (== $result Missing)
         (case $rule
           (((Law () $a $b (Hypothesis $h))
             (case (dev:finish-step $G $env $T $L $p $u $v $a $b $h)
               ((Empty Missing) ($answer $answer))))
            ($_ Missing)))
         $result))))

(= (dev:same $G $env $laws $l $r $T)
   (let* (($L (dev:check $G $env $l $T)) ($R (dev:check $G $env $r $T))
          ((To $l1 $p) (dev:simplify $G $env $laws $l $T $L (rfl $L)))
          ((To $r1 $q) (dev:simplify $G $env $laws $r $T $R (rfl $R))))
     (case (dev:finish $G $env $laws $T $L $p $l1 $r1)
       (((Closed $left)
          (if (== $q (rfl $R)) $left
             (app (path $T $R z.1 (all h.0 (idt $T $L z.1) (idt $T $L $R)) (lam h.0 (idt $T $L $R) h.0)
                        (dev:check $G $env $r1 $T) $q) $left)))
        (Missing (left $l1 $r1))))))

(= (dev:typed-rows $G $binders)
   (map-atom $binders (: $x $T) ($x (dev:type $G $T))))
; A supplied proof is applied at each use, like a local hypothesis.
; Its proposed equation guides rewriting. The final type check sees
; the proof itself, even when the caller supplied a misleading label.
(= (dev:theorem-law $G $hint)
   (case $hint
     (((by $claim $proof)
       (let (Claim $name $binders $l $r $_on $_using) (dev:read-claim $claim)
         (Law (dev:typed-rows $G $binders) $l $r (Hypothesis $proof))))
      ($name (let (Thm $deps $xs $l $r) (dev:entry $G $name)
               (Law $xs $l $r (Theorem $name $deps)))))))
(= (dev:prove $G $name $binders $l $r $on $using)
   (case (dev:derive $G $name $binders $l $r $on $using)
     (((Proof $deps $rows $conclusion $body)
       (let $G1 (dev:declare $G $name (Thm $deps $rows $l $r))
         (dev:close $G1 $name $deps (dev:over $rows $conclusion all) $body)))
      ($open $open))))

; Trying an induction does not declare a theorem. The same producer is
; used by a written induction and by a resumable search over binders.
(= (dev:derive $G $name $binders $l $r $on $using)
   (let* (($rows (dev:typed-rows $G $binders))
          ($env (union-atom (dev:given $G) $rows)) ($deps (dev:uses $G ($binders $l $r)))
          ((Got $l1 $T) (dev:infer $G $env $l none)) ($r1 (dev:check $G $env $r $T))
          ($laws (map-atom $using $u (dev:theorem-law $G $u)))
          ($goal (idt $T $l1 $r1)))
     (if (== $on ())
       (let $p (dev:same $G $env $laws $l $r $T)
         (case $p (((left $a $b) (Open $name (dev:one (to-show $a $b))))
                   ($o (Proof $deps $rows $goal (dev:over $rows $p lam))))))
       (let* (($c (car-atom $on)) ($every (cdr-atom $on)) ($S (dev:get $rows $c none))
              ($more (map-atom $every $x ($x (dev:get $rows $x none))))
              ($cases (map-atom (dev:arms $G $S) (Arm $k $pat $parts $smaller)
                 (let $hyps (map-atom $smaller ($y $h $kind)
                        (let $l2 (dev:run $G (dev:put $c (if (== $kind Itself) $y ($y ?e)) $l))
                          (let $r2 (dev:run $G (dev:put $c (if (== $kind Itself) $y ($y ?e)) $r))
                            (Law (case $kind (((Each $x $B) (cons-atom (?e $B) $more)) ($o $more))) $l2 $r2 (Hypothesis $h)))))
                   (Case $k $parts $smaller
                     (dev:same $G (union-atom $env $parts) (union-atom $hyps $laws) (dev:put $c $pat $l) (dev:put $c $pat $r) $T)))))
              ($open (foldl-atom $cases () $all (Case $k $ps $sm $p)
                 (case $p (((left $a $b) (union-atom $all (dev:one ($k (to-show $a $b))))) ($o $all))))))
         (if (== $open ())
           (let $motive (dev:over $more (idt $T (dev:put $c code $l1) (dev:put $c code $r1)) all)
             (Proof $deps $rows $goal
               (dev:over $rows (foldl-atom $every
                  (dev:induction $G $S $motive
                    (map-atom $cases (Case $k $ps $sm $p) (dev:arm $k $ps $sm (dev:over $more $p lam))) $c)
                  $g $x (app $g $x)) lam)))
           (Open $name $open))))))

; Data. A field may be named, (q : Q), when later fields speak of it.
; known gives the shape of a type that the signature has already.
(= (dev:data $G $head $ctors)
   (let* (($D (if (dev:expr $head) (car-atom $head) $head))
          ($params (if (dev:expr $head) (map-atom (dev:binders (cdr-atom $head)) (: $x $T) ($x (dev:type $G $T))) ()))
          ($own (map-atom $params ($x $T) $x))
          ($deps (dev:uses $G $ctors))
          ($names (map-atom $ctors $c (if (dev:expr $c) (car-atom $c) $c)))
          ($G1 (dev:declare $G $D (Data $deps $own $names)))
          ($rows (map-atom $ctors $c
             ((if (dev:expr $c) (car-atom $c) $c)
              (foldl-atom (if (dev:expr $c) (cdr-atom $c) ()) () $fs $f
                (union-atom $fs
                  (if (dev:binder $f) (map-atom (dev:typed $f) (: $x $T) ($x (dev:type $G1 $T)))
                    (dev:one (_ (dev:type $G1 $f)))))))))
          ($ctors-added (foldl-atom $rows $G1 $g ($c $fields) (dev:declare $g $c (Ctor $D $fields))))
          ; Order primitive arithmetic after the constructors it
          ; eliminates. This gives no equations or typing privileges.
          ($G2 (if (== $D Nat) (dev:order (dev:order $ctors-added +) *) $ctors-added))
          ($all (union-atom (dev:rows $G $deps) $params))
          ($self (dev:app $D (union-atom $deps $own))))
     (MadeData $G2 $D (size-atom $all) (dev:over $all (srt 0) all)
        (map-atom $rows ($c $fields) ($c (dev:over (union-atom $all $fields) $self all))))))

; The spelling that the checker reads.
(= (dev:spell $t)
   (case $t
     (((lam $x $A $b) (dev:tuple fn ($x (dev:spell $A) (dev:spell $b))))
      ((abs $x $b) (dev:tuple fn ($x (dev:spell $b))))
      ((all $x $A $B) (dev:tuple Pi ($x (dev:spell $A) (dev:spell $B))))
      ; The first element can itself be a lambda. Build the two
      ; operands as data without applying it to the second element.
      ((app $f $a) (dev:tuple App (dev:pair (dev:spell $f) (dev:spell $a))))
      ((ref $f $args) (dev:tuple Ref (cons-atom $f (map-atom $args $a (dev:spell $a)))))
      ((primitive $op $a $b) (dev:tuple $op (dev:pair (dev:spell $a) (dev:spell $b))))
      ((srt $n) (dev:tuple Sort (dev:one $n)))
      ((idt $T $a $b) (dev:tuple Id ((dev:spell $T) (dev:spell $a) (dev:spell $b))))
      ((rfl $a) (dev:tuple Refl (dev:one (dev:spell $a))))
      ((path $A $a $y $M $base $b $p)
         (let* (($A1 (dev:spell $A)) ($a1 (dev:spell $a)) ($e (dev:tuple Id ($A1 $a1 $y)))
                ($inner (dev:tuple fn (z.0 $e (dev:spell $M)))) ($motive (dev:tuple fn ($y $A1 $inner))))
           (dev:tuple J ($A1 $a1 $motive (dev:spell $base) (dev:spell $b) (dev:spell $p)))))
      ((ind $D $ps $m $cases $x)
         (dev:tuple IndG ($D (cons-atom Params (map-atom $ps $p (dev:spell $p))) (dev:spell $m)
            (cons-atom Cases (map-atom $cases (Case $c $b) (Case $c (dev:spell $b)))) (Indices) (dev:spell $x))))
      ; Already scoped subterms must travel as a whole. A detached
      ; body could contain an index that belongs to this binder.
      ($other (if (dev:expr $t)
        (case (car-atom $t)
          ((Lam $t) (Pi $t) (Sigma $t) ($_ (map-atom $t $u (dev:spell $u)))))
        $t)))))
(= (dev:tuple $h $args) (cons-atom $h $args))
; A type can be declared after its equation. Construct its fields
; as data so the new unary function is never called on its own type.
(= (dev:admit $sp $name $row)
   (let $atom (dev:tuple : (dev:pair $name $row)) (let $ok (add-atom $sp $atom) $name)))

; An indexed case definition. The last argument of each row is its
; body. Names before it bind fields, induction hypotheses and any
; arguments in the result. The admitted family fixes the split between
; parameters and indices. The ordinary checker checks every case.
(= (dev:abstract $xs $body)
   (foldl-atom (reverse $xs) $body $b $x (abs $x $b)))
(= (dev:distinct $names)
   (if (== $names ()) True
     (let ($x $rest) (decons-atom $names)
       (if (and (== (get-metatype $x) Symbol) (not (dev:has $rest $x)))
         (dev:distinct $rest) False))))

; A later input such as a memory indexed by the initial state varies
; with the subject. It and the rest of the telescope go in the motive.
; A bound occurrence inside a type cannot refer to an outer name.
(= (dev:mentions $site $names)
   (case (scope:view $site)
     (((Leaf $x) (dev:has $names $x))
      ((Children $xs) (foldl-atom $xs False $yes $x
                         (if $yes True (dev:mentions $x $names))))
      ($other False))))
(= (dev:fixed $inputs $major $locals $past $n)
   (if (== $inputs ()) $n
     (let* ((($first $rest) (decons-atom $inputs)) (($x $A) $first))
       (if (if $past (dev:mentions (quote (Contextual 0 $A)) $locals) False)
         $n
         (dev:fixed $rest $major $locals (or $past (== $x $major)) (+ $n 1))))))

; A single field can be written (x T). The grouped spelling
; (x y : T) uses the same binder reader as a theorem in develop.
; Expanding a group must not let an earlier name capture a free
; occurrence in the type of the next binder.
(= (dev:input-group $group)
   (if (dev:binder $group)
     (let* (($fields (map-atom (dev:typed $group) (: $x $T) (quote ($x $T))))
            ($n (size-atom $fields)))
       (if (> $n 1)
         (let* (($xs (map-atom $fields ($x $A) $x))
                ($type (index-atom (car-atom $fields) 1)))
           (if (dev:mentions (quote (Contextual 0 $type)) (dev:names $xs (- $n 1)))
             (empty) $fields))
         $fields))
     (let ($name $T) $group (dev:one $group))))
(= (dev:inputs $written)
   (foldl-atom $written () $out $group (union-atom $out (dev:input-group $group))))

; The reader already scoped any inner fn, Pi or Sigma. Name these
; binders afresh against the whole declaration before resolving the
; surrounding generated binders.
(= (dev:scope $form)
   (scope:read (__cetta_abt_print (AbtSignatures) $form)))
(= (dev:publish $sp $name $type $value)
   (case (in $sp (type:check $value $type Definition))
     (((Checked $declaration)
       (let $_ (dev:admit $sp $name $declaration) ()))
      ($wrong $wrong))))

(= (dev:submit $sp $name $inputs $result $body)
   (let* (($T (dev:spell (dev:over $inputs $result all)))
          ($t (dev:spell $body)))
     (case (dev:scope (quote (Candidate $T $t)))
       (((Contextual 0 (Candidate $type $value))
          (dev:publish $sp $name $type $value))
        ($bad (Rejected invalid-binders))))))

; Each constructor supplies only its fields and result indices. Build
; the same scoped products as a definition. Before publishing, ask
; for the induction rule in the proposed extension of this Space.
(= (dev:binds $name $inputs)
   (dev:distinct (cons-atom $name (map-atom $inputs ($x $A) $x))))
(= (dev:family-row $D $params $arity $c $written $indices)
   (let* (($fields (dev:inputs $written)) ($all (union-atom $params $fields)))
     (if (and (dev:binds $D $all) (== $arity (size-atom $indices)))
       (let* (($args (map-atom $params ($x $A) $x))
              ($result (dev:app $D (union-atom $args $indices))))
         (dev:tuple $c (dev:one (dev:over $all $result Pi))))
       (empty))))
(= (dev:family-spec $D $given $written $sort $rows)
   (let* (($params (dev:inputs $given)) ($indices (dev:inputs $written))
          ($all (union-atom $params $indices)) ($n (size-atom $params)))
     (if (dev:binds $D $all)
       (let* (($kind (dev:over $all $sort Pi))
              ($ctors (map-atom $rows ($c $fs $is)
                        (dev:family-row $D $params (size-atom $indices) $c $fs $is))))
         (if (== (size-atom $ctors) (size-atom $rows))
           (dev:tuple Inductive ($n $kind (cons-atom Constructors $ctors)))
           (empty)))
       (empty))))
(= (dev:vacant $sp $name)
   (case (match $sp (: $name $decl) present) ((Empty True) ($old False))))
(= (dev:publish-family $sp $D (Inductive $n $kind $ctors))
   (let $heads (map-atom (cdr-atom $ctors) ($c $type $plan) (quote ($c $type)))
     (if (foldl-atom $heads (dev:vacant $sp $D) $ok ($c $type)
            (if $ok (dev:vacant $sp $c) False))
       (let* (($decl (dev:tuple Inductive ($n $kind (cons-atom Constructors $heads))))
              ($_ (dev:admit $sp $D $decl))) ())
       (Rejected already-declared))))
(= (by-family $sp ($D $given $written $sort $rows))
   (case (dev:family-spec $D $given $written $sort $rows)
     ((Empty (Rejected malformed-family))
      ($spec
       (case (dev:scope $spec)
         (((Contextual 0 $scoped)
            (case (in $sp (type:induction $D $scoped))
              (((Induction $name $rule) (dev:publish-family $sp $name $rule))
               ($wrong $wrong))))
          ($bad (Rejected invalid-binders))))))))

(= (dev:present $sp $name $written $form)
   (case (dev:inputs $written)
     ((Empty (Rejected malformed-inputs))
      ($inputs
       (let $vars (map-atom $inputs ($x $A) $x)
         (if (dev:distinct $vars)
           (if (dev:vacant $sp $name)
             (dev:prepare $sp $name $inputs $vars $form)
             (Rejected already-declared))
           (Rejected ambiguous-inputs)))))))

; Reverse the final equality under all the original binders. Apply the
; named proof to those same variables, including when its body is opaque.
(= (dev:reverse-path $source $T)
   (let* (((Telescope $types $end) (tel:spine (Contextual 0 $T)))
          ($xs (tel:fresh (size-atom $types))))
     (case (tel:apply $end $xs)
       (((Id $A $x $y)
          (let* (($target (tel:forall $types (tel:cut $xs (quote (Id $A $y $x)))))
                 ($call (cons-atom Ref (cons-atom $source $xs)))
                 ($value (tel:discharge () (tel:cut $xs (quote (Ref identity::sym $call))))))
            (quote (Proposed $target $value))))
        ($other (Rejected expected-identity))))))

(= (by-symmetry $sp $source)
   (if (and (== (get-metatype $source) Symbol)
            (== (count (reify (match $sp (: $source $decl) found))) 1))
     (case (match $sp (: $source $entry) $entry)
       (((Definition $T $body) (dev:reverse-path $source $T))
        ((Opaque $T $body) (dev:reverse-path $source $T))
        ($other (Rejected expected-theorem))))
     (Rejected expected-theorem)))

(= (by-symmetry $sp $name $source)
   (if (not (== (get-metatype $name) Symbol)) (Rejected malformed-inputs)
     (if (dev:vacant $sp $name)
       (case (by-symmetry $sp $source)
         (((Proposed $type $value) (dev:publish $sp $name $type $value))
          ($other $other)))
       (Rejected already-declared))))

(= (by-term $sp ($name $written $result $body))
   (dev:present $sp $name $written (quote (Body $result $body))))
(= (by-refl $sp $claim)
   (case $claim
     ((($name $written (== $left $right))
       (dev:present $sp $name $written (quote (Reflexivity $left $right))))
      ($other (Rejected expected-equation)))))

; A search over proof terms. Checking the candidate is the only way to
; obtain a declaration. A rejected candidate tells us nothing about the
; remaining candidates. Hand the caller the cursor to control the budget.
(= (dev:reflexive $goal)
   (let* (((Telescope $types $end) (tel:spine (Contextual 0 $goal)))
          ($xs (tel:fresh (size-atom $types))))
     (case (tel:apply $end $xs)
       (((Id $_A $_left $right) (tel:discharge () (tel:cut $xs (quote (Refl $right)))))
        ($_ (empty))))))
(= (dev:verdict $result)
   (case $result
     (((Checked $decl) (Proved $decl))
      ((Rejected $why $question) (empty))
      ($open $open))))
(= (dev:try-proof $goal $proof)
   (dev:verdict (type:check $proof $goal Definition)))
(= (auto $goal $hints)
   (search
     (let $proof (amb (dev:reflexive $goal)
                   (let* (($indices (range-atom 0 (size-atom $hints)))
                          ($i (superpose $indices)))
                      (index-atom $hints $i)))
       (dev:try-proof $goal $proof))))

; In g(x) = x the last input supplies the equality carrier.
; Reopen the telescope once so parameter names cannot capture indices.
(= (dev:constructor-goal $request)
   (if (== (dev:head $request) theorem)
     (let* ((True (foldl-atom (dev:drop $request 2) True $ok $part
                     (and $ok (or (dev:binder $part) (== (dev:head $part) ==)))))
            ((Equation $types $lhs $rhs) (equation-scope $request))
            ((Bound 0) (scope:view $rhs))
            (($last $_) (decons-atom (reverse $types)))
            ($xs (tel:fresh (size-atom $types)))
            ($A (tel:apply $last (tel:take $xs (- (size-atom $xs) 1))))
            ($l (tel:apply $lhs $xs)) ($r (tel:apply $rhs $xs)))
       (tel:forall $types (tel:cut $xs (quote (Id $A $l $r)))))
     $request))

(= (dev:constructor-proof $m $request)
   (case (let* (((Contextual 0 $q) (scope:generalize $request))
                ($T (dev:constructor-goal $q))
                ($proof (ind:congruence $m $T)))
           (quote (Has $proof $T)))
     ((Empty (Residual outside-congruence))
      ((Has $p $T)
        (case (module:query $m (quote (type:check $p $T Definition)))
          (((Answers ($verdict)) (dev:verdict $verdict))
           ($other (Residual $other))))))))

; The development suggests proofs. Read the actual written claim in
; the receiving space. No candidate installs a theorem.
(= (auto $sp $development $claim)
   (case $development
     ((ByConstructors (search (dev:constructor-proof $sp $claim)))
      ((Development $log $G True)
       (if (== (dev:head $claim) theorem)
         (case (dev:read-claim $claim)
           (((Claim $name $binders $l $r $on $using)
             (if (dev:distinct (map-atom $binders (: $x $type) $x))
               (in $sp (search (dev:seek $G $name $binders $l $r $on $using)))
               (Rejected ambiguous-inputs)))
            (Empty (Rejected expected-equation))))
         (Rejected expected-theorem)))
      ((Development $log $G False) (Rejected $log))
      ($other (Rejected expected-development)))))
(= (dev:plan $G $binders $on)
   (if (== $on ())
     (amb () (let (: $x $type) (superpose $binders)
               (case (dev:entry $G (dev:head (dev:type $G $type)))
                 (((Data $deps $params $ctors) (dev:one $x)) ($other (empty))))))
     $on))
; Only the types have the internal spelling of the development.
; A user call called app or ref must keep its ordinary head.
(= (dev:bind-written $head $rows $term)
   (foldl-atom (reverse $rows) $term $inner ($x $A)
     (dev:tuple $head (cons-atom $x (dev:pair (dev:spell $A) $inner)))))
(= (dev:seek $G $name $binders $l $r $on $using)
   (let* (($plan (dev:plan $G $binders $on))
          ((Proof $deps $rows (idt $A $_l $_r) $body)
           (dev:derive $G $name $binders $l $r $plan $using)))
     (if (== $deps ())
       (let* (($carrier (dev:spell $A))
              ($goal (dev:bind-written Pi $rows (quote (Id $carrier $l $r))))
              ($proof (dev:spell $body)))
         (case (dev:scope (quote (Candidate $goal $proof)))
           (((Contextual 0 (Candidate $type $p)) (dev:try-proof $type $p))
            ($bad (Rejected invalid-binders)))))
       (Residual given-parameters $name))))
(= (by-cases $sp ($name $written $major $result $rows))
   (dev:present $sp $name $written (quote (Split $major $result $rows))))

(= (dev:prepare $sp $name $inputs $vars (Body $result $body))
   (dev:submit $sp $name $inputs $result (dev:abstract $vars $body)))
; Infer the carrier under the written binders. Peel only those binders:
; equality of functions can itself have a Pi as its carrier.
(= (dev:body-at $term $xs)
   (let $body (foldl-atom $xs (Contextual 0 $term) $site $_
                (let (Children ($_op $_A $body)) (scope:view $site) $body))
     (tel:apply $body $xs)))
(= (dev:refl-claim $count $T $left $right)
   (let* (((Telescope $types $end) (tel:split $count (Contextual 0 $T)))
          ($xs (tel:fresh $count))
          ($A (tel:apply $end $xs))
          ($l (dev:body-at $left $xs))
          ($r (dev:body-at $right $xs))
          ($goal (tel:forall $types (tel:cut $xs (quote (Id $A $l $r)))))
          ($proof (tel:discharge () (tel:cut $xs (quote (Refl $r))))))
     (quote (Candidate $goal $proof))))
(= (dev:carrier $sp $l $r)
   (case (in $sp (type:infer $l))
     (((Residual $why $q)
       (case (in $sp (type:infer $r))
         (((Typed $T) (Typed $T)) ($other (quote (Residual $why $q))))))
      ($first $first))))
(= (dev:prepare $sp $name $inputs $vars (Reflexivity $a $b))
   (let* (($left (dev:bind-written fn $inputs $a))
          ($right (dev:bind-written fn $inputs $b)))
     (case (dev:scope (quote (Sides $left $right)))
       (((Contextual 0 (Sides $l $r))
         (case (dev:carrier $sp $l $r)
           (((Typed $T)
             (let (Candidate $goal $proof) (dev:refl-claim (size-atom $inputs) $T $l $r)
               (case (dev:publish $sp $name $goal $proof)
                 ((() (Proved $name)) ($wrong $wrong)))))
            ($open $open))))
        ($bad (Rejected invalid-binders))))))
(= (dev:prepare $sp $name $inputs $vars (Split $major $result $rows))
   (case (dev:split $sp $inputs False $major $result $rows)
     (((Ok $body) (dev:submit $sp $name $inputs $result $body))
      ($err $err))))

; Nested case splits reuse the telescope scope services: bind variables
; with dev:scope, peel Lam cuts, and instantiate simultaneously with tel:apply.
(= (dev:pair $a $b) (cons-atom $a (cons-atom $b ())))
(= (dev:peel-lams $k $site)
   (if (== $k 0) $site
     (case (scope:view $site)
       (((Children ($op $body))
          (if (== (scope:view $op) (Leaf Lam)) (dev:peel-lams (- $k 1) $body) InvalidScope))
        ($bad InvalidScope)))))
(= (dev:bind-cut $xs $term)
   (dev:peel-lams (size-atom $xs) (dev:scope (dev:spell (dev:abstract $xs $term)))))
(= (dev:subst $xs $vs $term)
   (if (== $xs ()) $term
     (let $cut (dev:bind-cut $xs $term)
       (if (== $cut InvalidScope) InvalidScope (tel:apply $cut $vs)))))
(= (dev:close-pi $rows $body)
   (if (== $rows ()) $body
     (case (dev:scope (dev:spell (dev:over $rows $body all)))
       (((Contextual 0 $t) $t) ($bad InvalidScope)))))

; Build a Child or arbitrarily nested (Each ... Child) induction-hypothesis
; type directly via tel:split, tel:fresh, tel:cut and tel:forall.
(= (dev:each-depth $fk)
   (case $fk ((Child 0) ((Each $sub) (+ 1 (dev:each-depth $sub))) ($other -1))))
(= (dev:ih-type $fk $f $ftype $n $motive-cut)
   (let $d (dev:each-depth $fk)
     (case (tel:split $d (Contextual 0 $ftype))
       (((Telescope $args $cod-site)
          (let* (($vs (tel:fresh $d))
                 ($cod (tel:apply $cod-site $vs))
                 ($fapp (foldl-atom $vs $f $acc $v (dev:tuple App ($acc $v))))
                 ($ih (tel:apply $motive-cut (union-atom (dev:drop (dev:rest $cod) $n) (dev:one $fapp)))))
            (if (== $d 0) $ih (tel:forall $args (tel:cut $vs $ih)))))
        ($bad InvalidScope)))))

; Inner splits generalize every local variable depending transitively on
; the subject or its indices, regardless of field order.
(= (dev:partition-inner $env $locals $fixed $more $dep)
   (if (== $env ()) (Part $fixed $more)
     (let* ((($first $rest) (decons-atom $env)) (($x $A) $first))
       (if (dev:has $locals $x)
         (if (dev:mentions (quote (Contextual 0 $A)) (map-atom $more ($m $M) $m)) BadOrder
           (dev:partition-inner $rest $locals (union-atom $fixed (dev:one $first)) $more $dep))
         (if (dev:mentions (quote (Contextual 0 $A)) $dep)
           (dev:partition-inner $rest $locals $fixed (union-atom $more (dev:one $first))
             (union-atom $dep (dev:one $x)))
           (dev:partition-inner $rest $locals (union-atom $fixed (dev:one $first)) $more $dep))))))

(= (dev:find-ctor $ctors $c)
   (foldl-atom $ctors none $found $row (let ($k $T $plan) $row (if (== $k $c) $row $found))))
(= (dev:any-mentions $terms $names)
   (foldl-atom $terms False $yes $t (if $yes True (dev:mentions (quote (Contextual 0 $t)) $names))))

(= (dev:branch $frame $row)
   (if (not (and (dev:expr $row) (== (size-atom $row) 3))) (Rejected malformed-row)
     (let ($c $names $body) $row
       (if (not (== (get-metatype $names) Expression)) (Rejected malformed-row)
         (if (not (if (dev:expr $body) (== (car-atom $body) split) False))
           (Ok (Case $c (dev:abstract $names $body)))
           (if (not (== (size-atom $body) 3)) (Rejected malformed-split)
             (if (not (dev:distinct $names)) (Rejected ambiguous-binders)
               (let (Frame $sp $fixed $more $params $n $locals $result $ctors) $frame
                 (case (dev:find-ctor $ctors $c)
                   ((none (Rejected unknown-constructor))
                    (($ck $cT $plan)
                      (dev:branch-enter $frame $c $cT (cdr-atom $plan) $names
                        (index-atom $body 1) (index-atom $body 2)))))))))))))

(= (dev:branch-enter (Frame $sp $fixed $more $params $n $locals $result $ctors)
                     $c $cT $fspecs $names $submajor $subrows)
   (let* (($k (size-atom $fspecs))
          ($r (size-atom (filter-atom $fspecs $fs (not (== $fs Data)))))
          ($total (size-atom $names)))
     (if (or (< $total (+ $k $r)) (> $total (+ (+ $k $r) (size-atom $more))))
       (Rejected branch-arity)
       (let* (($fnames (dev:names $names $k)) ($ih-names (dev:names (dev:drop $names $k) $r))
              ($m-count (- $total (+ $k $r))) ($m-names (dev:drop $names (+ $k $r)))
              ($more-bound (dev:names $more $m-count)) ($more-rest (dev:drop $more $m-count))
              ((Telescope $all $end) (tel:spine (Contextual 0 $cT)))
              ($args (union-atom $params $fnames)))
         (if (not (== (size-atom $all) (+ $n $k))) (Rejected branch-arity)
           (let* (($surviving (filter-atom $fixed ($x $A) (not (dev:has $locals $x))))
                  ($shadowed (filter-atom $names $nm (dev:has (map-atom $surviving ($x $A) $x) $nm)))
                  ($live (union-atom $params (union-atom (dev:one $result)
                           (union-atom (map-atom $more ($mx $mT) $mT)
                             (map-atom $surviving ($sx $sT) $sT))))))
             (if (and (not (== $shadowed ())) (dev:any-mentions $live $shadowed))
               (Rejected shadowed-name)
               (let* (($surv1 (filter-atom $surviving ($x $A) (not (dev:has $shadowed $x))))
                      ($f-rows (map-atom (range-atom 0 $k) $i
                                 (Field (index-atom $fnames $i)
                                        (tel:apply (index-atom $all (+ $n $i)) (dev:names $args (+ $n $i)))
                                        (index-atom $fspecs $i))))
                      ($f-env (map-atom $f-rows (Field $fx $fA $ffk) (dev:pair $fx $fA)))
                      ($ret (tel:apply $end $args))
                      ($subst-vals (union-atom (dev:drop (dev:rest $ret) $n) (dev:one (dev:app $c $args))))
                      ($rec (filter-atom $f-rows (Field $fx $fA $ffk) (not (== $ffk Data))))
                      ($motive-cut (if (== $r 0) none (dev:bind-cut $locals (dev:close-pi $more $result))))
                      ($ih-env (map-atom (range-atom 0 $r) $i
                                 (let (Field $fx $fA $ffk) (index-atom $rec $i)
                                   (dev:pair (index-atom $ih-names $i)
                                     (dev:ih-type $ffk $fx $fA $n $motive-cut)))))
                      ($m-vars (union-atom $locals (map-atom $more-bound ($mx $mT) $mx)))
                      ($m-vals (union-atom $subst-vals $m-names))
                      ($mb-env (map-atom (range-atom 0 $m-count) $i
                                 (let ($mx $mT) (index-atom $more-bound $i)
                                   (dev:pair (index-atom $m-names $i) (dev:subst $m-vars $m-vals $mT)))))
                      ($sub-result (dev:subst $m-vars $m-vals (dev:close-pi $more-rest $result)))
                      ($env1 (union-atom $surv1 (union-atom $f-env (union-atom $ih-env $mb-env)))))
                 (case (dev:split $sp $env1 True $submajor $sub-result $subrows)
                   (((Ok $inner) (Ok (Case $c (dev:abstract $names $inner))))
                    ($err $err)))))))))))

(= (dev:split $sp $env $apply $major $result $rows)
   (if (not (== (get-metatype $rows) Expression)) (Rejected malformed-split)
     (let $domain (dev:get $env $major none)
       (if (== $domain none) (Rejected missing-subject)
         (let* (($D (dev:head $domain)) ($args (dev:rest $domain)))
           (case (in $sp (type:induction $D))
             (((Induction $F (Inductive $n $kind $ctors-box))
               (if (< (size-atom $args) $n) (Rejected family-arity)
                 (let* (($ctors (cdr-atom $ctors-box)) ($params (dev:names $args $n))
                        ($indices (dev:drop $args $n)) ($locals (union-atom $indices (dev:one $major)))
                        ($part (if $apply (dev:partition-inner $env $locals () () $locals)
                                 (let $cut (dev:fixed $env $major $locals False 0)
                                   (Part (dev:names $env $cut) (dev:drop $env $cut))))))
                   (case $part
                     ((BadOrder (Rejected ambiguous-indices))
                      ((Part $fixed $more)
                        (let $fixed-vars (map-atom $fixed ($x $A) $x)
                          (if (and (dev:distinct $locals)
                                   (foldl-atom $indices True $ok $i (and $ok (dev:has $fixed-vars $i))))
                            (let* (($motive (dev:abstract $locals (dev:over $more $result all)))
                                   ($frame (Frame $sp $fixed $more $params $n $locals $result $ctors))
                                   ($built (foldl-atom $rows (Ok ()) $acc $row
                                             (case $acc
                                               (((Ok $done)
                                                 (case (dev:branch $frame $row)
                                                   (((Ok $cn) (Ok (union-atom $done (dev:one $cn)))) ($err $err))))
                                                ($err $err))))))
                              (case $built
                                (((Ok $methods)
                                  (let $step (dev:tuple IndG ($D (cons-atom Params $params) $motive
                                               (cons-atom Cases $methods) (cons-atom Indices $indices) $major))
                                    (if $apply
                                      (Ok (foldl-atom $more $step $g ($m $M) (app $g $m)))
                                      (Ok (dev:abstract $fixed-vars $step)))))
                                 ($err $err))))
                            (Rejected ambiguous-indices)))))))))
              ($other (Rejected expected-family)))))))))

; Read the items in order and stop at the first that does not go through.
; Accepted is the checker's own verdict on the full term. Left lists what
; is still to be shown, case by case.
(= (develop $sp $items)
   (let (Development $log $G $ok) (develop $sp $items Context) $log))
(= (develop $sp $items Context)
   (let* (($eqs (new-space)) ($sig (new-space))
          ($stored (map-atom $items $i
             (case $i (((= $l $r) (let* (($f (car-atom $l)) ($ok (add-atom $eqs (rule $f $l $r)))) stored)) ($o other)))))
          ((State $G $log $going)
             (foldl-atom $items (State (Dev () $sig $eqs 1000) () True) $state $item
               (let (State $G $log $going) $state
                 (if $going (dev:item $sp $G $log $item) $state))))
          ($program (map-atom $items $i
             (case $i (((= $l $r) (dev:run-as-written $sp $log $l $r)) ($o other)))))
          ($result (reverse $log))
          ($_ (map-atom $result ($name $verdict)
                (if (== $verdict Accepted) (dev:publish-arrow $sp $G $name) ()))))
     (Development $result $G $going)))
; The equations keep their ordinary operational reading.
(= (dev:run-as-written $sp $log $l $r)
   (if (== (dev:get $log (car-atom $l) none) Accepted)
     (let* (($body (dev:runnable $r)) ($equation (dev:tuple = ($l $body))) ($ok (add-atom $sp $equation))) added)
     left-out))
(= (dev:runnable $t)
   (if (dev:expr $t)
     (case $t (((\ $x $b) (dev:tuple fn ($x (dev:runnable $b))))
               ($o (map-atom $t $u (dev:runnable $u)))))
     $t))
; Read an ordinary program under fresh inputs. The source checker
; sees every constructor case and checks structural descent before
; any equations enter the development's private search Space.
(= (dev:source $sp $f $T $n)
   (let* (($xs (tel:fresh $n))
          ($call (cons-atom $f $xs))
          ($body (tel:discharge () (tel:cut $xs $call))))
     (in $sp (type:check $body $T Definition))))

; Reopen each clause separately for the existing equation compiler.
; Its candidate must agree with the live function on open arguments.
; No declaration has been added to the caller at this point.
(= (dev:from-rows $sp $G $f $signature $n $T $live)
   (let* (((Dev $_ctx $sig $eqs $_rank) $G)
          ($rows (tel:clauses $sp $f $n))
          (False (== $rows ()))
          ($given (map-atom (dev:given $G) ($x $_type) $x))
          ($width (foldl-atom $rows 0 $w (Contextual $k $_) (if (> $k $w) $k $w)))
          ($reserved (union-atom (union-atom $given (dev:params $n))
                                 (union-atom (dev:parts $width) (dev:hyps $width))))
          (False (foldl-atom $rows False $bad $site
            (or $bad (dev:mentions $site $reserved))))
          ($_ (map-atom $rows $site
                 (let (Clause $lhs $rhs) (scope:fresh $site)
                   (add-atom $eqs (quote (rule $f $lhs $rhs))))))
          ($made (dev:define $G $f $signature))
          ((Made $_g $head $result $value) $made)
          (True (== $head $f))
          ((Contextual 0 (Candidate $computed $candidate))
           (dev:scope (dev:tuple Candidate (dev:pair (dev:spell $result) (dev:spell $value)))))
          (True (== $computed $T))
          ((Equal $_T) (in $sp (type:equal $T $live $candidate)))
          ($_record (add-atom $sig (quote (predeclared $f)))))
     $made))

(= (dev:existing $sp $G $f)
   (let (Dev $_ctx $_sig $eqs $_rank) $G
     (if (and (== (get-metatype $f) Symbol)
              (and (== (count (reify (match $sp (: $f $_decl) yes))) 1)
                   (== (count (reify (match $eqs (rule $f $_lhs $_rhs) yes))) 0)))
       (match $sp (: $f $signature)
         (let* ((True (dev:expr $signature))
                ((Contextual 0 $_closed) (scope:generalize $signature))
                (-> (car-atom $signature))
                ($type (dev:type $G $signature))
                ((Spine $args $_result) (dev:spine $type))
                ($n (size-atom $args))
                ((Contextual 0 $T) (dev:scope (dev:spell $type))))
           (case (dev:source $sp $f $T $n)
             (((Checked (Definition $_T $live))
                (dev:from-rows $sp $G $f $signature $n $T $live))
              ((Rejected $why $_asked) (Unbuilt (Rejected $why)))
              ((Residual $why $_asked) (Unbuilt (Residual $why)))
              ($_ (empty))))))
       (empty))))

; A closed family with ordinary, nondependent fields already tells
; the development the names and types of its constructors. Read the
; telescope under its own binders. Never erase a dependent field.
(= (dev:known-row $D ($key $T $_fields))
   (let* (((Telescope $types $end) (tel:spine (Contextual 0 $T)))
          (True (== (scope:view $end) (Leaf $D)))
          ($args (map-atom $types $site
                   (let (Leaf $A) (scope:view $site) $A)))
          (True (== (size-atom $types) (size-atom $args))))
     (dev:app $key $args)))

(= (dev:known $sp $D)
   (let* (((Induction $family (Inductive 0 (Sort 0) $ctors)) (in $sp (type:induction $D)))
          (True (== $family $D))
          ($rows (cdr-atom $ctors))
          ($shapes (map-atom $rows $row (dev:known-row $D $row)))
          (True (== (size-atom $rows) (size-atom $shapes))))
     (cons-atom known (cons-atom $D $shapes))))

(= (dev:item $sp $G $log $written)
   (case $written
      (((known $D)
        (case (dev:known $sp $D)
          ((Empty (State $G (cons-atom (quote ($D (Residual family-description))) $log) False))
           ($description (dev:written $sp $G $log $description)))))
       ((existing $name)
        (case (dev:existing $sp $G $name)
          ((Empty (State $G (cons-atom (quote ($name NoDefinition)) $log) False))
           ((Unbuilt $why) (State $G (cons-atom (quote ($name $why)) $log) False))
           ($made (dev:judge $sp $log $made)))))
       ($_ (dev:written $sp $G $log $written)))))
(= (dev:written $sp $G $log $written)
   (let* (($first (car-atom $written))
          ($item (if (dev:has (quote (given data known : = theorem)) $first) $written (car-atom (dev:typed $written))))
          ($kind (car-atom $item)))
     (if (== $kind given)
       (State (foldl-atom (dev:binders (cdr-atom $item)) $G $g (: $x $T)
                (let (Dev $ctx $sig $eqs $n) $g (Dev (union-atom $ctx (dev:one ($x (dev:type $g $T)))) $sig $eqs $n)))
              $log True)
     (if (or (== $kind data) (== $kind known))
       (let* (((MadeData $G2 $D $n $sort $rows) (dev:data $G (index-atom $item 1) (dev:drop $item 2)))
              ($ok (if (== $kind known) $D (dev:admit $sp $D (dev:tuple Inductive ($n (dev:spell $sort)
                  (dev:tuple Constructors (map-atom $rows ($c $T) ($c (dev:spell $T))))))))))
         (State $G2 $log True))
     (if (== $kind :)
       (let $f (index-atom $item 1)
         (case (dev:define $G $f (index-atom $item 2))
           ((Empty (State $G (cons-atom (quote ($f NoDefinition)) $log) False)) ($made (dev:judge $sp $log $made)))))
     (if (== $kind theorem)
       (let (Claim $name $binders $l $r $on $using) (dev:read-claim $item)
         (case (dev:prove $G $name $binders $l $r $on $using)
           ((Empty (State $G (cons-atom (quote ($name NoProof)) $log) False))
            ((Open $n $left) (State $G (cons-atom (quote ($name (Left $left))) $log) False))
            ($made (dev:judge $sp $log $made)))))
       (State $G $log True)))))))
(= (dev:read-claim $item)
   (let* (($name (index-atom $item 1)) ($ps (dev:drop $item 2))
          ($binders (dev:binders (filter-atom $ps $p (dev:binder $p))))
          (((== $l $r)) (filter-atom $ps $p (== (dev:head $p) ==)))
          ($on (foldl-atom $ps () $o $p (if (== (car-atom $p) induction) (cdr-atom $p) $o)))
          ($using (foldl-atom $ps () $o $p (if (== (car-atom $p) using) (cdr-atom $p) $o))))
     (Claim $name $binders $l $r $on $using)))
; Read the written theorem once under its named binders. Consumers
; inspect slots in the resulting telescope, independent of spelling.
(= (equation-scope $item)
   (let* (((Contextual 0 $claim) (scope:generalize $item))
          (theorem (car-atom $claim))
          ((Claim $_name $binders $lhs $rhs $_on $_using) (dev:read-claim $claim))
          ($names (map-atom $binders (: $x $_) $x))
          (True (dev:distinct $names))
          ($raw (foldl-atom (reverse $binders) (quote (Sides $lhs $rhs)) $inner (: $x $T)
                  (dev:tuple Pi (cons-atom $x (dev:pair $T $inner)))))
          ((Telescope $types $end) (tel:split (size-atom $binders) (dev:scope $raw)))
          ((Children ($_tag $a $b)) (scope:view $end)))
     (Equation $types $a $b)))

; Closed functions have exactly the written arguments. A function over
; given parameters has additional inputs in its mathematical telescope.
(= (dev:publish-arrow $sp $G $name)
   (case (dev:entry $G $name)
     (((Def () (all $x $A $B))
       (let (Dev $_ctx $sig $_eqs $_rank) $G
         (case (match $sig (predeclared $name) declared)
           ((Empty (dev:admit $sp $name (dev:spell (all $x $A $B))))
            (declared ())))))
      ($other ()))))
; Validate the candidate before adding the declaration. An invalid
; signature would prevent even unrelated later questions from checking.
(= (dev:judge $sp $log (Made $G $name $T $t))
   (let* (((Dev $_ctx $sig $_eqs $_rank) $G)
          ($fresh (case (match $sig (predeclared $name) declared)
                    ((declared True) (Empty (dev:vacant $sp $name)))))
          ($verdict (if $fresh (dev:submit $sp $name () $T $t) (Rejected already-declared))))
     (case $verdict
       ((() (State $G (cons-atom (quote ($name Accepted)) $log) True))
        ($other (State $G (cons-atom (quote ($name $other)) $log) False))))))
