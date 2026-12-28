; Build a proposal from a local proof, then subject it to ordinary
; replay at the recipient's exact question. There is no search here.
!(import! &self article)
!(import-as! &self evidence ev)
!(import! &self relay (reverse))

(= (interface:project-cover $m $key $claims $blocks $budget)
   (let $parts (foldl-atom $blocks (Parts 0 ()) $acc $block
                 (case $acc
                   (((Parts $n $ps)
                     (slice:part $m $key $claims $block $budget $n $ps))
                    ($bad $bad))))
     (case $parts
       (((Parts $n $rev)
         (let $out (reverse $rev)
            (Projected $n (quote (Cover $key (Courses $claims) $out)))))
        ($bad $bad)))))

(= (slice:part $m $key $claims (Block $rows $article $problem $source) $budget $n $ps)
   (let* (($flags (map-atom $rows $x (ev:has $claims $x)))
          ($kept (filter-atom $rows $x (ev:has $claims $x))))
     (if (== $rows $kept)
       (Parts $n (cons-atom (quote (Reviewed $key (Courses $rows) $article)) $ps))
       (if (== $source Local)
         (case (slice:replay $m $kept $flags $article $budget)
           (((Proved $new)
             (Parts (+ $n 1) (cons-atom (quote (Reviewed $key (Courses $kept) $new)) $ps)))
            ($bad $bad)))
         (Outside local-proof)))))

(= (slice:replay $m $kept $flags (Using $names $order $proof) $budget)
   (case (interface:stage-courses $m (interface:requests $kept)
           (quote (Pin (Courses $kept) $names $order)))
     (((ForReview $key $claims $now Inspect $goal)
       (let* (($all (cdr-atom $proof))
              ($index (- (size-atom $all) 1))
              ($path (slice:focus (article:rules ScopedEquations) $all $flags $index)))
          (case $path
            (((Focus $i $edits)
              (let $body (slice:pack $all $path)
                (interface:prove-course $goal (quote (Replay $body)) $budget)))
             ($bad $bad)))))
      ($bad $bad))))

; Positions in a shared proof are local and start at one. Use the
; same backwards closure and rank on its two different sorts of edges.
(= (slice:bit $i) (integer:shift-left 1 (- $i 1)))
(= (slice:rank $mask $i)
   (integer:bit-count (integer:and $mask (- (integer:shift-left 1 $i) 1))))
(= (slice:mark $mask $refs)
   (foldl-atom $refs $mask $seen $i (integer:or $seen (slice:bit $i))))

(= (slice:children $row)
   (case $row
     (((inference $seq $r $f $parents $reads $members) (cdr-atom $parents))
      ((assumption $seq $which) ())
      ((lam $body) (cons-atom $body ()))
      ($entry (if (== (get-metatype $entry) Expression)
        (if (== (car-atom $entry) app) (cdr-atom (cdr-atom $entry)) ())
        ())))))

; Visit the largest pending site. Every possible later user has
; already been visited, so the site cannot enter the queue again.
(= (slice:collect $table $pending $changes $mask $rows)
   (if (== $pending 0) (Slice $mask $rows)
     (let* (($i (integer:bit-length $pending))
            ((Entry $row $rest)
             (case $changes
               ((() (Entry (index-atom $table $i) ()))
                ($some
                 (let ((Edit $j $new) $more) (decons-atom $changes)
                    (if (== $i $j) (Entry $new $more)
                       (Entry (index-atom $table $i) $changes)))))))
            ($bit (slice:bit $i))
            ($todo (slice:mark (- $pending $bit) (slice:children $row))))
        (slice:collect $table $todo $rest (integer:or $mask $bit) (cons-atom $row $rows)))))

; Terms written directly in a sequent can refer back into the
; dictionary too. Only application fields and lambda bodies are edges.
(= (slice:term-refs $seen $term)
   (if (== (get-metatype $term) Expression)
      (foldl-atom (slice:children $term) $seen $s $x (slice:term-refs $s $x))
      (integer:or $seen (slice:bit $term))))
(= (slice:ports $seen $left $right)
   (slice:term-refs (slice:term-refs $seen $left) $right))
(= (slice:terms $seen (sequent $j $a $b $ctx))
   (foldl-atom (cdr-atom $ctx) (slice:ports $seen $a $b) $s $fact
     (case $fact
       (((binding $v $t) (slice:ports $s $v $t))
        ((hypothesis $family $mode $v $t) (slice:ports $s $v $t))))))

(= (slice:entry $mask $term)
   (case $term
     (((lam $body) (let $i (slice:port $mask $body) (quote (lam $i))))
      ($x (if (== (get-metatype $x) Expression)
        (if (== (car-atom $x) app)
            (let* (($fields (map-atom (cdr-atom (cdr-atom $x)) $i (slice:port $mask $i)))
                   ($tag (index-atom $x 1)))
               (cons-atom app (cons-atom $tag $fields)))
            $x)
        $x)))))
(= (slice:port $mask $x)
   (if (== (get-metatype $x) Expression) (slice:entry $mask $x)
       (slice:rank $mask $x)))

(= (slice:context $mask $x)
   (case $x
     (((hypothesis $family $j $a $b)
       (hypothesis $family $j (slice:port $mask $a) (slice:port $mask $b)))
      ((binding $a $b) (binding (slice:port $mask $a) (slice:port $mask $b))))))

(= (slice:remap $proof $terms $old)
   (let* (((sequent $j $args $out $ctx) (index-atom $old 1))
          ($hyps (map-atom (cdr-atom $ctx) $p (slice:context $terms $p)))
          ($seq (sequent $j (slice:port $terms $args) (slice:port $terms $out)
                    (cons-atom context $hyps))))
     (case $old
       (((inference $_ $id $fresh $refs $reads $members)
         (let $ps (map-atom (cdr-atom $refs) $r (slice:rank $proof $r))
           (inference $seq $id $fresh (cons-atom parents $ps) $reads $members)))
        ((assumption $_ $which) (assumption $seq $which))))))

(= (slice:pack $table (Focus $i $edits))
   (let* (((Slice $mask $rows) (slice:collect $table (slice:bit $i) $edits 0 ()))
          ($used (foldl-atom $rows 0 $s $r (slice:terms $s (index-atom $r 1))))
          ((Slice $terms $cells) (slice:collect (car-atom $table) $used () 0 ()))
          ($dict (cons-atom terms (map-atom $cells $c (slice:entry $terms $c))))
          ($nodes (map-atom $rows $r (slice:remap $mask $terms $r))))
      (cons-atom derivation (cons-atom $dict $nodes))))

; The grouping is right-associated. Stop at a leaf even when the
; client is itself a pair or the reported result is a product.
(= (slice:tree $dict $flags $i)
   (let ($first $tail) (decons-atom $flags)
     (if (== $tail ()) (if $first $i Omit)
       (let* (((app "@tuple" $op $left $right) (index-atom $dict $i))
              ($next (slice:tree $dict $tail $right)))
          (if $first
            (if (== $next Omit) $left (quote (app "@tuple" $op $left $next)))
            $next)))))

(= (slice:field $dict $flags $i)
   (let* (((app "@tuple" $label $a $b) (index-atom $dict $i))
          ($name (index-atom $dict $label)))
     (if (or (== $name "Lam") (== $name "Pi"))
       (let* (((lam $body) (index-atom $dict $b))
              ($inner (slice:field $dict $flags $body)))
         (quote (app "@tuple" $label $a (lam $inner))))
       (slice:tree $dict $flags $i))))

; A frame is a one-hole proof context: only its final premise
; is a client observation. A BothClients step has two observations.
(= (slice:focus $rules $table $flags $i)
   (if (== (filter-atom $flags $b (not $b)) ()) (Focus $i ())
     (let* (($row (index-atom $table $i))
            ($name (index-atom $rules (index-atom $row 2)))
            ($ps (index-atom $row 4))
            ($child (index-atom $ps (- (size-atom $ps) 1))))
        (case $name
          ((BothClients
            (let ($first $tail) (decons-atom $flags)
              (if (== (filter-atom $tail $b $b) ()) (Focus (index-atom $ps 1) ())
                (let $path (slice:focus $rules $table $tail $child)
                  (if $first (slice:join $i $row (car-atom $table) $flags $path) $path)))))
           ($frame
             (if (or (== $frame ObserveParameter)
                     (or (== $frame ObserveBody) (== $frame ObserveOperation)))
               (slice:join $i $row (car-atom $table) $flags
                   (slice:focus $rules $table $flags $child))
               (Outside observation))))))))

(= (slice:join $i (inference (sequent $j $args $out $ctx) $rule $fresh $ps $r $m)
              $dict $flags (Focus $k $edits))
   (let* (((app "arguments" $env $src $cut) (index-atom $dict $args))
          ((app "arguments" $head $result) (index-atom $dict $out))
          ($x (slice:field $dict $flags $src))
          ($n (slice:tree $dict $flags $cut))
          ($f (slice:field $dict $flags $head))
          ($b (slice:field $dict $flags $result))
          ($in (quote (app "arguments" $env $x $n)))
          ($ans (quote (app "arguments" $f $b)))
          ($last (- (size-atom $ps) 1))
          ($new (map-atom (range-atom 0 (size-atom $ps)) $p
                  (if (== $p $last) $k (index-atom $ps $p))))
          ($row (quote (inference (sequent $j $in $ans $ctx) $rule $fresh $new $r $m))))
     (Focus $i (cons-atom (quote (Edit $i $row)) $edits))))
