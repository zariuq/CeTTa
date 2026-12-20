; One more membership observation. A visible child must survive, but
; it may split into several distinct children. Select a nonempty mask
; per child, in the canonical row order. No stage universe is enumerated.
!(import! &self relay_perspectives)

; Capped counts suffice for random access: a radix greater than the
; requested rank is indistinguishable from any larger radix.
(= (set:cap $n $limit) (if (< $n $limit) $n $limit))
(= (set:radix $count $limit)
   (set:cap (- (integer:shift-left 1 $count) 1) $limit))
(= (set:capacities $tables $limit)
   (if (== $tables ())
       (((set:cap 2 $limit)))
       (let* ((($rows $later) (decons-atom $tables))
              ($rest (set:capacities $later (integer:bit-length $limit)))
              ($below (car-atom $rest))
              ($counts (map-atom $rows $r
                    (foldl-atom $r 1 $ways $i
                       (set:cap (* $ways (set:radix (index-atom $below $i) $limit)) $limit)))))
          (cons-atom $counts $rest))))
(= (set:extension-count $view $limit)
   (if (not (set:nat $limit)) (Invalid limit)
     (if (set:shadow? $view)
       (let* (((Shadow $d $tables) $view)
              ($n (car-atom (car-atom (set:capacities $tables (+ 1 $limit))))))
         (if (> $n $limit) (MoreThan $limit) (Exact $n)))
       (Invalid shadow))))

; A table index is local to one view. Merge the lower rows first and
; remap each parent through its own children's new positions.
(= (set:stitch $parts)
   (if (foldl-atom $parts True $ok $xs (and $ok (== $xs ())))
       (Joined () (map-atom $parts $xs (0)))
     (let* (($tails (map-atom $parts $xs (if (== $xs ()) () (cdr-atom $xs))))
            ((Joined $below $maps) (set:stitch $tails))
            ($keys (map-atom (set:indices $parts) $i
               (let* (($part (index-atom $parts $i)) ($map (index-atom $maps $i)))
                 (if (== $part ()) ()
                   (map-atom (car-atom $part) $r
                     (ev:union () (map-atom $r $j (index-atom $map $j))))))))
            ($dict (foldl-atom $keys () $all $rows (ev:union $all $rows)))
            ($indices (map-atom $keys $rows
                         (map-atom $rows $r (set:pos $dict $r)))))
       (Joined (cons-atom $dict $below) $indices))))

(= (set:gather $parts)
   (if (== $parts ()) ((()))
     (if (== (size-atom $parts) 1) (cons-atom ((0)) (car-atom $parts))
       (let* (((Joined $below $maps) (set:stitch $parts))
              ($root (ev:union () (map-atom $maps $m (car-atom $m)))))
         (cons-atom (cons-atom $root ()) $below)))))

(= (set:selected $tables $caps $id $mask $bit $out)
   (if (== $mask 0) $out
     (let $next (if (== (% $mask 2) 0) $out
                    (cons-atom (set:unrank $tables $caps $id $bit) $out))
       (set:selected $tables $caps $id (// $mask 2) (+ 1 $bit) $next))))
(= (set:digits $tables $caps $row $rank $out)
   (if (== $row ()) $out
     (let* ((($id $rest) (decons-atom $row))
            ($m (index-atom (car-atom $caps) $id))
            ($base (set:radix $m (+ 1 $rank)))
            ($chosen (set:selected $tables $caps $id (+ 1 (% $rank $base)) 0 $out)))
       (set:digits $tables $caps $rest (// $rank $base) $chosen))))
(= (set:unrank $tables $caps $id $rank)
   (if (== $tables ())
       (if (== $rank 0) ((())) (((0))))
       (let* ((($rows $later) (decons-atom $tables))
              ($row (index-atom $rows $id)))
          (set:gather (set:digits $later (cdr-atom $caps) $row $rank ())))))

(= (set:extension $view $rank)
   (if (not (set:nat $rank)) (Invalid rank)
      (if (set:shadow? $view)
        (let* (((Shadow $d $tables) $view)
               ($caps (set:capacities $tables (+ 1 $rank)))
               ($size (car-atom (car-atom $caps))))
          (if (>= $rank $size)
              (Exhausted $size)
              (Shadow (+ $d 1) (set:unrank $tables $caps 0 $rank))))
        (Invalid shadow))))

; A partially consumed enumeration keeps only the view and next rank.
; There is no conclusion about which extension a future source will send.
(= (set:each-extension $view $rank)
   (case (set:extension $view $rank)
     (((Shadow $k $tables)
        (amb (Ranked $rank (Shadow $k $tables)) (set:each-extension $view (+ $rank 1))))
      ((Exhausted $size) (empty))
      ($bad $bad))))
(= (set:extensions $view) (search (set:each-extension $view 0)))
