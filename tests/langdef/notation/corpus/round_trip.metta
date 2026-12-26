; The notation of a page, there and back.
;
;   (corpus:page PATH LIBRARY TERMS)
;
; reads every theory that the page offers. TERMS random terms of each of its
; sorts are printed and read again, as texts and as trees, and so is every rule
; of the theory. For each theory one atom is printed,
;
;   (theory NAME (open N) (alike N) (terms N) (trees N) (rules N))
;
; with the number of pairs of operators that nothing orders, of operators that
; are written alike, of terms, of terms that needed the spelling as a tree, and
; of rules. What did not come back stands before it, one atom for each,
;
;   (wrong NAME text SORT TREE TEXT ANSWER)    the text reads as another term
;   (wrong NAME tree SORT TREE ANSWER)         the tree reads as another term
;   (wrong NAME unwritten SORT TREE ANSWER)    the term has no text
;   (wrong NAME rule RULE REASON DETAIL)       the rule has no text
;
; and (refused NAME REASON DETAIL) stands for a theory that is not read.
!(import! &self (library lang))

; ---- random terms ----
; A number leads to the next one, so that every run makes the same terms.
(= (corpus:next $number) (% (+ (* $number 1103515245) 12345) 2147483648))
(= (corpus:below $n $number) (% (floor-math (/ $number 65536)) $n))
(= (corpus:choose $list $number) (gslt:at $list (corpus:below (gslt:length $list) $number)))

; (corpus:source MAKERS NAMES SORTS): the constructors by the sort they make, names for variables, all sorts.
; Common names are written as they are. The others need care: words of the notation and texts that are no names.
(= (corpus:sources $items $ops $sorts)
   (let* (($constructors (concrete:constructors $items)) ($makers (gslt:str-map-build (corpus:makers $constructors)))
          ($words (gslt:dedup (concrete:all-words $ops LNil))) ($taken (corpus:without-arguments $constructors))
          ($common (LCons "a" (LCons "b" (LCons "x" (LCons "y" (LCons "x'" (LCons "é" LNil)))))))
          ($others (LCons "x" (LCons "y" (LCons "x!" (LCons "y?" (LCons "f x" (LCons "7up" (LCons "" LNil)))))))))
     (corpus:sources-of
       (corpus:source $makers (gslt:filter-out $common (gslt:append $taken $words)) $sorts)
       (corpus:source $makers (gslt:filter-out (gslt:append (corpus:some-names $words 4) $others) $taken) $sorts))))
(= (corpus:makers LNil) LNil)
(= (corpus:makers (LCons $constructor $constructors))
   (let* (((note:constructor $origin (grule $label $category $params $algebra $representation)) $constructor)
          ($sorts (concrete:param-sorts (concrete:scheme-variables $algebra) $params)))
     (LCons ((gslt:written (concrete:result-sort $category $algebra)) (corpus:maker $label $sorts)) (corpus:makers $constructors))))
(= (corpus:without-arguments LNil) LNil)
(= (corpus:without-arguments (LCons (note:constructor $origin (grule $label $category $params $algebra $representation)) $constructors))
   (let $rest (corpus:without-arguments $constructors) (if (== $params LNil) (LCons $label $rest) $rest)))
(= (corpus:some-names LNil $n) LNil)
(= (corpus:some-names (LCons $word $words) $n)
   (if (== $n 0) LNil
       (if (gslt:identifier $word) (LCons $word (corpus:some-names $words (- $n 1))) (corpus:some-names $words $n))))

; A term of a sort, at most DEPTH constructors deep: (corpus:made TERM NUMBER). SCOPE holds the sorts of the bound names.
(= (corpus:term $source $scope $sort $depth $number)
   (let (corpus:source $makers $names $sorts) $source
     (case $sort
       (((note:fun $domain $result)
         (let* (($n1 (corpus:next $number))
                ((corpus:made $body $n2) (corpus:term $source (LCons $domain $scope) $result $depth $n1)))
           (corpus:made (lambda (some (corpus:choose $names $n1)) $body) $n2)))
        ((note:many $domain2 $result2)
         (let* (($n3 (corpus:next $number)) ($k (corpus:below 4 $n3))
                ((corpus:made $bound $n4) (corpus:names $names $k (corpus:next $n3)))
                ((corpus:made $body2 $n5) (corpus:term $source (gslt:replicate $k $domain2 $scope) $result2 $depth $n4)))
           (corpus:made (mlambda $k $bound $body2) $n5)))
        ((coll $kind $element)
         (let* (($n6 (corpus:next $number)) ($each (gslt:replicate (corpus:below 4 $n6) $element LNil))
                ((corpus:made $elements $n7) (corpus:terms $source $scope $each $depth (corpus:next $n6))))
           (corpus:made (coll $kind $elements none) $n7)))
        (any
         (if (or (== $sorts LNil) (== $depth 0)) (corpus:made (fvar (corpus:choose $names $number)) (corpus:next $number))
             (let (note:code $one $code) (corpus:choose $sorts $number)
               (corpus:term $source $scope $one (- $depth 1) (corpus:next $number)))))
        ($base (corpus:made-by $source $scope $base (corpus:makers-of $makers $base) $depth (corpus:next $number)))))))
(= (corpus:makers-of $makers $sort) (gslt:append (gslt:str-map-get $makers (gslt:written $sort)) (gslt:str-map-get $makers "any")))
(= (corpus:made-by $source $scope $sort $makers $depth $number)
   (let $next (corpus:next $number)
     (if (or (== $makers LNil) (or (== $depth 0) (< (corpus:below 10 $number) 2)))
         (corpus:variable $source (corpus:bound $scope $sort 0) (corpus:below 10 $number) $next)
         (let* (((corpus:maker $label $sorts) (corpus:choose $makers $next))
                ($under (if (> (gslt:length $sorts) 3) (gslt:max 0 (- $depth 2)) (- $depth 1)))
                ((corpus:made $arguments $last) (corpus:terms $source $scope $sorts $under (corpus:next $next))))
           (corpus:made (apply $label $arguments) $last)))))
(= (corpus:variable (corpus:source $makers $names $sorts) $bound $dice $number)
   (corpus:made (if (or (== $bound LNil) (< $dice 3)) (fvar (corpus:choose $names $number)) (corpus:choose $bound $number)) (corpus:next $number)))
(= (corpus:bound LNil $sort $i) LNil)
(= (corpus:bound (LCons $one $scope) $sort $i)
   (let $rest (corpus:bound $scope $sort (+ $i 1)) (if (== (Key $one) (Key $sort)) (LCons (bvar $i) $rest) $rest)))
(= (corpus:names $names $k $number)
   (if (== $k 0) (corpus:made LNil $number)
       (let (corpus:made $more $last) (corpus:names $names (- $k 1) (corpus:next $number))
         (corpus:made (LCons (corpus:choose $names $number) $more) $last))))
(= (corpus:terms $source $scope LNil $depth $number) (corpus:made LNil $number))
(= (corpus:terms $source $scope (LCons $sort $sorts) $depth $number)
   (let* (((corpus:made $term $next) (corpus:term $source $scope $sort $depth $number))
          ((corpus:made $terms $last) (corpus:terms $source $scope $sorts $depth $next)))
     (corpus:made (LCons $term $terms) $last)))

; ---- a term there and back ----
; (corpus:count TERMS TREES) after the terms so far
(= (corpus:round $name $c $sort $term $common (corpus:count $terms $trees))
   (let $tree (gslt:show-at LNil $term)
     (case (concrete:write-term $c $sort $term)
       (((gslt:refused $why $detail)
         (let $_ (println! (wrong $name unwritten $sort $tree ($why $detail))) (corpus:count (+ $terms 1) $trees)))
        ($text
         (let* (($_1 (corpus:compare $name text $sort $tree $text $term (concrete:read-term $c $sort $text)))
                ($_2 (if (if $common (not (corpus:has-index $tree 9)) False)
                         (corpus:compare $name tree $sort $tree $tree $term (concrete:read-term $c $sort $tree)) ())))
           (corpus:count (+ $terms 1) (if (corpus:has $text "\"") (+ $trees 1) $trees))))))))
(= (corpus:compare $name $what $sort $tree $text $term $read)
   (if (== (Key (gslt:erase $read)) (Key (gslt:erase $term))) () (println! (wrong $name $what $sort $tree $text $read))))
; #1 in a tree stands for a name that another binder hides, and ^[0] binds no name. Only the format reads these.
(= (corpus:has-index $text $i)
   (if (< $i 0) (corpus:has $text "^[0]")
       (if (corpus:has $text (gslt:formatted "#{}" ($i))) True (corpus:has-index $text (- $i 1)))))
(= (corpus:has $text $part) (case (str:find $text $part) (((TextNotFound $x) False) ($found True))))
(= (corpus:sort $name $c $sources $sort $n $number $count)
   (if (== $n 0) (corpus:made $count $number)
       (let* (((corpus:sources-of $commonly $otherwise) $sources) ($common (== (% (floor-math (/ $n 4)) 2) 0))
              ((corpus:made $term $next) (corpus:term (if $common $commonly $otherwise) LNil $sort (% $n 4) $number))
              ($new (corpus:round $name $c $sort $term $common $count)))
         (corpus:sort $name $c $sources $sort (- $n 1) $next $new))))
(= (corpus:sorts $name $c $sources LNil $n $number $count) $count)
(= (corpus:sorts $name $c $sources (LCons (note:code $sort $code) $sorts) $n $number $count)
   (let (corpus:made $new $next) (corpus:sort $name $c $sources $sort $n $number $count)
     (corpus:sorts $name $c $sources $sorts $n $next $new)))

; ---- the rules ----
(= (corpus:rules $name $c $value LNil $n) $n)
(= (corpus:rules $name $c $value (LCons (item $origin $label $body) $items) $n)
   (let $done
        (case $body
          (((dequation (equation $rule $_1 $_2 $_3 $_4 $_5)) (corpus:rule $name $c $value $rule (item $origin $label $body)))
           ((drewrite (rewrite $rule2 $_6 $_7 $_8 $_9 $_10)) (corpus:rule $name $c $value $rule2 (item $origin $label $body)))
           ((dinference $rule3 $_11 $_12 $_13) (corpus:rule $name $c $value $rule3 (item $origin $label $body)))
           ($other 0)))
     (corpus:rules $name $c $value $items (+ $n $done))))
; A rule that is written has been read again.
(= (corpus:rule $name $c $value $rule $item)
   (case (written:write-item $c $value $item)
     (((Ok $text) 1)
      ((note:wrong $why $detail) (let $_ (println! (wrong $name rule $rule $why $detail)) 1)))))
(= (corpus:has-rules LNil) False)
(= (corpus:has-rules (LCons (item $origin $label $body) $items))
   (case $body
     (((dequation $equation) True) ((drewrite $rewrite) True) ((dinference $rule $context $premises $goal) True)
      ($other (corpus:has-rules $items)))))

; ---- the theories of a page ----
(= (corpus:open LNil $open $alike) (corpus:left $open $alike))
(= (corpus:open (LCons $conflict $more) $open $alike)
   (case $conflict
     (((note:undecided $p $q $text $one $two) (corpus:open $more (+ $open 1) $alike))
      ((note:ordered $p2 $q2) (corpus:open $more $open $alike))
      ($twins (corpus:open $more $open (+ $alike 1))))))
(= (corpus:theory $name $read $terms)
   (case $read
     (((gslt:theory-document $own-name $value $blocks) (corpus:read $own-name $value (concrete:conflicts $value) $terms))
      ((gslt:refused $why $detail) (println! (refused $name $why $detail))))))
(= (corpus:read $name $value $conflicts $terms)
   (case $conflicts
     (((note:conflicts $route $missing $list)
       (let* (((gvalue $items $exports $instances $binary $literals) $value)
              ((corpus:left $open $alike) (corpus:open $list 0 0))
              ((note:grammar $document $meanings $sorts $ops $trees $injections $missing2 $order $meet) (concrete:grammar $value False))
              ($c (concrete:notation $value True))
              ((corpus:count $count $as-trees)
               (corpus:sorts $name $c (corpus:sources $items $ops $sorts) $sorts $terms 20261223 (corpus:count 0 0)))
              ($_1 (concrete:close $c)) ($rules (corpus:all-rules $name $value $items)))
         (println! (theory $name (open $open) (alike $alike) (terms $count) (trees $as-trees) (rules $rules)))))
      ((gslt:refused $why $detail) (println! (refused $name $why $detail))))))
(= (corpus:all-rules $name $value $items)
   (if (corpus:has-rules $items)
       (let* (($c (written:notation $value LNil)) ($n (corpus:rules $name $c $value $items 0)) ($_ (concrete:close $c))) $n)
       0))
(= (corpus:page $path $library $terms)
   (case (gslt:read-theory-in $path "" $library)
     (((gslt:refused "a module with several theories and no entry: name the theory to read" $names)
       (corpus:named $path $library $terms $names))
      ((gslt:refused $why $detail) (println! (refused "" $why $detail)))
      ($read (corpus:theory "" $read $terms)))))
(= (corpus:named $path $library $terms LNil) ())
(= (corpus:named $path $library $terms (LCons $name $names))
   (let $_ (corpus:theory $name (gslt:read-theory-in $path $name $library) $terms) (corpus:named $path $library $terms $names)))
