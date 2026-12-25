; The trees of a text by the parts that they share. A long text without an order
; of its operators has more trees than any memory holds, but they differ only in
; how a few parts are read. langdef:parser-parse-text-shared HANDLE TEXT NAMES
; COUNT answers (ParserSharedV1 PARSED PARTS MORE): PARSED is what
; langdef:parser-parse-text answers. A piece of the text that has several trees
; and a category whose name begins with one of NAMES is a part: a tree has its
; number in the place, and the member of PARTS with this number has its trees.
; There are at most COUNT trees of the text and of each part, and MORE tells
; whether others are left out.
!(import! &self ../bnf/grammars.metta)

(= (trees:parser $text $start $route)
   (let $syntax (words:syntax $text $start) (langdef:compile-parser $syntax $route)))
(= (trees:short $trees)
   (if (== $trees ()) ()
       (let* ((($tree $more) (decons-atom $trees)) ($first (words:tree $tree)) ($rest (trees:short $more)))
         (cons-atom $first $rest))))
(= (trees:answer $parsed)
   (case $parsed
     (((ParserAcceptedV1 $trees $span) (trees:short $trees))
      ((ParserRejectedV1 $scalar $byte $expected) (rejected-at $scalar))
      ($other $other))))
(= (trees:each-part $parts)
   (if (== $parts ()) ()
       (let* ((($part $more) (decons-atom $parts)) ($first (trees:short $part)) ($rest (trees:each-part $more)))
         (cons-atom $first $rest))))
(= (trees:shared $parser $text $names $count)
   (case (langdef:parser-parse-text-shared $parser $text $names $count)
     (((ParserSharedV1 $parsed $parts $more)
       (let* (($trees (trees:answer $parsed)) ($each (trees:each-part $parts))) ($trees $each $more)))
      ($other $other))))

; All trees written out: (trees:out PARTS TREE) has one for every choice of a tree in each part that stands in TREE.
(= (trees:out $parts $tree)
   (if (== (get-metatype $tree) Expression)
       (if (== $tree ()) (())
           (let* ((($first $more) (decons-atom $tree)) ($heads (trees:out $parts $first)) ($rests (trees:out $parts $more)))
             (trees:each-with $heads $rests)))
       (if (== (get-type $tree) Number) (let $trees (index-atom $parts (- $tree 1)) (trees:out-each $parts $trees)) ($tree))))
(= (trees:out-each $parts $trees)
   (if (== $trees ()) ()
       (let* ((($tree $more) (decons-atom $trees)) ($first (trees:out $parts $tree)) ($rest (trees:out-each $parts $more)))
         (union-atom $first $rest))))
(= (trees:each-with $heads $rests)
   (if (== $heads ()) ()
       (let* ((($head $more) (decons-atom $heads)) ($first (trees:before-each $head $rests)) ($others (trees:each-with $more $rests)))
         (union-atom $first $others))))
(= (trees:before-each $head $rests)
   (if (== $rests ()) ()
       (let* ((($rest $more) (decons-atom $rests)) ($first (cons-atom $head $rest)) ($others (trees:before-each $head $more)))
         (cons-atom $first $others))))
; How many parts and trees a text has, and whether those written out are the ones that the parser gives otherwise
(= (trees:compared $parser $text $names)
   (let* (($parsed (langdef:parser-parse-text $parser $text)) ($all (trees:answer $parsed))
          (($trees $parts $more) (trees:shared $parser $text $names 100)))
     (case $all
       (((rejected-at $scalar) ($trees $parts $more))
        ($_ (let* (($out (trees:out-each $parts $trees)) ($n (size-atom $all)) ($k (size-atom $parts))
                   ($missing (subtraction-atom $all $out)) ($others (subtraction-atom $out $all)))
              (if (if $more False (== ($missing $others) (() ()))) ($n trees $k parts) (missing $missing others $others more $more))))))))
; How many trees a text has, from the parts that stand in others last, and the most trees of one part
(= (trees:number $parts $k $known)
   (if (== $k 0) $known
       (let* (($trees (index-atom $parts (- $k 1))) ($n (trees:sum $trees $known)) ($more (cons-atom ($k $n) $known)) ($before (- $k 1)))
         (trees:number $parts $before $more))))
(= (trees:sum $trees $known)
   (if (== $trees ()) 0
       (let* ((($tree $more) (decons-atom $trees)) ($a (trees:product $tree $known)) ($b (trees:sum $more $known))) (+ $a $b))))
(= (trees:product $tree $known)
   (if (== (get-metatype $tree) Expression)
       (if (== $tree ()) 1
           (let* ((($first $more) (decons-atom $tree)) ($a (trees:product $first $known)) ($b (trees:product $more $known))) (* $a $b)))
       (if (== (get-type $tree) Number) (trees:known $tree $known) 1)))
; KNOWN has the parts from some number on, one after the other.
(= (trees:known $k $known) (let* ((($first $n) (car-atom $known)) (($_ $number) (index-atom $known (- $k $first)))) $number))
(= (trees:counted $parser $text $names)
   (let* ((($trees $parts $more) (trees:shared $parser $text $names 100)) ($k (size-atom $parts)) ($known (trees:number $parts $k ()))
          ($n (trees:sum $trees $known)))
     ($n trees $k parts more $more)))

; Five trees. What stands in a part has a larger number, and a part whose trees differ only in a part of it is one, too.
(= (trees:sums $sums $four $many)
   (let* (($_ (println! (four (trees:compared $sums $four ("E")) (trees:compared $sums $four ()) (trees:compared $sums $four ("Else" "F")))))
          ($_1 (println! (its-parts (trees:shared $sums $four ("E") 100))))
          ($_2 (println! (one-of-each (trees:shared $sums $four ("E") 1))))
          ($_3 (println! (one-of-all (trees:shared $sums $four () 1))))
          ($_4 (println! (none-asked-for (trees:shared $sums "1" ("E") 0) (trees:shared $sums $four ("E") 0))))
          ($_5 (println! (refused (trees:shared $sums "1+1+" ("E") 2) (trees:shared $sums $four (E) 2) (trees:shared $sums $four ("E") -1))))
          ; Thirty ones have 1002242216651368 trees.
          ($_6 (println! (thirty (trees:counted $sums $many ("E"))))))
     (langdef:close-parser $sums)))
!(let $sums (trees:parser "Sum . E ::= E \"+\" E ; One . E ::= \"1\" ;" "E" general)
   (trees:sums $sums "1+1+1+1" "1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1"))
; A part of the text that is empty
!(let $parser (trees:parser "Both . S ::= O O ; None . O ::= ; Some . O ::= \"a\" ;" "S" general)
   (println! (empty-pieces (trees:compared $parser "a" ("O")) (trees:compared $parser "a a" ("O")) (trees:compared $parser "" ("S" "O")))))
; Two ways to the same text at the top, and a part with two ways that stands in both of them
!(let $parser (trees:parser "Left . S ::= P ; Right . S ::= P ; Pair . P ::= Q Q ; A . Q ::= \"a\" ; B . Q ::= \"a\" ;" "S" general)
   (println! (twice (trees:shared $parser "a a" ("P" "Q") 9) (trees:compared $parser "a a" ("P" "Q")) (trees:compared $parser "a a" ("Q")))))
; A list is made as a whole; its members can be parts.
!(let $parser (trees:parser "Items . S ::= [I] ; One . I ::= \"a\" ; Two . I ::= \"a\" \"a\" ; Same . I ::= \"b\" ; Other . I ::= \"b\" ; separator I \"\" ;" "S" general)
   (println! (lists (trees:shared $parser "a a b" ("I" "[I]") 9) (trees:compared $parser "a a a b b" ("I" "[")))))
; A text that is read as itself has trees without end.
!(let $parser (trees:parser "Same . E ::= E ; One . E ::= \"1\" ;" "E" general)
   (println! (endless (trees:shared $parser "1" ("E") 1))))
; A grammar that is read in one way, by the parser made for it
!(let $parser (trees:parser "More . L ::= \"a\" L ; End . L ::= \".\" ;" "L" auto)
   (println! (one-way (trees:shared $parser "a a ." ("L") 1) (trees:shared $parser "a a ." ("L") 0) (trees:shared $parser "a a" ("L") 1))))
