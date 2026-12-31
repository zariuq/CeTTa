; Reading a text by the Transform program from gslt:compile-texts.
; Each command starts with the original grammar. The only input atoms
; are indexed Unicode scalars and the position just beyond them.
;
; The projected result contains all the trees, or the position where
; the lexer stopped. When there is no tree of a fully tokenized text,
; a second command collects expected terminals at partial parses.
; Both searches must finish. A stopped search cannot reject a text.
!(import! &self tcalc)
!(import! &self str)

(= (tcalc:numbers $first $n)
   (if (< $n 2)
       (if (== $n 0) () ($first))
       (let* (($odd (% $n 2)) ($half (/ (- $n $odd) 2)) ($some (tcalc:numbers $first $half))
              ($more (map-atom $some $number (+ $number $half))) ($all (union-atom $some $more)))
         (if (== $odd 0) $all (let* (($last (- (+ $first $n) 1)) ($one ($last))) (union-atom $all $one))))))
(= (tcalc:letters $text)
   (let* (($chars (str:python-codepoints $text)) ($count (size-atom $chars)) ($places (tcalc:numbers 0 $count))
          ($row (map-atom $places $i (let* (($c (index-atom $chars $i)) ($next (+ 1 $i))) (letter $i $c $next)))))
     (cons-atom (finish $count) $row)))
(= (tcalc:visible $session $atoms) (tcalc:observed $session visible $atoms))
(= (tcalc:observed $session $relation $atoms)
   (case (tcalc:command $session (observe $relation $atoms))
     ((($_ $row (explored (states $_1) (work $_2) (finished true) (cycle false)))
       (case (decons-atom $row)
         (((projection $rows) (Readback $rows)) ($_other (NoAnswer $row)))))
      (($_ (explored (states $_1) (work $_2) (finished false) $_3)) (NoAnswer incomplete))
      (($_ $_row (explored (states $_1) (work $_2) (finished false) $_3)) (NoAnswer incomplete))
      ((Error $_call $why) (NoAnswer $why))
      ($other (NoAnswer $other)))))
(= (tcalc:read-text $session $text $token)
   (let* (($decoder (str:utf8-new strict)) ($decoded (str:utf8-feed $decoder $text True)))
     (case $decoded
       (((Utf8DecodedV1 $_ $_d)
         (let $input (tcalc:letters $text)
           (case (tcalc:visible $session $input)
             (((Readback ()) (tcalc:explain $session $text $input))
              ((Readback ((visible (read-bad $at)))) (let $byte (tcalc:byte $text $at) (NoWord $byte)))
              ((Readback $rows)
               (let $trees (map-atom $rows $row (let (visible (read-tree $t)) $row (tcalc:tree $t $text $token)))
                 (if (== (size-atom $trees) 1) (let $tree (index-atom $trees 0) (Tree $tree)) (Trees $trees))))
              ($other $other)))))
        (($_tag $_request (StrMalformedUtf8V1 $at)) (NoText $at))
        ($other (NoAnswer $other))))))

; The words by themselves, before the question which trees use them:
;   (Words ((Word SPELLING FIRST END) (Token NAME FIRST END) ...))
; The scanner leaves one edge for each word, from the end of the word
; before it, and one for the end of the text. Byte intervals are
; half-open in the original UTF-8 text. NoText and NoWord report the
; first invalid byte. An unfinished derivation is a NoAnswer.
(= (tcalc:read-words $session $text)
   (let* (($decoder (str:utf8-new strict)) ($decoded (str:utf8-feed $decoder $text True)))
     (case $decoded
       (((Utf8DecodedV1 $_ $_d)
         (let $input (tcalc:letters $text)
           (case (tcalc:observed $session edge $input)
             (((Readback $edges)
               (let $words (filter-atom $edges $edge (let (edge $_from $_start $kind $_stop) $edge (not (== $kind (end)))))
                 (if (== (size-atom $words) (size-atom $edges))
                     (tcalc:no-word $session $text $input)
                     (let* (($bytes (tcalc:byte-places $text)) ($sorted (sort-atom $words))
                            ($spans (map-atom $sorted $edge (tcalc:word-span $edge $bytes))))
                       (Words $spans)))))
              ($other $other)))))
        (($_tag $_request (StrMalformedUtf8V1 $at)) (NoText $at))
        ($other (NoAnswer $other))))))
(= (tcalc:no-word $session $text $input)
   (case (tcalc:visible $session $input)
     (((Readback ((visible (read-bad $at)))) (let $byte (tcalc:byte $text $at) (NoWord $byte)))
      ((Readback $_) (NoAnswer missing-diagnostic))
      ($other $other))))
; The place in bytes of the end of the text and of each character before it, the last one first
(= (tcalc:byte-places $text)
   (let* (($list (str:codepoints $text)) ($characters (union-atom () $list)))
     (foldl-atom $characters (0) $places $c
       (let* (($last (car-atom $places)) ($size (str:byte-length $c)) ($next (+ $last $size))) (cons-atom $next $places)))))
(= (tcalc:word-span (edge $_from $start $kind $stop) $bytes)
   (let* (($count (- (size-atom $bytes) 1)) ($from (- $count $start)) ($to (- $count $stop))
          ($first (index-atom $bytes $from)) ($end (index-atom $bytes $to)))
     (case $kind
       (((word $word) (Word $word $first $end))
        ((token $name) (Token $name $first $end))))))
(= (tcalc:byte $text $n) (let $before (str:codepoint-slice $text 0 $n) (str:byte-length $before)))
(= (tcalc:tree $item $text $token)
   (case $item
     (((token-span $kind $start $end)
       (let $word (str:codepoint-slice $text $start $end) ($token $kind $word)))
      ((empty-list) ())
      ((list-item $head $tail)
       (let* (($one (tcalc:tree $head $text $token)) ($more (tcalc:tree $tail $text $token)))
         (cons-atom $one $more)))
      ($node
       (let* (((tree-node $rest) (decons-atom $node)) (($label $children) (decons-atom $rest))
              ($name (str:string->symbol $label)) ($all (map-atom $children $part (tcalc:tree $part $text $token))))
         (cons-atom $name $all))))))
(= (tcalc:expected (word $name)) (Word $name))
(= (tcalc:expected (token $kind)) (Token $kind))
(= (tcalc:expected (end)) End)
(= (tcalc:farther ($best $words) (visible (read-at $place $kind)))
   (if (< $place $best) ($best $words)
       (let* (($word (tcalc:expected $kind)) ($less (if (== $place $best) $words ()))
              ($all (cons-atom $word $less)))
         ($place $all))))
(= (tcalc:explain $session $text $input)
   (let $asked (cons-atom (diagnose) $input)
     (case (tcalc:visible $session $asked)
       (((Readback $rows)
         (let ($at $words) (foldl-atom $rows (-1 ()) $best $row (tcalc:farther $best $row))
           (if (< $at 0) (NoAnswer missing-diagnostic)
               (let $byte (tcalc:byte $text $at) (NoTree $byte $words)))))
        ($other $other)))))
