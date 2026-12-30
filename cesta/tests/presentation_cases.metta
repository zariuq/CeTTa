; Compiler, syntax tree and object observations shared by the reader tests.
(= (front:tool $args)
   (let ($text $_err) (ct:run (cons-atom (ct:cesta) $args) 0) $text))

(= (front:read $std $source) (front:tool ("read" $std $source)))
(= (front:write $std $source) (front:tool ("write" $std $source)))

(= (front:object $cc $flags $source $out)
   (let $_compiled (ct:run (append (cons-atom $cc $flags) ("-c" $source "-o" $out)) 0)
     $out))

(= (front:child $dir $name)
   (let* (($path (fixture:path $dir $name)) ($_created (ct:mkdir $path))) $path))

(= (front:occurrences $text $part) (- (size-atom (str:split $part $text)) 1))

(= (front:exact $name $left $right)
   (ct:require (== $left $right) (Mismatch $name)))

(= (front:markers $name $text $fragments)
   (let $missing (filter-atom $fragments $fragment (not (ct:contains $text $fragment)))
     (ct:require (== $missing ()) (Missing $name $missing))))

(= (front:both-syntax $file $std $code)
   (map-atom ("gcc" "clang") $cc (ct:run ($cc $std "-fsyntax-only" $file) $code)))
