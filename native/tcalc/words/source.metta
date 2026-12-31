; A compiled SyntaxGSLT parser supplies the tree. Local names and definitions
; become actual Transform abstractions. A call substitutes syntax, including
; assignment places. Its parameters are neither evaluated nor textual macros.

(= (words:error $why)
   (let $_ (system:write stderr (str:concat (repr $why) "\n")) (system:exit 1)))
(= (words:name $prefix $name) (str:string->symbol (str:concat $prefix $name)))
(= (words:bind $prefix $name $body)
   (let $f (words:name $prefix (str:concat $name ".")) ($f $body)))
(= (words:formal $names $body)
   (case $names
     ((() $body)
      ((cons $x $xs) (words:bind "v_" $x (words:formal $xs $body))))))
(= (words:expr $tree)
   (case $tree
     (((Var $x) (words:name "v_" $x))
      ((Number $n) $n)
      ((Size $a) (Size $a))
      ((Get $a $i) (Get $a (words:expr $i)))
      ((Shl $x $n) (Shl (words:expr $x) $n))
      ((Shr $x $n) (Shr (words:expr $x) $n))
      (($op $x $y) (let* (($l (words:expr $x)) ($r (words:expr $y))) ($op $l $r)))
      ($_ (words:error (BadValue $tree))))))
(= (words:command $tree)
   (case $tree
     (((Set $x $e) (Set (words:name "v_" $x) (words:expr $e)))
      ((Put $a $i $v) (Put $a (words:expr $i) (words:expr $v)))
      ((Call $name $args)
       (let* (($function (words:name "f_" $name)) ($actuals (map-atom $args $a (words:expr $a))))
         (cons-atom @apply (cons-atom $function $actuals))))
      ((Branch $c $t $f) (If (words:expr $c) (words:block $t) (words:block $f)))
      ((Paid $cost $body $pause) (Paid $cost (words:block $body) (words:block $pause)))
      ((Leave) (Leave))
      ((Return $v) (Return (words:expr $v)))
      ($_ (words:error (BadCommand $tree))))))
(= (words:list $commands)
   (case $commands
     ((() (Skip))
      ((cons (Local $x $e) $rest)
       (Local (words:expr $e) (words:bind "v_" $x (words:list $rest))))
      ((cons $head ()) (words:command $head))
      ((cons $head $tail) (Seq (words:command $head) (words:list $tail))))))
(= (words:block (Sequence $commands)) (words:list $commands))
(= (words:definitions $defs $body)
   (case $defs
     ((() $body)
      ((cons (Define $name $args $code) $tail)
       (if (== (size-atom (unique-atom $args)) (size-atom $args))
           (Define (words:formal $args (words:block $code))
                   (words:bind "f_" $name (words:definitions $tail $body)))
           (words:error (DuplicateParameter $name $args)))))))
(= (words:compile (Specification $regions $defs $code))
   (let* (($body (Kernel $regions (words:block $code)))
          ($source (Compile (words:definitions $defs $body))))
     (str:join "\n"
       ("(step unique)"
        "(transform specialize (take (Compile (Define $definition $scope))) (make (Compile (@apply $scope $definition))))"
        "(transform finish (take (Compile (Kernel $regions $body))) (make (Kernel $regions $body)))"
        (repr $source) ""))))
