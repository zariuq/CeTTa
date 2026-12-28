; The library of HE: the types of its functions, and the functions that are written in HE, as HE's own library has them.

; The operations that the library is written with.
(operations! eval evalc chain unify function cons-atom decons-atom metta context-space collapse-bind superpose-bind
   call-native)
(: eval (-> Atom Atom))
(: evalc (-> Atom SpaceType Atom))
(: chain (-> Atom Variable Atom %Undefined%))
(: unify (-> Atom Atom Atom Atom %Undefined%))
(: function (-> Atom Atom))
(: return (-> $t $t))
(: cons-atom (-> Atom Expression Atom))
(: decons-atom (-> Expression Atom))
(: metta (-> Atom Type SpaceType Atom))
(: context-space (-> SpaceType))

; Errors.
(: ErrorType Type)
(: SpaceType Type)
(: Error (-> Atom Atom ErrorType))
(: BadType (-> Type Type ErrorDescription))
(: BadArgType (-> Number Type Type ErrorDescription))
(: IncorrectNumberOfArguments ErrorDescription)

; Numbers and truth.
(: + (-> Number Number Number))
(: - (-> Number Number Number))
(: * (-> Number Number Number))
(: % (-> Number Number Number))
(: < (-> Number Number Bool))
(: > (-> Number Number Bool))
(: <= (-> Number Number Bool))
(: >= (-> Number Number Bool))
(: == (-> $t $t Bool))
(: and (-> Bool Bool Bool))
(= (and True True) True)
(= (and True False) False)
(= (and False True) False)
(= (and False False) False)
(: or (-> Bool Bool Bool))
(= (or True True) True)
(= (or True False) True)
(= (or False True) True)
(= (or False False) False)
(: not (-> Bool Bool))
(= (not True) False)
(= (not False) True)

; Evaluation.
(: = (-> $t $t %Undefined%))
(: id (-> $t $t))
(= (id $x) $x)
(: noeval (-> Atom Atom))
(= (noeval $x) $x)
(: quote (-> Atom Atom))
(= (quote $atom) NotReducible)
(: unquote (-> %Undefined% %Undefined%))
(= (unquote (quote $atom)) $atom)
(= (nop) ())
(= (nop $x) ())
(= (empty) Empty)
(: superpose (-> Expression %Undefined%))
(: collapse (-> Atom Atom))
(: atom-subst (-> Atom Variable Atom Atom))
(= (atom-subst $atom $var $templ)
  (function (chain (eval (noeval $atom)) $var (return $templ))))
(: sealed (-> Expression Atom Atom))
(: get-metatype (-> Atom Atom))

; Choices.
(: if-equal (-> Atom Atom Atom Atom %Undefined%))
(: if (-> Bool Atom Atom $t))
(= (if True $then $else) $then)
(= (if False $then $else) $else)
(: if-decons-expr (-> Expression Variable Variable Atom Atom %Undefined%))
(= (if-decons-expr $atom $head $tail $then $else)
  (function (eval (if-equal $atom ()
    (return $else)
    (chain (decons-atom $atom) $list
      (unify $list ($head $tail) (return $then) (return $else)))))))
(: if-error (-> Atom Atom Atom %Undefined%))
(= (if-error $atom $then $else)
  (function (chain (eval (get-metatype $atom)) $meta
    (eval (if-equal $meta Expression
      (eval (if-equal $atom ()
        (return $else)
        (chain (decons-atom $atom) $list
          (unify $list ($head $tail)
            (eval (if-equal $head Error (return $then) (return $else)))
            (return $else)))))
      (return $else))))))
(: return-on-error (-> Atom Atom %Undefined%))
(= (return-on-error $atom $then)
  (function (eval (if-equal $atom Empty (return (return Empty))
    (eval (if-error $atom (return (return $atom))
      (return $then)))))))
(: switch (-> %Undefined% Expression %Undefined%))
(= (switch $atom $cases)
   (id (switch-minimal $atom $cases)))
(: switch-minimal (-> Atom Expression Atom))
(= (switch-minimal $atom $cases)
  (function (chain (decons-atom $cases) $list
    (chain (eval (switch-internal $atom $list)) $res
      (chain (eval (if-equal $res NotReducible Empty $res)) $x (return $x))))))
(: switch-internal (-> Atom Expression Atom))
(= (switch-internal $atom (($pattern $template) $tail))
  (function (unify $atom $pattern
    (return $template)
    (chain (eval (switch-minimal $atom $tail)) $ret (return $ret)))))
(: case (-> Atom Expression %Undefined%))

; Variables.
(: let (-> Atom %Undefined% Atom %Undefined%))
(= (let $pattern $atom $template)
  (unify $atom $pattern $template Empty))
(: let* (-> Expression Atom %Undefined%))
(= (let* $pairs $template)
  (chain (decons-atom $pairs) $ht
    (unify ($head $tail) $ht
      (unify ($pattern $atom) $head
        (let $pattern $atom (let* $tail $template))
        (Error (let* $pairs $template) "List of (<pattern> <atom>) pairs is expected as a second argument"))
      $template)))

; Lists.
(: car-atom (-> Expression %Undefined%))
(= (car-atom $atom)
  (chain (decons-atom $atom) $ht (unify ($head $_) $ht
    $head
    (Error (car-atom $atom) "car-atom expects a non-empty expression as an argument"))))
(: cdr-atom (-> Expression Expression))
(= (cdr-atom $atom)
  (chain (decons-atom $atom) $ht (unify ($_ $tail) $ht
    $tail
    (Error (cdr-atom $atom) "cdr-atom expects a non-empty expression as an argument"))))
(: map-atom (-> Expression Variable Atom Expression))
(= (map-atom $list $var $map)
  (function (chain (decons-atom $list) $ht
    (unify ($head $tail) $ht
      (chain (eval (sealed ($var) $map)) $sealedmap
        (chain (eval (map-atom $tail $var $sealedmap)) $tail-mapped
          (chain (eval (atom-subst $head $var $sealedmap)) $map-expr
            (chain $map-expr $head-mapped
              (chain (cons-atom $head-mapped $tail-mapped) $res (return $res))))))
      (return ())))))

(: filter-atom (-> Expression Variable Atom Expression))
(= (filter-atom $list $var $filter)
  (function (chain (decons-atom $list) $ht
    (unify ($head $tail) $ht
      (chain (eval (sealed ($var) $filter)) $sealedfilter
        (chain (eval (filter-atom $tail $var $sealedfilter)) $rest
          (chain (eval (atom-subst $head $var $sealedfilter)) $test
            (chain $test $keep
              (eval (if $keep
                (chain (cons-atom $head $rest) $result (return $result))
                (return $rest)))))))
      (return ())))))
(: foldl-atom (-> Expression Atom Variable Variable Atom %Undefined%))
(= (foldl-atom $list $init $a $b $op)
  (function (chain (context-space) $space
    (eval (_minimal-foldl-atom $list $init $a $b $op $space)))))
(: _minimal-foldl-atom (-> Expression Atom Variable Variable Atom SpaceType %Undefined%))

; Spaces and output.
(: match (-> SpaceType Atom Atom %Undefined%))
(: get-atoms (-> SpaceType Atom))
(: add-atom (-> SpaceType Atom (->)))
(: println! (-> %Undefined% (->)))

(: remove-atom (-> SpaceType Atom (->)))
(: new-space (-> SpaceType))
(: add-reduct (-> SpaceType %Undefined% (->)))
(= (add-reduct $dst $atom) (add-atom $dst $atom))
(: new-state (-> $t (StateMonad $t)))
(: get-state (-> (StateMonad $t) $t))
(: change-state! (-> (StateMonad $t) $t (StateMonad $t)))
(: bind! (-> Symbol %Undefined% (->)))
(: import! (-> Atom Atom (->)))
(: trace! (-> %Undefined% Atom %Undefined%))
(: format-args (-> String Expression String))

; Assertions.
(: _assert-results-are-equal (-> Atom Atom Atom (->)))
(: _assert-results-are-equal-msg (-> Atom Atom Atom Atom (->)))
(: _assert-results-are-alpha-equal (-> Atom Atom Atom (->)))
(: _assert-results-are-alpha-equal-msg (-> Atom Atom Atom Atom (->)))
(: assertEqual (-> Atom Atom (->)))
(= (assertEqual $actual $expected)
   (chain (context-space) $space
     (chain (metta (collapse $actual) %Undefined% $space) $actual-results
       (chain (metta (collapse $expected) %Undefined% $space) $expected-results
         (_assert-results-are-equal $actual-results $expected-results (assertEqual $actual $expected))))))
(: assertEqualToResult (-> Atom Atom (->)))
(= (assertEqualToResult $actual $expected-results)
   (chain (context-space) $space
     (chain (metta (collapse $actual) %Undefined% $space) $actual-results
       (_assert-results-are-equal $actual-results $expected-results (assertEqualToResult $actual $expected-results)))))
(: assertEqualMsg (-> Atom Atom Atom (->)))
(= (assertEqualMsg $a $b $msg)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (chain (metta (collapse $b) %Undefined% $s) $ys
         (_assert-results-are-equal-msg $xs $ys (assertEqualMsg $a $b) $msg)))))
(: assertEqualToResultMsg (-> Atom Atom Atom (->)))
(= (assertEqualToResultMsg $a $ys $msg)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (_assert-results-are-equal-msg $xs $ys (assertEqualToResultMsg $a $ys) $msg))))
(: assertAlphaEqual (-> Atom Atom (->)))
(= (assertAlphaEqual $a $b)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (chain (metta (collapse $b) %Undefined% $s) $ys
         (_assert-results-are-alpha-equal $xs $ys (assertAlphaEqual $a $b))))))
(: assertAlphaEqualMsg (-> Atom Atom Atom (->)))
(= (assertAlphaEqualMsg $a $b $msg)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (chain (metta (collapse $b) %Undefined% $s) $ys
         (_assert-results-are-alpha-equal-msg $xs $ys (assertAlphaEqualMsg $a $b) $msg)))))
(: assertAlphaEqualToResult (-> Atom Atom (->)))
(= (assertAlphaEqualToResult $a $ys)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (_assert-results-are-alpha-equal $xs $ys (assertAlphaEqualToResult $a $ys)))))
(: assertAlphaEqualToResultMsg (-> Atom Atom Atom (->)))
(= (assertAlphaEqualToResultMsg $a $ys $msg)
   (chain (context-space) $s
     (chain (metta (collapse $a) %Undefined% $s) $xs
       (_assert-results-are-alpha-equal-msg $xs $ys (assertAlphaEqualToResultMsg $a $ys) $msg))))
(: assertIncludes (-> Atom Expression (->)))
(= (assertIncludes $atom $content)
   (let $actual (collapse $atom)
     (let $diff (subtraction-atom $content $actual)
       (if (== $diff ()) ()
           (Error (assertIncludes $atom $content) (assertIncludes error: $diff not included in result: $actual))))))
(: assert (-> Atom (->)))
(= (assert $a)
   (chain (context-space) $s
     (chain (metta $a %Undefined% $s) $v
       (unify $v True () (Error (assert $a) ($a not True))))))

; Types of the other functions.
(: get-type (-> Atom %Undefined%))
(: get-type-space (-> SpaceType Atom Atom))
(: =alpha (-> Atom Atom Bool))
(: / (-> Number Number Number))
(: xor (-> Bool Bool Bool))
(= (xor True True) False)
(= (xor True False) True)
(= (xor False True) True)
(= (xor False False) False)
(: is-function (-> Type Bool))
(= (is-function $type)
   (if (== (get-metatype $type) Expression)
       (if-decons-expr $type $h $t (unify $h -> True False) False)
       False))
(: noreduce-eq (-> Atom Atom Bool))
(= (noreduce-eq $a $b) (== (quote $a) (quote $b)))
(: size-atom (-> Expression Number))
(: index-atom (-> Expression Number Atom))
(: max-atom (-> %Undefined% Number))
(: min-atom (-> %Undefined% Number))
(: unique-atom (-> Expression Atom))
(: union-atom (-> Expression Expression Atom))
(: intersection-atom (-> Expression Expression Atom))
(: subtraction-atom (-> Expression Expression Atom))
(: unique (-> Atom %Undefined%))
(= (unique $arg) (let $xs (collapse $arg) (let $u (unique-atom $xs) (superpose $u))))
(: union (-> Atom Atom %Undefined%))
(= (union $a $b) (let $xs (collapse $a) (let $ys (collapse $b)
   (let $u (union-atom $xs $ys) (superpose $u)))))
(: intersection (-> Atom Atom %Undefined%))
(= (intersection $a $b) (let $xs (collapse $a) (let $ys (collapse $b)
   (let $u (intersection-atom $xs $ys) (superpose $u)))))
(: subtraction (-> Atom Atom %Undefined%))
(= (subtraction $a $b) (let $xs (collapse $a) (let $ys (collapse $b)
   (let $u (subtraction-atom $xs $ys) (superpose $u)))))
(: capture (-> Atom Atom))
(: collapse-bind (-> Atom Expression))
(: superpose-bind (-> Expression Atom))
(: add-atoms (-> SpaceType Expression (->)))
(: add-reducts (-> SpaceType %Undefined% (->)))
(: sort-strings (-> Expression Expression))
(: pow-math (-> Number Number Number))
(: sqrt-math (-> Number Number))
(: abs-math (-> Number Number))
(: log-math (-> Number Number Number))
(: for-each-in-atom (-> Expression Atom (->)))
(= (for-each-in-atom $xs $f)
   (if-decons-expr $xs $head $tail
       (let $_ ($f $head) (for-each-in-atom $tail $f))
       ()))

; Documentation is ordinary data in the requested space. A function
; without a declaration still has one field for each documented input.
(: get-doc (-> SpaceType Atom %Undefined%))
(= (get-doc $space $atom)
   (if (== (get-metatype $atom) Expression)
       (get-doc-atom $space $atom)
       (get-doc-single-atom $space $atom)))
(: get-doc-single-atom (-> SpaceType Atom %Undefined%))
(= (get-doc-single-atom $space $atom)
   (let $t (get-type-space $space $atom)
     (if (is-function $t)
         (get-doc-function $space $atom $t)
         (get-doc-atom $space $atom))))
(: get-doc-atom (-> SpaceType Atom %Undefined%))
(= (get-doc-atom $space $atom)
   (case (match $space (@doc $atom $desc) $desc)
     ((Empty (get-doc-function $space $atom %Undefined%))
      ($d (let $t (get-type-space $space $atom)
           (@doc-formal (@item $atom) (@kind atom) (@type $t) $d))))))
(: get-doc-function (-> SpaceType Atom Type %Undefined%))
(= (get-doc-function $space $name $type)
   (match $space (@doc $name $desc (@params $params) $ret)
     (let $types (if (== $type %Undefined%)
                     (undefined-doc-function-type $params) (cdr-atom $type))
       (let ($args $result) (get-doc-params $params $ret $types)
         (@doc-formal (@item $name) (@kind function) (@type $type) $desc (@params $args) $result)))))
(: undefined-doc-function-type (-> Expression Type))
(= (undefined-doc-function-type $params)
   (if-decons-expr $params $head $tail
       (let $ts (undefined-doc-function-type $tail) (cons-atom %Undefined% $ts))
       (%Undefined%)))
(: get-doc-params (-> Expression Atom Expression (Expression Atom)))
(= (get-doc-params $params $ret $types)
   (let $t (car-atom $types)
     (if-decons-expr $params $param $tail
       (let (@param $text) $param
         (let $ts (cdr-atom $types)
           (let ($args $result) (get-doc-params $tail $ret $ts)
             (let $all (cons-atom (@param (@type $t) (@desc $text)) $args)
               ($all $result)))))
       (let (@return $text) $ret
         (() (@return (@type $t) (@desc $text)))))))
(: help-param! (-> Atom (->)))
(= (help-param! $param)
   (let (@param (@type $t) (@desc $desc)) $param
     (case (match &prelude (parameter-format $fmt) $fmt)
       ((Empty (println! (format-args "  {} {}" ((type $t) $desc))))
        ($fmt (println! (format-args $fmt ($t $desc))))))))
(: help! (-> Atom (->)))
(: help! (-> (->)))
(= (help!) (help! corelib))
(= (help! $atom)
   (case (get-doc &self $atom)
     (((@doc-formal (@item $item) (@kind function) (@type $type) (@desc $d)
                    (@params $ps) (@return (@type $rt) (@desc $rd)))
       (let () (println! (format-args "Function {}: {} {}" ($item $type $d)))
         (let () (println! "Parameters:")
           (let () (for-each-in-atom $ps help-param!)
             (println! (format-args "Return: (type {}) {}" ($rt $rd)))))))
      ((@doc-formal (@item $item) (@kind atom) (@type $type) (@desc $d))
       (println! (format-args "Atom {}: {} {}" ($item $type $d))))
      (Empty (println! (format-args "No documentation found for {}" ($atom))))
      ($other (Error $other "Cannot match @doc-formal structure")))))

; The functions that are not written in HE there.
(grounded! + - * / % < > <= >= == =alpha and or not xor superpose sealed get-metatype get-type get-type-space if-equal
   match get-atoms add-atom remove-atom new-space get-state change-state! bind! import! trace! format-args println!
   size-atom index-atom max-atom min-atom unique-atom union-atom intersection-atom subtraction-atom capture sort-strings _minimal-foldl-atom
   pow-math sqrt-math abs-math log-math pragma! _assert-results-are-equal _assert-results-are-equal-msg
   _assert-results-are-alpha-equal _assert-results-are-alpha-equal-msg)

; What HE has besides, or has for other inputs, too: a call that nothing here describes has no meaning.
(unstated! superpose collapse match case sealed get-atoms add-atom remove-atom new-space new-state get-state
   change-state! bind! import! trace! format-args pragma! get-type-space /
   size-atom index-atom max-atom min-atom unique-atom union-atom intersection-atom
   subtraction-atom _minimal-foldl-atom capture add-atoms add-reducts
   sort-strings pow-math sqrt-math abs-math log-math)
; Functions without a type, which nothing here describes.
(= (first-from-pair $pair)
   (function (unify $pair ($a $b) (return $a)
                    (return (Error (first-from-pair $pair) "incorrect pair format")))))

(untyped! match-types match-type-or type-cast include mod-space! print-mods! register-module!
   git-module! print-alternatives! trunc-math ceil-math floor-math round-math sin-math asin-math cos-math acos-math
   tan-math atan-math isnan-math isinf-math help-internal! help-space! call-native)
