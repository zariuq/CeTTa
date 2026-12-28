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
(: assertEqualToResultMsg (-> Atom Atom Atom (->)))
(: assertAlphaEqual (-> Atom Atom (->)))
(: assertAlphaEqualMsg (-> Atom Atom Atom (->)))
(: assertAlphaEqualToResult (-> Atom Atom (->)))
(: assertAlphaEqualToResultMsg (-> Atom Atom Atom (->)))
(: assertIncludes (-> Atom Expression (->)))
(: assert (-> Atom (->)))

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
(: noreduce-eq (-> Atom Atom Bool))
(: size-atom (-> Expression Number))
(: index-atom (-> Expression Number Atom))
(: max-atom (-> %Undefined% Number))
(: min-atom (-> %Undefined% Number))
(: unique-atom (-> Expression Atom))
(: union-atom (-> Expression Expression Atom))
(: intersection-atom (-> Expression Expression Atom))
(: subtraction-atom (-> Expression Expression Atom))
(: unique (-> Atom %Undefined%))
(: union (-> Atom Atom %Undefined%))
(: intersection (-> Atom Atom %Undefined%))
(: subtraction (-> Atom Atom %Undefined%))
(: filter-atom (-> Expression Variable Atom Expression))
(: foldl-atom (-> Expression Atom Variable Variable Atom %Undefined%))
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
(: get-doc (-> SpaceType Atom %Undefined%))
(: help! (-> Atom (->)))
(: help! (-> (->)))
(: for-each-in-atom (-> Expression Atom (->)))

; The descriptions of the library are atoms, too.
(@doc $name $description)
(@doc $name $description $inputs $result)

; The functions that are not written in HE there.
(grounded! + - * / % < > <= >= == =alpha and or not xor superpose sealed get-metatype get-type get-type-space if-equal
   match get-atoms add-atom remove-atom new-space get-state change-state! bind! import! trace! format-args println!
   size-atom index-atom max-atom min-atom unique-atom union-atom intersection-atom subtraction-atom capture sort-strings
   pow-math sqrt-math abs-math log-math _assert-results-are-equal)

; What HE has besides, or has for other inputs, too: a call that nothing here describes has no meaning.
(unstated! superpose collapse match case sealed get-atoms add-atom remove-atom new-space new-state get-state
   change-state! bind! import! trace! format-args assertEqualMsg assertEqualToResultMsg assertAlphaEqual
   assertAlphaEqualMsg assertAlphaEqualToResult assertAlphaEqualToResultMsg assertIncludes assert get-type-space /
   is-function noreduce-eq size-atom index-atom max-atom min-atom unique-atom union-atom intersection-atom
   subtraction-atom unique union intersection subtraction filter-atom foldl-atom capture add-atoms add-reducts
   sort-strings pow-math sqrt-math abs-math log-math get-doc help! for-each-in-atom)
; Functions without a type, which nothing here describes.
(= (first-from-pair $pair)
   (function (unify $pair ($a $b) (return $a)
                    (return (Error (first-from-pair $pair) "incorrect pair format")))))

(untyped! match-types match-type-or type-cast pragma! include mod-space! print-mods! register-module!
   git-module! print-alternatives! trunc-math ceil-math floor-math round-math sin-math asin-math cos-math acos-math
   tan-math atan-math isnan-math isinf-math get-doc-single-atom get-doc-function undefined-doc-function-type
   get-doc-params get-doc-atom help-internal! help-space! help-param! call-native)
