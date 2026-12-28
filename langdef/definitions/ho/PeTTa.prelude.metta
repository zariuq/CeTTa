; The functions of PeTTa that can be written in PeTTa.
; `host!` calls the machine and is an error where it has no value, `tell!` has no meaning there; `or-else!` gives
; the results of its second part if the first one has none.

; Numbers and truth.
(= (+ $a $b) (host! + $a $b))
(= (- $a $b) (host! - $a $b))
(= (* $a $b) (host! * $a $b))
(= (/ $a $b) (host! / $a $b))
(= (% $a $b) (host! % $a $b))
(= (< $a $b) (host! < $a $b))
(= (> $a $b) (host! < $b $a))
(= (<= $a $b) (not (host! < $b $a)))
(= (>= $a $b) (not (host! < $a $b)))
(= (== $a $b) (host! == $a $b))
(= (!= $a $b) (not (host! == $a $b)))
(= (= $a $b) (unify! $a $b))
(= (is-var $a) (host! is-var $a))
(= (is-expr $a) (host! is-expr $a))
(= (is-ground $a) (host! is-ground $a))
(= (is-space $a) (tell! is-space $a))
(= (not) (halt!))
(= (not true) false)
(= (not false) true)
(= (and true true) true)
(= (and true false) false)
(= (and false true) false)
(= (and false false) false)
(= (or true true) true)
(= (or true false) true)
(= (or false true) true)
(= (or false false) false)
(= (get-metatype $a) (tell! get-metatype $a))

; Alternatives.
(= (superpose (cons $x $r)) $x)
(= (superpose (cons $x $r)) (superpose $r))
(= (empty) (superpose ()))

; Lists.
(= (cons $x $r) (host! cons $x $r))
(= (cons-atom $x $r) (cons $x $r))
(= (decons-atom (cons $x $r)) (quote ($x $r)))
(= (car-atom $l) (case $l (((cons $x $r) $x) ($o ()))))
(= (cdr-atom $l) (case $l (((cons $x $r) $r) ($o ()))))
(= (size-atom $l) (or-else! (size! $l) ()))
(= (length $l) (host! length $l))
(= (repr $n) (tell! repr $n))
(= (size! ()) 0)
(= (size! (cons $x $r)) (+ 1 (size! $r)))
(= (index-atom (cons $x $r) 0) $x)
(= (index-atom (cons $x $r) $i) (if (host! positive $i) (index-atom $r (- $i 1))))
(= (union-atom () $b) $b)
(= (union-atom (cons $x $r) $b) (cons $x (union-atom $r $b)))
(= (reverse $l) (reverse! $l ()))
(= (reverse! () $a) $a)
(= (reverse! (cons $x $r) $a) (reverse! $r (cons $x $a)))
(= (is-member $x $l) (or-else! (member! $x $l) false))
(= (member! $x (cons $x $r)) true)
(= (member! $x (cons $y $r)) (member! $x $r))
(= (unique-atom $l) (or-else! (unique! $l ()) ()))
(= (unique! () $s) ())
(= (unique! (cons $x $r) $s) (if (seen! $x $s) (unique! $r $s) (cons $x (unique! $r (cons $x $s)))))
(= (seen! $x ()) false)
(= (seen! $x (cons $y $r)) (if (== $x $y) true (seen! $x $r)))
(= (sort-atom $l) (or-else! (msort $l) ()))
(= (msort ()) ())
(= (msort (cons $x $r)) (insert! $x (msort $r)))
(= (insert! $x ()) (cons $x ()))
(= (insert! $x (cons $y $r)) (if (== (tell! order $y $x) less) (cons $y (insert! $x $r)) (cons $x (cons $y $r))))

; Spaces.  State cells and output are atoms in spaces, too.
(= (import! $space $file) (tell! import! $space $file))
(= (get-atoms $s) (match $s $a $a))
(= (get-state $c) (or-else! (match &cells (cell $c $v) $v) (halt!)))
(= (change-state! $c $v) (let $o (remove-atom &cells (cell $c $w)) (add-atom &cells (cell $c $v))))
(= (new-space!) (let $n (+ 1 (or-else! (match &cells (cell &spaces $v) $v) 0)) (let $o (change-state! &spaces $n) (host! space $n))))
(= (println! $a) (add-atom &out $a))
(= (test! $l $x)
   (let $a (case $l ((($b) $b) ($o $l)))
      (let $ok (=alpha $a $x) (let $w (add-atom &out (test! $a $x $ok)) (if $ok true (exit!))))))

; Forms that are functions, too: with fewer inputs they wait for the others.
(takes! let $a $e $b)
(takes! let* $b $e)
(takes! match $s $a $b)
(takes! add-atom $s $a)
(takes! remove-atom $s $a)
(takes! eval $e)
(takes! =alpha $a $b)
(takes! test $e $a)
(takes! new-space)

; What PeTTa has besides and the definition does not state.  A program that calls one of these has no derivation, nor
; has one in which `tell!` finds nothing.
(arity-free! sqrt log cos sin)
(unstated! tell! min max bind! @< @> =? @<= @>= xor implies exp first-from-pair second-from-pair
   alpha-unique-atom repra parse readln! assert mm2-exec atom_concat atom_chars copy_term term_hash foldl first last
   append sort member is-alpha-member exclude-item list_to_set maplist reduce get-mettatype decons py-call get-type concat sread #+ #- #* #div #// #mod #min #max #< #> #= #\\= set_hook
   intersection-atom subtraction-atom id pow-math sqrt-math abs-math log-math trunc-math ceil-math floor-math round-math
   sin-math cos-math tan-math asin-math random-int random-float acos-math atan-math isnan-math isinf-math min-atom
   max-atom foldl-atom map-atom filter-atom current-time format-time library exists_file import_prolog_function Predicate
   callPredicate assertaPredicate assertzPredicate retractPredicate add-translator-rule! remove-translator-rule! argv
   |-> and-then call catch chain cut foldall forall hyperpose once or-else prog1 progn sealed transaction
   translatePredicate with_mutex trace! alpha-unique union intersection subtraction)
