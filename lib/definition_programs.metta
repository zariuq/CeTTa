; Small programs generated from the forms of a language.
;
;   (programs:text FORMS SEED DEPTH)     the text of one program
;
; FORMS is a list of (form SORT SHAPE), SHAPE a list whose strings are text and whose other items are holes:
;   SORT                   a text of that sort
;   (binds NAME HOLE)      a text for HOLE in which the variable NAME may occur
;   variable               a variable bound at the place, or the text of the sort "constant" where none is
; Below the depth only the shapes of (small SORT SHAPE) are chosen, where the sort has some.  A program is a text of the
; sort program.  The same seed and depth give the same program.
!(import! &self (library str))

(= (programs:next $seed) (% (* $seed 48271) 2147483647))
(= (programs:text $forms $seed $depth)
   (let ($text $seed1) (programs:sort $forms program $depth () (programs:next (programs:next (+ 1 $seed)))) $text))

(= (programs:shapes $forms $kind $sort)
   (if (== $forms ()) ()
       (let ($form $rest) (decons-atom $forms)
         (case $form
           ((($kind $sort $shape) (cons-atom $shape (programs:shapes $rest $kind $sort)))
            ($other (programs:shapes $rest $kind $sort)))))))
(= (programs:sort $forms $sort $depth $scope $seed)
   (let* (($small (programs:shapes $forms small $sort))
          ($shapes (if (or (> $depth 0) (== $small ())) (union-atom $small (programs:shapes $forms form $sort)) $small))
          ($count (size-atom $shapes))
          ($seed1 (programs:next $seed))
          ($shape (index-atom $shapes (% $seed1 $count))))
     (programs:fill $forms $shape (- $depth 1) $scope $seed1)))
(= (programs:fill $forms $shape $depth $scope $seed)
   (if (== $shape ()) ("" $seed)
       (let ($item $rest) (decons-atom $shape)
         (let* ((($text $seed1) (programs:item $forms $item $depth $scope $seed))
                (($more $seed2) (programs:fill $forms $rest $depth $scope $seed1)))
           ((str:concat $text $more) $seed2)))))
(= (programs:item $forms $item $depth $scope $seed)
   (if (== (get-metatype $item) Grounded) ($item $seed)
       (case $item
         ((variable
            (if (== $scope ()) (programs:sort $forms constant $depth $scope $seed)
                (let $seed1 (programs:next $seed)
                  ((str:concat "$" (index-atom $scope (% $seed1 (size-atom $scope)))) $seed1))))
          ((binds $name $sort) (let $scope1 (cons-atom $name $scope) (programs:item $forms $sort $depth $scope1 $seed)))
          ($sort (programs:sort $forms $sort $depth $scope $seed))))))
