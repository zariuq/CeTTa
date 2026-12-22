; A name receives its own object-language code. Binder slots refer to
; the nearest enclosing binder first. Only these structural codes enter
; the Transform query, independently of any spelling in the problem.
!(import! &self ./matrix.metta)
!(import! &self str)

(= (article:ordinal $n)
   (if (== $n 0) ("Z") (if (> $n 0) ("S" (article:ordinal (- $n 1))) (empty))))
(= (article:position $value $keys $i)
   (if (== $keys ()) (empty)
       (let ($x $more) (decons-atom $keys)
          (if (== $value $x) $i (article:position $value $more (+ $i 1))))))
(= (article:index $id $ids)
   (let $i (article:position $id $ids 0) (article:ordinal $i)))
(= (article:code $table $name)
   (case (collapse (match $table (code $name $n) $n))
     ((($found) $found)
      (() (let* (($all (collapse (match $table (code $_k $_i) key)))
                 ($new (article:ordinal (size-atom $all)))
                 ($_save (add-atom $table (code $name $new))))
              $new)))))

(= (article:variable $value $env)
   (let $n (article:position $value $env 0)
     (str:string->symbol (str:concat "^" (str:number->string $n)))))
