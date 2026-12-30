; A fold, a map or a filter whose body calls a function that is held in a
; variable. The second and every later use has to say what the first said,
; also when others ran in between.

(= (tag $a $b) (cons-atom $b $a))
(= (put $a $b) (cons-atom (got $b) $a))
(= (longer $x $s) (> $x 2))
(= (listed $f $xs) (foldl-atom $xs () $a $x ($f $a "text")))
(= (nested $f $xs) (foldl-atom $xs () $a $x ($f $a (box "some longer text" (deep (deep 7)) $x))))
(= (mapped $f $xs) (map-atom $xs $x ($f () (pair "left" $x))))
(= (kept $f $xs) (filter-atom $xs $x ($f $x "unused text")))
!(listed tag (1 2))
!(listed tag (3 4 5))
!(nested put (1 2))
!(nested tag (1 2 3))
!(mapped tag (1 2))
!(kept longer (1 2 3 4))
!(listed tag (6))
!(nested put (3))
!(mapped tag (3 4 5))
!(mapped put (6))
!(kept longer (5 1 6))
!(nested tag (9 9))
!(listed put (7 8))
!(listed tag (3 4 5))

; An answer stays what it is while forty other loops, each with a body of its
; own, come and go.
!(let $_ (map-atom (1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26
                    27 28 29 30 31 32 33 34 35 36 37 38 39 40) $n
           (add-atom &self (= (marked $n $f $xs)
                              (foldl-atom $xs () $a $x ($f $a (mark $n "a mark" $x))))))
   added)
(= (others $n) (if (== $n 40) (marked 40 tag (0)) (let $_ (marked $n tag (0)) (others (+ $n 1)))))
!(let* (($fold (marked 1 tag (1 2))) ($map (mapped tag (1 2))) ($last (others 2)))
   (still $fold $map $last))
!(marked 1 tag (3))
