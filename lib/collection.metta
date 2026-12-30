; Bags in terms. A constructor over a bag is (C ELEMENT ...), a bag by itself
; (HashBag ELEMENT ...). The elements are in a fixed order, so two bags with
; the same elements are one expression.

(= (collection:with $element $bag)
   (let* ((($_ $items) (decons-atom $bag)) ($more (cons-atom $element $items))) (collection:bag $more)))

; The term (HEAD ELEMENT ...) for a bag.
(= (collection:of $head $bag)
   (let* ((($_ $items) (decons-atom $bag)) ($sorted (sort-atom $items))) (cons-atom $head $sorted)))

; The elements of a term with this head.
(= (collection:items $head $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let ($first $items) (decons-atom $term)
         (if (== (binding:key $first) (binding:key $head)) $items (empty)))
       (empty)))
; The elements of a term whose constructor HEAD joins: UNIT has none, and a
; term with another head is a bag with one element. UNIT is (some TERM) or none.
(= (collection:parts $head $unit $term)
   (if (== (binding:key (some $term)) (binding:key $unit)) ()
       (let $found (collapse (collection:items $head $term))
         (if (== $found ()) (cons-atom $term ()) (let ($items) $found $items)))))
; The bag of these elements.
(= (collection:bag $items) (let $sorted (sort-atom $items) (cons-atom HashBag $sorted)))

; Every element once, with the ones that stay: (picked ELEMENT ITEMS).
(= (collection:pick $items) (if (== $items ()) (empty) (let ($first $rest) (decons-atom $items) (picked $first $rest))))
(= (collection:pick $items)
   (if (== $items ()) (empty)
       (let* ((($first $rest) (decons-atom $items)) ((picked $element $others) (collection:pick $rest)) ($stay (cons-atom $first $others)))
         (picked $element $stay))))

; The term for a bag whose constructor joins what it contains: an element with
; the same head gives its elements, UNIT is left out, a single element is
; itself, and nothing is UNIT. UNIT is (some TERM) or none.
(= (collection:algebra $head $unit $bag)
   (let* ((($_ $items) (decons-atom $bag)) ($flat (collection:flat $head $unit $items ())))
     (if (== $flat ())
         (case $unit (((some $term) $term) ($none (cons-atom $head ()))))
         (let ($first $rest) (decons-atom $flat)
           (if (== $rest ()) $first (let $sorted (sort-atom $flat) (cons-atom $head $sorted)))))))
(= (collection:flat $head $unit $items $done)
   (if (== $items ()) $done
       (let ($first $rest) (decons-atom $items)
         (if (== (binding:key (some $first)) (binding:key $unit)) (collection:flat $head $unit $rest $done)
             (let $inner (collapse (collection:items $head $first))
               (if (== $inner ()) (let $more (cons-atom $first $done) (collection:flat $head $unit $rest $more))
                   (let* (((($parts) $_) ($inner none)) ($now (collection:flat $head $unit $parts $done)))
                     (collection:flat $head $unit $rest $now))))))))

; TERM built anew from the inside, each part by (BUILD HEAD FIELDS).
(= (collection:rebuild $build $term)
   (if (and (== (get-metatype $term) Expression) (not (== $term ())))
       (let* ((($head $fields) (decons-atom $term)) ($new (collection:rebuild-all $build $fields))) ($build $head $new))
       $term))
(= (collection:rebuild-all $build $terms)
   (if (== $terms ()) ()
       (let* ((($first $rest) (decons-atom $terms)) ($here (collection:rebuild $build $first)) ($more (collection:rebuild-all $build $rest)))
         (cons-atom $here $more))))
