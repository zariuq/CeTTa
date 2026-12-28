; For each door there is an act that is right, and yet nobody can be sure
; to get out. A guarantee has to be made with what people see.
!(import! &self bonds)

; One of N doors leads out. Ann knows which one; bo has the key. First
; ann may say one of a few words, and then bo may try K doors. Whether a
; door was the right one is seen by both.
(= (up-to $n) (map-atom (range-atom 0 $n) $i (+ $i 1)))
(= (house $doors $words $tries)
   (let $inside (foldl-atom (up-to $doors) (Out) $all $d
                  (foldl-atom (up-to $words) (union-atom $all ((Before $d))) $more $w
                    (foldl-atom (range-atom 0 (+ $tries 1)) $more $most $k (union-atom $most ((Heard $d $w $k))))))
     (Arena (ann bo) $inside
       (fn p (fn s (case s (((Before $d) (if (== p ann) (map-atom (up-to $words) $w (say $w)) (wait)))
                            ((Heard $d $w $k) (if (== p bo) (map-atom (up-to $doors) $x (try $x)) (wait)))
                            (Out (wait))))))
       (fn s (fn a (case s (((Before $d) (let (say $w) (index-atom a 0) (Heard $d $w $tries)))
                            ((Heard $d $w $k) (let (try $x) (index-atom a 1)
                                                (if (== $k 0) (Heard $d $w 0) (if (== $x $d) Out (let $left (- $k 1) (Heard $d $w $left))))))
                            (Out Out))))))))
; What both see: what has been said, and how many tries are left. What ann
; sees alone: the door.
(= (both-see) (fn s (case s (((Before $d) Before) ((Heard $d $w $k) (Heard $w $k)) (Out Out)))))
(= (alone) (fn p (fn s (if (== p ann) (case s (((Before $d) (Door $d)) ((Heard $d $w $k) (Door $d)) (Out Nothing))) Nothing))))
(= (blind) (fn p (fn s Nothing)))
(= (out) (fn s (== s Out)))
(= (doors $n) (map-atom (up-to $n) $d (Before $d)))

; Whoever asks "is there an act that leads out?" hears yes, for each door,
; even if one word is all that ann can say. That would be a guarantee for
; people who see through walls.
!(map-atom (doors 2) $s (car-atom (bonds:forces (house 2 1 1) (ann bo) (out) $s)))
; With what they see it is none. The evidence is made of sets of states in
; which they can be kept, and the check reads it like any other.
(= (seen $n $words $tries $own) (bonds:unseen (house $n $words $tries) (ann bo) (both-see) $own (doors $n)))
(= (start $n) (let $all (doors $n) (cons-atom Maybe $all)))
(= (sure $n $words $tries $own) (let $s (start $n) (bonds:forces (seen $n $words $tries $own) (ann bo) (bonds:surely (out)) $s)))
!(sure 2 1 1 (alone))
!(let* (($s (start 2)) ($why (sure 2 1 1 (alone)))) (bonds:check (seen 2 1 1 (alone)) (ann bo) (bonds:surely (out)) $s $why))
; Two words are enough, and here are the plans of ann and of bo for the
; beginning, and then for bo when he has heard the first word. A plan has
; an act for each thing that one may see alone, and for the acts that one
; can choose from. If ann does not see the door either, words are no use.
!(let* (($s (start 2)) ($all (sure 2 2 1 (alone))) (((At $b $rank ($ann $bo $rest))) (bonds:entry (cdr-atom $all) $s))) $ann)
!(let* (($all (sure 2 2 1 (alone))) (((At $b $rank ($ann $bo $rest))) (bonds:entry (cdr-atom $all) (Maybe (Heard 1 1 1))))) $bo)
!(car-atom (sure 2 2 1 (blind)))
; What is not told has to be tried. With M words and K tries, N doors are
; not too many exactly if N is at most M times K.
!(map-atom ((2 1 2) (3 1 2) (3 2 1) (3 3 1)) ($n $m $k) (($n $m $k) (car-atom (sure $n $m $k (alone)))))
