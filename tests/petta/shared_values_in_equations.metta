; A value shares its parts.  Forty levels of (node $t $t) are forty
; expressions, and more than 2 to the 40 written out.  An equation that is
; given such a value holds it as one constant, so storing, running, matching
; and removing the equation take time in the forty.
(= (tree $n) (if (== $n 0) leaf (let $t (tree (- $n 1)) (node $t $t))))
; The same without a name at the head of any part.
(= (pairs $n) (if (== $n 0) (a b) (let $t (pairs (- $n 1)) ($t $t))))
(= (width $x) (size-atom $x))

; As the body, and as an argument in it.
!(let $t (tree 40) (add-atom &self (= (kept) $t)))
!(size-atom (kept))
!(let $t (pairs 40) (add-atom &self (= (kept-pairs) $t)))
!(size-atom (kept-pairs))
!(let $t (tree 40) (add-atom &self (= (measured) (width $t))))
!(measured)
!(let $t (pairs 40) (add-atom &self (= (measured-pairs) (width $t))))
!(measured-pairs)
; Beside a variable, in a list, among alternatives and bound by a let.
!(let $t (tree 40) (add-atom &self (= (beside $q) (got $q $t))))
!(size-atom (beside 1))
!(let $t (tree 40) (add-atom &self (= (listed) (width (cons $t (cons $t ()))))))
!(listed)
!(let $t (tree 40) (add-atom &self (= (either) (superpose ($t 2)))))
!(size-atom (collapse (either)))
!(let $t (tree 40) (add-atom &self (= (bound) (let* (($p $t) ($q (width $p))) (+ $q 1)))))
!(bound)
; As what an equation, a case and a let match.
!(let $t (tree 40) (add-atom &self (= (known $t) yes)))
!(known (tree 40))
!(collapse (let $t (tree 39) (known $t)))
!(let $t (tree 40) (add-atom &self (= (tried $x) (case $x (($t yes) ($_ no))))))
!(tried (tree 40))
!(tried (tree 39))
!(let $t (pairs 40) (add-atom &self (= (tried-pairs $x) (let $t $x yes))))
!(tried-pairs (pairs 40))
!(collapse (tried-pairs (pairs 39)))
; Counted, and removed.
!(let $t (tree 40) (size-atom (collapse (width $t))))
!(let $t (tree 40) (add-atom &self (= (gone) $t)))
!(let $t (tree 40) (remove-atom &self (= (gone) $t)))
!(gone)

; Applied by a function that is passed in, by a lambda, and by a closure that
; another argument holds.
!(let $t (tree 40) (add-atom &self (= (applied $f) ($f $t))))
!(applied width)
!(let $t (tree 40) (add-atom &self (= (after $f $n) (if (== $n 0) ($f $t) (after $f (- $n 1))))))
!(after width 5)
!(let $t (tree 40) (add-atom &self (= (by-lambda) ((|-> ($x) (width $t)) 1))))
!(by-lambda)
(= (pick $t $x) $x)
(= (hand (box $f) $x) ($f $x))
!(let $t (tree 40) (hand (box (pick $t)) 1))
; In the equation of a typed function, and in a space.
(: bud Bush)
(: fork (-> Bush Bush Bush))
(= (bush $n) (if (== $n 0) bud (let $t (bush (- $n 1)) (fork $t $t))))
(: planted (-> Bush Number))
!(let $t (bush 40) (add-atom &self (= (planted $t) 1)))
!(planted (bush 40))
!(let $t (tree 40) (add-atom &facts (seen $t)))
!(let $t (tree 40) (size-atom (collapse (match &facts (seen $t) 1))))

; A pattern that calls meets the value as it stands: `append` ends at the length
; of the list, also where a later definition can make one of its elements a call.
(= (up $i $n) (if (> $i $n) () (cons $i (up (+ $i 1) $n))))
!(let $l (up 1 80) (add-atom &self (= (last-kept) (let (append $most ($x)) $l $x))))
!(last-kept)
!(let $l (append (up 1 80) ((3 (bloom 1)))) (add-atom &self (= (last-later) (let (append $most ($x)) $l $x))))
!(last-later)
!(add-atom &self (= (bloom $x) (blooming $x)))
!(last-later)

; Where the two cannot meet, no call beside the value runs.
!(bind! &ran (new-state no))
(= (note $x) (progn (change-state! &ran yes) $x))
!(let $t (tree 40) (add-atom &self (= (apart) (let (two $a (other $b)) (two (note 1) $t) met))))
!(collapse (apart))
!(get-state &ran)
!(let $t (tree 40) (add-atom &self (= (together) (let (two $a (node $b $c)) (two (note 1) $t) met))))
!(collapse (together))
!(get-state &ran)

; What stands beside the value is still read by the program as it is: `late`
; is data while it has no equation, and a call from then on.
!(let $t (tree 40) (add-atom &self (= (waiting) (pair $t (late 1)))))
!(let (pair $t $x) (waiting) $x)
(= (late $n) (+ $n 1))
!(let (pair $t $x) (waiting) $x)
; The body itself may define the name before it comes to the data.
!(let $t (tree 40)
   (add-atom &self (= (defining)
      (progn (add-atom &self (= (later $n) (+ $n 10))) (pair $t (later 1))))))
!(let (pair $t $x) (defining) $x)
; A name may become a function while the program runs.  What the equation
; holds with it is a call then, in the value too: four leaves are counted.
!(let $t (twig (twig leaf leaf) (twig leaf leaf))
   (add-atom &self (= (small) (pair $t (sprout leaf)
      1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32
      33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60 61 62 63 64))))
!(index-atom (small) 2)
!(add-atom &self (= (sprout $l) (grown $l)))
!(index-atom (small) 2)
!(index-atom (small) 1)
(= (leaves $x) (if (== $x leaf) 1 $x))
!(add-atom &self (= (twig $a $b) (+ (leaves $a) (leaves $b))))
!(index-atom (small) 1)

; Ten equal parts at each of twelve levels, written out 10 to the 12.
(= (wide $n) (if (== $n 0) leaf (let $t (wide (- $n 1)) (w $t $t $t $t $t $t $t $t $t $t))))
!(let $t (wide 12) (add-atom &self (= (known-wide $t) yes)))
!(known-wide (wide 12))
!(collapse (known-wide (wide 11)))
!(is-member (wide 12) (1 (wide 12)))
!(collapse (let (p $x $x) (p (wide 12) (wide 12)) same))
!(let $t (wide 12) (add-atom &self (has $t)))
!(collapse (match &self (has $t) (let $t (wide 12) here)))
