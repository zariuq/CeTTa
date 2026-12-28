; Only a cons written in the pattern destructures the list. A quoted
; expression delivered through a variable retains its three fields.
!(let $p (quote (cons a ())) (case (a) (($p ok) ($z no))))
!(let $p (quote (cons a ())) (case (quote (cons a ())) (($p ok) ($z no))))
!(let $p (quote (cons $x ())) (case (quote (cons a ())) (($p (value $x)) ($z no))))
!(let $p (quote (cons a ())) (case $x (($p (value $x)) ($z no))))
!(case (4 5) (((cons $head $tail) ($head $tail))))

; The outer pattern destructures the list. The inner value must stay data.
!(let $p (quote (cons a ())) (case (b (quote (cons a ()))) (((cons $h (cons $p ())) (hit $h)) ($z no))))
!(let $p (quote (cons a ())) (case (b (a)) (((cons $h (cons $p ())) (hit $h)) ($z no))))

; The same distinction survives a clause boundary and sibling patterns.
(= (as-value $k $p) (case $k (($p ok) ($z no))))
!(as-value (a) (quote (cons a ())))
!(as-value (quote (cons a ())) (quote (cons a ())))
(= (as-mixed $k $p)
   (case $k (((Box $p (cons $a $b)) (hit $a $b)) ($z no))))
!(as-mixed (Box (quote (cons a ())) (1 2)) (quote (cons a ())))
!(as-mixed (Box (a) (1 2)) (quote (cons a ())))

; A name arriving through the pattern's head is also data. Even a name
; with an effectful equation cannot start another computation here.
(= (record 1) (progn (println! ran) 42))
!(let $h (quote record) (case (quote (record 1)) ((($h 1) match) ($z miss))))
!(let $h (quote record) (case 42 ((($h 1) match) ($z miss))))
!(let $h (quote cons) (case (Box (a)) (((Box ($h a ())) match) ($z miss))))
!(let $h (quote cons) (case (Box (quote (cons a ()))) (((Box ($h a ())) match) ($z miss))))
!(let $h (quote cons) (case (Box (quote (cons a ())) (u v))
   (((Box ($h a ()) (cons $x $y)) (pair $x $y)) ($z miss))))

; A projected call in a pattern produces data too. Its result must not be
; reinterpreted as an authored cons pattern, even at matching arity or under
; a sibling constructor, and its preparation effect runs once.
(= (produce $x) $x)
!(case (quote (cons a ())) (((produce (quote (cons a ()))) ok) ($z no)))
!(case (a) (((produce (quote (cons a ()))) ok) ($z no)))

(= (direct-projected $k)
   (case $k (((Box (produce (quote (cons a ()))) (cons $h $t)) (hit $h $t)) ($z no))))
(= (let-projected $k)
   (let $_ ok
     (case $k (((Box (produce (quote (cons a ()))) (cons $h $t)) (hit $h $t)) ($z no)))))
!(direct-projected (Box (quote (cons a ())) (1 2)))
!(direct-projected (Box (a) (1 2)))
!(let-projected (Box (quote (cons a ())) (1 2)))
!(let-projected (Box (a) (1 2)))

(= (same-arity $x $y) (quote (cons a ())))
!(case (quote (cons a ())) (((same-arity x y) ok) ($z no)))
!(case (a) (((same-arity x y) ok) ($z no)))
!(case (Box (quote (cons a ())) (1 2))
   (((Box (same-arity x y) (cons $h $t)) (hit $h $t)) ($z no)))
!(case (Box (a) (1 2))
   (((Box (same-arity x y) (cons $h $t)) (hit $h $t)) ($z no)))

(= (prep-mark $tag $v) (progn (println! $tag) $v))
!(case (Box (quote (cons a ())) (1 2))
   (((Box (prep-mark prep-hit (quote (cons a ()))) (cons $h $t)) (hit $h $t))
    ($z no)))
!(case (Box (a) (1 2))
   (((Box (prep-mark prep-miss (quote (cons a ()))) (cons $h $t)) (hit $h $t))
    ($z no)))

; A delayed check runs before committing the arm. Refusal restores $x
; for the next arm, including when a sibling came from a computed value.
(= (guarded $k)
   (let $_ (#< $x 3)
     (case $k
       (((Box (produce (quote (cons a ()))) (cons $x $t)) (hit $x $t))
        ((Box $q (cons $y $t)) (let $x 1 (next $y $x $t)))))))
!(guarded (Box (quote (cons a ())) (1 2)))
!(guarded (Box (quote (cons a ())) (4 2)))
!(guarded (Box (a) (2 3)))

; Supplying the whole arm as a value also supplies its pattern as data.
; Posting a constraint cannot turn the delivered cons into list syntax.
(= (delayed-arm $key $arm)
   (let $_ (#< $x 3) (case $key ($arm ($z other)))))
!(delayed-arm (a) (quote ((cons a ()) first)))
!(delayed-arm (quote (cons a ())) (quote ((cons a ()) first)))

; Closed patterns retain their list meaning inside prepared calls.
(= (closed-list $v) (case $v (((cons (F a) ()) yes) ($_ no))))
(= (nested-list $v) (case $v (((box (cons (F a) ())) yes) ($_ no))))
(= (bound-list $v) (let (cons (F a) ()) $v yes))
(= (headed-list (cons (F a) ())) yes)
!(closed-list ((F a)))
!(closed-list (quote (cons (F a) ())))
!(nested-list (box ((F a))))
!(nested-list (quote (box (cons (F a) ()))))
!(collapse (bound-list ((F a))))
!(collapse (bound-list (quote (cons (F a) ()))))
!(collapse (headed-list ((F a))))
!(collapse (headed-list (quote (cons (F a) ()))))
; A closed cons pattern still selects a list, even inside another
; constructor. Quoted cons in an equality remains ordinary data.
(= (literal-select $v) (case $v (((cons (F x) ()) ok) ($_ no))))
(= (literal-embedded $v) (case $v (((Box (cons (F x) ())) yes) ($_ no))))
(= (literal-bind $v) (let (cons (F x) ()) $v ok))
(= (literal-head (cons (F x) ())) yes)
(= (literal-head $v) other)
(= (literal-meet $v) (if (== (quote (cons (F x) ())) $v) yes no))
!(literal-select ((F x)))
!(literal-select ((F z)))
!(literal-select (quote (cons (F x) ())))
!(literal-embedded (Box ((F x))))
!(literal-embedded (Box (quote (cons (F x) ()))))
!(collapse (literal-bind ((F x))))
!(collapse (literal-bind (quote (cons (F x) ()))))
!(collapse (literal-head ((F x))))
!(collapse (literal-head (quote (cons (F x) ()))))
!(literal-meet ((F x)))
!(literal-meet (quote (cons (F x) ())))
