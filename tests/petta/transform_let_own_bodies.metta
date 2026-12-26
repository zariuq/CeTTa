!(import! &self (library lib_transform))
; Each let here does something first (begin). So it is not evaluated again, and
; what its results have read decides.
!(bind! &begun (new-space))
(= (begin) (add-atom &begun begun))

; A cut commits the body it is written in.  As long as one is to come, an
; answer rests on what the alternatives before it read.  A cut in a body of
; its own, as once, catch or a lambda evaluate, counts for nothing outside.
;
; In each condition the first alternative reads which notes there are, the
; second answers two, and the third adds a note and answers three.  Two is a
; right answer unless a cut of this condition could still have dropped it:
; then it rests on the notes, which the third has changed.

!(bind! &go (new-space))
!(add-atom &go (go))
!(bind! &s (new-space))
(= (notes $k) (collapse (match &s ($k $y) $y)))
(= (note $k) (let $u (add-atom &s ($k 1)) three))

!(no-cut (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes a) (empty)) two (note a)))))) $v)))
!(to-come (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes b) (if (== $x (7)) (let $u (cut) one) (empty))) two (note b)))))) $v)))
!(in-once (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes c) (let $w (once (let $u (cut) 1)) (empty))) two (note c)))))) $v)))
!(in-catch (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes d) (let $w (catch (let $u (cut) 1)) (empty))) two (note d)))))) $v)))
!(in-collapse (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes e) (let $w (collapse (let $u (cut) 1)) (empty))) two (note e)))))) $v)))
!(in-mutex (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes f) (let $w (with_mutex m (let $u (cut) 1)) (empty))) two (note f)))))) $v)))
!(in-transaction (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes g) (let $w (transaction (let $u (cut) 1)) (empty))) two (note g)))))) $v)))
!(in-lambda (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes h) (let $w ((|-> ($z) (let $u (cut) $z)) 1) (empty))) two (note h)))))) $v)))
!(in-map (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes i) (let $w (map-atom (1 2) $z (let $u (cut) $z)) (empty))) two (note i)))))) $v)))
!(in-branch (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes j) (let $w (hyperpose ((let $u (cut) 1) (empty))) (empty))) two (note j)))))) $v)))
; The list that a map goes over is evaluated in the body around it.
!(in-list (collapse (transform &go (, (let $v (let $_ (begin) (superpose ((let $x (notes k) (if (== $x (7)) (let $w (map-atom (let $u (cut) (1 2)) $z $z) one) (empty))) two (note k)))))) $v)))

; What a premise of an inner transform cuts is that premise's own.
!(bind! &jobs (new-space))
(= (fill) (let* (($a (add-atom &jobs (job 2))) ($b (add-atom &jobs (job 1))) ($c (add-atom &jobs (job 2)))) filled))
!(fill)
!(inner-cut (collapse (transform &go (, (let $v (transform &jobs (, (take (job $x)) (let $u (let $w (cut) 2))) (+ $x $u)))) $v)))

; once and a cut both take the first answer of a branch that then goes on.
; It has read the notes, and what the branch did later has changed them.
!(first-by-once (collapse (transform &go (, (let $v (once (hyperpose ((superpose ((notes l) (note l)))))))) $v)))
!(first-by-cut (collapse (transform &go (, (let $v (let $x (hyperpose ((superpose ((notes m) (note m))))) (let $u (cut) $x)))) $v)))
; Outside a branch the later alternative is not tried at all.
!(first-of-two (collapse (transform &go (, (let $v (once (superpose ((notes n) (note n)))))) $v)))
!(noted (collapse (match &s ($k 1) $k)))
