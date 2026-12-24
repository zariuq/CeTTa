; What crosses between two languages of one program: the same atoms, the same spaces.
!(import! &self languages)
!(let $n (in relay (+ 1 2)) (println! (sum $n)))
; What is bound here is filled in there.
!(let* (($x 20) ($n (in relay (* $x $x)))) (println! (square $n)))
; Truth is each language's own.
!(let $same (in relay (== a a)) (if $same (println! same) (println! different)))
!(let $same (== a b) (let $n (in relay (if $same same different)) (println! $n)))
; Several answers are several answers.
!(let* (($all (collapse (in relay (superpose (1 2 3))))) ($n (size-atom $all))) (println! (answers $n)))
; A space made on either side is the same space.
!(let $s (new-space)
   (let* (($a (add-atom $s (parent tom bob)))
          ($b (in relay (add-atom $s (parent bob ann))))
          ($there (in relay (match $s (parent tom $x) $x)))
          ($here (match $s (parent bob $x) $x)))
     (println! (tom-has $there bob-has $here))))
!(let $s (in relay (new-space))
   (let* (($a (add-atom $s (one 1))) ($n (in relay (let $x (match $s (one $x) $x) (+ $x 1))))) (println! (one-more $n))))
; Each language has a program space of its own: &self is the reader's.
!(add-atom &self (only here))
!(in relay (add-atom &self (only there)))
!(let $a (collapse (match &self (only $x) $x)) (println! (here $a)))
!(let $a (collapse (in relay (match &self (only $x) $x))) (println! (there $a)))
; One can ask within the other.
!(let $n (in relay (+ 1 (* 2 3))) (let $m (in relay (- $n 1)) (println! (nested $m))))
