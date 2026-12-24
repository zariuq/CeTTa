; What an answer from another language is in HE.
!(import! &self languages)
; Answers are values: nobody evaluates them again.
(= (twice $x) (* 2 $x))
!(let $a (in relay (quote (twice 3))) (println! (quote $a)))
; An error that Relay answers and a language nobody knows are error atoms.
!(chain (metta (in relay (/ 1 0)) %Undefined% &self) $e (println! (quote $e)))
!(chain (metta (in esperanto (+ 1 2)) %Undefined% &self) $e (println! (quote $e)))
; The space of a world can be read by all and written by its commits alone.
!(let $w (in relay (world:new (quote ((free))))) (add-atom &self (the world $w)))
!(match &self (the world $w)
   (let $s (in relay (world:space $w))
      (chain (metta (add-atom $s (free)) %Undefined% &self) $e
         (case $e (((Error $what $why) (println! (refused $why))) ($other (println! $other)))))))
!(match &self (the world $w)
   (let $s (in relay (world:space $w)) (let $all (collapse (get-atoms $s)) (println! (left $all)))))
