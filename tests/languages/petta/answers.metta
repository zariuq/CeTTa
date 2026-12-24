; What an answer from another language is in PeTTa.
!(import! &self languages)
; Answers are values: nobody evaluates them again.
(= (twice $x) (* 2 $x))
!(let $a (in relay (quote (twice 3))) (println! (as-it-is $a)))
; An error that Relay answers is an answer; a language nobody knows is raised.
!(let $e (in relay (/ 1 0)) (println! (divided $e)))
!(let $e (catch (in esperanto (+ 1 2))) (println! $e))
; The space of a world can be read by all and written by its commits alone.
!(let $w (in relay (world:new (quote ((free))))) (add-atom &self (the world $w)))
!(match &self (the world $w)
   (let $s (in relay (world:space $w))
      (let (Error $what $why) (catch (add-atom $s (free))) (println! (refused $why)))))
!(match &self (the world $w)
   (let $s (in relay (world:space $w)) (let $all (collapse (get-atoms $s)) (println! (left $all)))))
