(= (condition) "a")
!(collapse (if (condition) 1 2))
!(collapse (if (Error bad payload) 1 2))
!(collapse (let $e (Error bad payload) (+ $e 1)))
; An error written as let's operand is a value, also where a function writes it.
(= (inspect $x) (let $e (Error $x why) (case $e (((Error $a $b) (found $a $b))))))
!(inspect 1)
!(let (Error $a $b) (Error x y) (quote ($a $b)))
!(let* (($e (Error x y)) ($f $e)) (quote ($e $f)))
; One that evaluation raises is the answer.
(= (raising) (Error raised here))
!(collapse (let $e (raising) (quote $e)))
; A saved error may be bound again. A later call can still raise its own.
!(collapse (let* (($e (Error x y)) ($alias $e) ($f (raising))) (quote hidden)))
!(return (+ 1 2))
!(function (return (println! "held")))
