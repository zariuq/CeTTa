!(import! &self (library lib_memo))

; A repeated subterm is one piece of data with many uses.
(= (branch $t $n) (if (== $n 0) $t (branch (fork $t $t) (- $n 1))))
(= (mirror (fork $a $b)) (fork (mirror $b) (mirror $a)))
(= (mirror left) left)
(= (mirror right) right)
!(memoize mirror)
!(== (mirror (branch (fork left right) 18)) (branch (fork right left) 18))
!(== (mirror (branch (fork left right) 18)) (branch (fork left right) 18))

; Round floats inside shared arguments while retaining the first raw answer.
!(clear-memoize)
!(clear-memoize-stats)
!(config-memoize (float 1))
(= (leftmost (fork $a $b)) (leftmost $a))
(= (leftmost (single $x)) $x)
(= (float-key $x) (leftmost $x))
!(memoize float-key)
!(float-key (branch (single 1.21) 12))
!(float-key (branch (single 1.24) 12))
!(float-key (branch (single 1.32) 12))
!(get-memoize-stats)

!(clear-memoize)
!(clear-memoize-stats)
; Identical answers keep their separate positions on both reads.
(= (both $x) (fork $x $x))
(= (both $x) (fork $x $x))
!(memoize both)
!(collapse (both item))
!(collapse (both item))
!(get-memoize-stats)

!(clear-memoize)
!(clear-memoize-stats)
(= (counted $x) ok)
!(memoize counted)
; A budget of 1024 bytes admits seven fork occurrences. Fifteen cost
; more than the budget even when there are only four distinct forks.
!(config-memoize (size-limit 0.00000095367431640625))
!(counted (branch left 3))
!(counted (branch left 3))
!(get-memoize-stats)
!(clear-memoize-stats)
!(counted (branch left 4))
!(counted (branch left 4))
!(get-memoize-stats)
