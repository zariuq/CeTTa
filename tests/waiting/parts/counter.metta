; Counts in its own space.
(total 0)
(= (total) (match &self (total $n) $n))
(= (count) (let* (($n (total)) ($m (+ $n 1)) ($_ (remove-atom &self (total $n))) ($_ (add-atom &self (total $m)))) $m))
