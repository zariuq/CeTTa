; The key of switch is an ordinary argument: it is evaluated, and where it has
; no answer the switch has none, whatever its arms are. case is the form that
; reads the lack of an answer, as its arm for Empty.
(= (same $x) $x)
(= (none $x) (empty))
(= (some $x) $x)
(= (some $x) (empty))
(= (some $x) (box $x))
(: typed (-> Number Number))
(= (typed $x) (empty))
(: open (-> %Undefined% %Undefined%))
(= (open $x) (empty))

!(collapse (switch (empty) (($u a))))
!(collapse (switch (none 1) (($u a))))
!(collapse (switch (none 1) (($u $u))))
!(collapse (switch (same (none 1)) (($u a))))
!(collapse (switch (typed 1) (($u (quote $u)))))
!(collapse (switch (open 1) (($u a))))
!(collapse (switch (let $q 1 (empty)) (($u a))))
!(collapse (switch (superpose ()) (($u a))))
!(collapse (switch (none 1) ((Empty a) ($u b))))

; The same keys in case.
!(collapse (case (empty) (($u a))))
!(collapse (case (typed 1) ((Empty a) ($u b))))
!(collapse (case (none 1) ((1 a) (Empty b))))

; The other answers of the key are switched on, each by itself.
!(collapse (switch (some 1) ((1 one) ($u other))))
!(collapse (switch (superpose (1 (none 1) 2)) ((1 one) ($u other))))
!(collapse (switch (same (some 1)) (((box $x) $x) ($u other))))

; In the body of a function, and as an argument.
(= (choose $k) (switch $k ((1 one) ($u other))))
!(collapse (choose (none 1)))
!(collapse (choose 1))
!(collapse (same (switch (none 1) (($u a)))))
!(collapse (superpose (b (switch (none 1) (($u a))))))

; Empty as it is written is a value of its own.
!(collapse (switch Empty (($u a))))
!(collapse (switch Empty ((1 one) (Empty two))))
