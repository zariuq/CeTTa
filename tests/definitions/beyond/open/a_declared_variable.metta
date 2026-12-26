; What a variable in a declared type stands for is left open.
(: same-type (-> $t $t %Undefined%))
(= (same-type $a $b) (both $a $b))
!(same-type 1 2)
!(same-type 1 "a")
