; An error matched by case.
(= (e) (Error x y))
!(case (e) (((Error $a $b) (error $a)) ($x other)))
