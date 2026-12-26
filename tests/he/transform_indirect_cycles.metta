; Patterns that share variables may not bind a variable to a term that contains it, neither at once nor by way of others.
!(import! &self (library lib_transform))
!(bind! &s (new-space))
!(add-atom &s (eq $u $u))
(= (how-many $answers) (let $all $answers (size-atom $all)))

!(itself (how-many (collapse (transform &s (, (read (eq $x (f $x)))) $x))))
!(two (how-many (collapse (transform &s (, (read (eq $x (f $y))) (read (eq $y (f $x)))) ($x $y)))))
!(three (how-many (collapse (transform &s (, (read (eq $x (f $y))) (read (eq $y (g $z))) (read (eq $z (f $x)))) ($x $y $z)))))
!(with-a-let (how-many (collapse (transform &s (, (read (eq $x (f $y))) (let $y (f $x))) ($x $y)))))
!(matched (how-many (collapse (match &s (, (eq $x (f $y)) (eq $y (f $x))) ($x $y)))))

; Without a cycle there is one answer, and what is known later reaches it.
!(open (how-many (collapse (transform &s (, (read (eq $x (f $y))) (read (eq $y (g $z)))) ($x $y $z)))))
!(closed (collapse (transform &s (, (read (eq $x (f $y))) (read (eq $y (g $z))) (let $z 1)) ($x $y $z))))
!(closed-by-a-match (collapse (match &s (, (eq $x (f $y)) (eq $y (g 1))) ($x $y))))
