!(prolog:query (quote true) (quote absent))
!(import! &self lib_prolog)
!(prolog:available?)
!(prolog:query (quote (between 1 3 $x)) (quote $x))
!(prolog:query (quote (member $x (a a b))) (quote $x))
!(prolog:query
    (quote
        (member
            (prolog:compound (pair $x $y))
            ((prolog:compound (pair a 1))
             (prolog:compound (pair b 2)))))
    (quote (prolog:compound (answer $x $y))))
!(prolog:query (quote (member z (a b))) (quote yes))
!(prolog:query
    (quote (cetta_lib_prolog_missing 1))
    (quote impossible))
!(prolog:query
    (quote (flag cetta_lib_prolog_syntax_effect $old 0))
    (quote reset))
!(prolog:query
    (quote
        (flag
            cetta_lib_prolog_syntax_effect
            $old
            (prolog:compound (+ $old 1))))
    (quote $old))
!(prolog:query
    (quote
        (flag
            cetta_lib_prolog_syntax_effect
            $old
            (prolog:compound (+ $old 1))))
    (quote $old))
; Conditions travel with their own occurrences, even for a constant.
!(prolog:query (quote undefined) (quote ok))
!(prolog:query (quote (put_attr $x sample chosen)) (quote ($x $x)))
!(prolog:query
    (quote (, (prolog:compound (member $s (true undefined true)))
              (prolog:compound (call $s))))
    (quote ok))
; The payload does not contain the variable on which the proof waits.
!(prolog:query (quote (put_attr $x sample chosen)) (quote ok))
!(prolog:query (quote (, (prolog:compound (put_attr $x sample chosen))
                          (prolog:compound (call undefined)))) (quote ok))
!(prolog:query (quote (, (prolog:compound (put_attr $x sample chosen))
                          (prolog:compound (del_attrs $x)))) (quote ok))
!(prolog:query (quote (findall ok (prolog:compound (put_attr $x sample chosen)) $out))
               (quote $out))
