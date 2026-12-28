; PeTTa's term_hash/1 (SWI term_hash/2) and term_hash/3 (SWI term_hash/4) give
; SWI-Prolog's values, natively: an expression is hashed as the list it
; denotes.  The numbers below are SWI-Prolog's.
!(term_hash foo)
!(term_hash &self)
!(term_hash "foo")
!(term_hash "a€")
!(term_hash 1)
!(term_hash -1)
!(term_hash 1.5)
!(term_hash ())
!(term_hash (a b))
!(term_hash (cons a b))
!(term_hash (f 1))
!(term_hash (a (b (c (d))) "x" 2.5 -7))
!(term_hash (a (b (c (d))) "x" 2.5 -7) -1 1000000)
!(term_hash (a (b c)) 1 1000)
!(term_hash (a $x) 1 1000)

!(== (term_hash (a 1)) (term_hash (a 1)))
!(== (term_hash True) (term_hash true))
!(== (term_hash False) (term_hash false))
!(== (term_hash 1) (term_hash 1.0))
!(== (term_hash 0.0) (term_hash -0.0))
!(== (term_hash (a 1)) (term_hash (cons a (cons 1 ()))))
!(let $h (term_hash (a 1)) (and (>= $h 0) (< $h 4294967296)))
!(let $h (term_hash (a (b 1)) 2 1000) (and (>= $h 0) (< $h 1000)))
!(term_hash (a 1) 0 1)
!(term_hash (a 1) -1 1)
!(== (term_hash (a 1) -1 1000) (term_hash (a 1) 10 1000))

; Nonground terms return a fresh unbound variable when a variable is reached
; within the inspected depth; depth 0 stops before inspecting the root.  The
; depth counts the cells of the lists that expressions denote: the root's is 1,
; its second element's 2, and that element's value 3.
!(is-var (term_hash $x))
!(is-var (term_hash (a $x)))
!(is-var (term_hash (cons a $t)))
!(is-var (term_hash $x 0 100))
!(is-var (term_hash $x 1 100))
!(is-var (term_hash $x -1 100))
!(is-var (term_hash (a $x) 1 100))
!(is-var (term_hash (a $x) 2 100))
!(is-var (term_hash (a $x) 3 100))
!(is-var (term_hash (a (b $x)) 2 100))
!(is-var (term_hash (a (b $x)) 3 100))
!(is-var (term_hash (a (b $x)) 4 100))
!(is-var (term_hash (a (b $x)) 5 100))
!(is-var (term_hash (a (b $x)) -1 100))
; Freshness: the returned variable is independent of the input variable.
!(let $h (term_hash $x) (let $x 42 (is-var $h)))

; Inside functions, transactions, partial applications, and dynamic heads.
(= (hash-key $t) (term_hash $t))
(= (hash-bucket $t $d $r) (term_hash $t $d $r))
!(== (hash-key (f a 1)) (term_hash (f a 1)))
!(== (hash-bucket (f a 1) -1 997) (term_hash (f a 1) -1 997))
!(== (collapse (transaction (term_hash (f a 1)))) (collapse (term_hash (f a 1))))
!(term_hash)
!(term_hash (a 1) 2)
!(== ((term_hash (a 1) 2) 1000) (term_hash (a 1) 2 1000))
!(let $f term_hash (== ($f (a 1)) (term_hash (a 1))))
!(let $f term_hash (== ($f (a 1) -1 500) (term_hash (a 1) -1 500)))

; Error terms for invalid depth and range arguments.
!(catch (term_hash (a 1) -2 100))
!(catch (term_hash (a 1) foo 100))
!(catch (term_hash (a 1) $d 100))
!(catch (term_hash (a 1) 2 0))
!(catch (term_hash (a 1) 2 -5))
!(let $h (term_hash foo 1 2147483647) (and (>= $h 0) (< $h 2147483647)))
!(catch (term_hash foo 1 2147483648))
!(catch (term_hash foo 1 -2147483649))
!(catch (term_hash (a 1) 2 foo))
!(catch (term_hash (a 1) 2 $r))

; SWI hashes the actual spelling even before the name has a symbol ID.
!(term_hash (atom_concat meter_ 53))
!(term_hash (atom_concat meter_ 53) -1 1000000)
