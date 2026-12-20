; index-atom converts any number index toward zero, as Rust's `as` does, and
; refuses an index that is no number, as it refuses a symbol to index.
!(collapse (index-atom (a b c) 1.9))
!(collapse (index-atom (a b c) -0.5))
!(collapse (index-atom (a b c) -1.5))
!(collapse (index-atom (a b c) x))
!(collapse (index-atom (a b c) $v))
!(collapse (index-atom (a b c) (f 1)))
!(collapse (index-atom (a b c) "s"))
