; Both readers call their functions reading:... . Each keeps its own.
!(import! &self model-reading)
!(import! &self set-reading)
!(model-reading:replay unknown unknown 0)
!(set-reading:replay unknown unknown 0)
!(reading:replay unknown unknown 0)

; memory gives no name of the libraries it uses. A module that was never
; imported is not there.
!(import! &self memory)
!(memory:cl:append (a) (b))
!(cl:append (a) (b))
!(set:member a b)
!(hooks:ask 0)
!(import! &self user)
!(user:quarter 2)
!(user:square 2)
; A list of names stands beside a prefix.
!(import! &self relay (length map))
!(map length ((a b) (c)))
!(size-atom (memory:gaps (memory:keep (quote ((= (back (go $x)) $x))) (quote ((go here))) s 20)))
