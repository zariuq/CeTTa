; Length and slices of a text in characters: a well-formed UTF-8 sequence, or a
; byte that does not begin one, is one character. Offsets past the text are
; clamped to it.
!(import! &self str)
!(str:byte-length "čau")
!(str:char-length "čau")
!(str:char-slice "čau" 0 1)
!(str:char-slice "čau" 1 99)
!(str:char-slice "ab" 5 9)
!(str:char-slice "ab" 1 0)
!(str:char-length (str:from-bytes (97 200 98)))
!(str:byte-values (str:char-slice (str:from-bytes (97 200 98)) 1 2))
