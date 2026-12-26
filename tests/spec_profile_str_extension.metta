!(import! &self str)

!(assertEqual (str:byte-length "alpha") 5)
!(assertEqual (str:split-whitespace "  a\tb\nc  ") ("a" "b" "c"))
!(assertEqual (str:trim "  hi  ") "hi")
!(assertEqual (str:char-length "čau") 3)
!(assertEqual (str:char-slice "čau" 1 99) "au")
