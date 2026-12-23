; A bare name is the file beside the importing source, also when CeTTa has a
; library of that name.  This folder has its own part, str and math.
!(import! &self part)
!(println! (part:at (pair x y) (1)))
; (library NAME) is the library's.
!(import! &self (library part))
!(println! (part:at (pair x y) (1)))
; The library's sources read the library's str.
!(import! &self (library path))
!(println! (path:dirname "a/b.c"))
!(import! &self str)
!(println! (whose))
; A source does not mean itself: math.metta here reads the library math.
!(import! &self math)
!(println! (half-floor 5.0))
; A bare name is a library's where no such file stands.
!(import! &self json)
!(println! (json:parse "[1,2]"))
