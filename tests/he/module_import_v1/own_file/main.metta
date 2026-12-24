; A bare name is the file beside the importing source, as HE searches a
; module's own folder before every catalog.
!(import! &self part)
!(whose part)
!(part:at (pair x y) (1))
; path is a library written in MeTTa, part one with native operations.
!(import! &self path)
!(whose path)
; HE loads json before any program, and the name keeps that module.
!(import! &self json)
!(whose json)
!(json:parse "[1,2]")
; (library NAME) is the library's, and its sources read the library's str.
!(import! &self (library part))
!(part:at (pair x y) (1))
!(import! &self (library path))
!(path:dirname "a/b.c")
!(import! &self str)
!(whose str)
; A source does not mean itself: math.metta here reads the library math.
!(import! &self math)
!(half-floor 5.0)
; A bare name is a library's where no such file stands.
!(import! &self uri)
!(uri:scheme "http://a/b")
