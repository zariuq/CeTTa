; The source and a saved computation have distinct images. Restore the
; latter without repeating earlier answers or entering the caller's theory.
!(import! &self relay_image)
!(bind! &m (module:install (source:read metta "(= (ints $n) (amb $n (ints (+ $n 1))))")))
!(bind! &s (module:search &m (quote (ints 10))))
!(take &s 3 200)
!(bind! &cut (image:work &s))
(= (ints $n) different)
!(bind! &copy (image:restore-work &cut))
!(take &copy 5 300)
!(take &s 5 300)
!(work:view &copy)
!(work:view &s)
!(ints 13)

; Refuse to copy a pending write. It belongs to its original owner.
!(bind! &write (work:live (add-atom &self recorded)))
!(work:freeze &write)
!(count (reify (match &self recorded yes)))
!(take &write 1)
!(count (reify (match &self recorded yes)))
