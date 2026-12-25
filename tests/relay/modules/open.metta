; hooks exports two names and leaves one of them open.
!(import! &self hooks)
(= (hooks:rule 1) one)
!(add-atom &self (= (hooks:rule 2) two))
!(map-atom (0 1 2 3) $n (hooks:ask $n))
!(hooks:count)   ; not exported
; A list of names gives those words and no others.
!(import! &self shapes (area square))
!(area (square 3))
!(shapes:area (square 3))
!(area-of 3)
; The exact name can be written, too.
!(hooks::count)
