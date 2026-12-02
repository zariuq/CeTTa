; A space no name reaches prints by the number it is first printed with,
; <space N>, never by its address, so a term that holds it prints the same
; in every run: the same space prints its number again, another space the
; next number, in the order of printing.  A space the program named prints
; by its name.
!(let $s (new-space) ($s $s))
!(let $s (new-space) (let $t (new-space) ($t $s $t)))
!(bind! &named (new-space))
!(let $s &named (named $s))
; An error's call holds the space as it prints.
!(let $s (new-space) (car-atom $s))
