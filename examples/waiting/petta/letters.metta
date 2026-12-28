; A letter from a stranger can say anything.  Here it says (open-the-door), and there is a
; function of this name.
;
; What a variable holds is a value: a transform hands the letter on, keeps it, looks into
; it and answers it, and nothing that it says is run.  It is the same whether the transform
; fires at once or has waited for the letter, and if it waits with a letter in its hand.
; (eval $text) runs a text, and one can see it in the program.
;
; Proved for every program in MeTTapedia: Languages/MeTTa/PeTTa/HandedOverValues.
!(import! &self waiting)
!(bind! &post (new-space))
!(bind! &desk (new-space))
(= (open-the-door) (let $_ (println! (THE DOOR IS OPEN)) opened))

; A function of the house: how many words a letter has.
(= (words $text) (size-atom $text))

; Every letter is read when it comes.
!(whenever (transform &post (take (letter $who $text))
             (let $n (words $text)
               (add-atom &desk (read (from $who) (words $n) (text $text))))))
!(add-atom &post (letter stranger (open-the-door)))
!(println! (match &desk (read $who $words $text) ($who $words $text)))

; A copy waits for the boss to come.  The transform that waits holds the letter, and it
; can be looked at while it waits.
(= (keep-for $boss $text)
   (await (transform &post (take (here-is $boss)) (println! ($boss reads $text)))))
!(match &desk (read $who $words (text $text)) (keep-for ann $text))
!(println! (waits-for-ann (match (waiting &post) (await (transform &post (take (here-is ann)) $code)) yes)))
!(add-atom &post (here-is ann))

; A friend's letter has a text that shall run, and the program says so.
!(await (transform &post (take (order (from friend) $text)) (println! (done (eval $text)))))
!(add-atom &post (order (from friend) (open-the-door)))
