!(import! &self asp)
; A position wins if one of its moves goes to a losing position.
(= (game-rules $edges)
   (collapse (match $edges (move $x $y) (rule (win $x) () ((win $y))))))

; The two positions alone leave an open choice.
(move a b)
(move b a)
!(let $rules (game-rules &self) (asp:well-founded $rules))

; Enumerate just the open program. Neither consistent choice for the
; two positions constitutes a forced win.
!(let* (($rules (game-rules &self))
        ((well-founded (true $facts) (false $lost) (undecided $rest))
          (asp:well-founded $rules))
        ((models $choices $proof) (asp:models $rest)))
   $choices)

; Giving b a move to a terminal position settles the cycle.
!(add-atom &self (move b d))
!(let $rules (game-rules &self) (asp:well-founded $rules))
