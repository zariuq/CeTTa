; Run with either --lang he or --lang petta.
!(import! &self (library csp))

; Seats are distinct during a sitting. Ann and Bob need seats 1 and 2
; between them. The third guest's row contains just the remaining seat.
(= (sitting) ((ann 1 2) (bob 1 2) (cid 1 2 3)))
!(let $rows (sitting) (csp:distinct $rows))

; Ask about offers in the original rows. One answer explains a conflict,
; the other gives a seating that includes the requested choice.
!(let $rows (sitting) (csp:why $rows (cid 1)))
!(let $rows (sitting) (csp:why $rows (ann 2)))

; Cid keeps the same seat for a second sitting. Feed the reduced row
; into the next question without choosing between Ann and Bob.
!(let $rows (sitting)
   (let ($ann $bob $cid) (csp:distinct $rows)
     (csp:distinct ($cid (dev 2 3) (eve 1 2)))))

; With seat 3 unavailable, nobody has an offer that can be completed.
!(csp:distinct ((ann 1 2) (bob 1 2) (cid 1 2)))
!(csp:why ((ann 1 2) (bob 1 2) (cid 1 2)) (cid 1))
