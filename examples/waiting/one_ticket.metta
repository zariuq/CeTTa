; One ticket and two who want it.
;
; Each of them waits for the ticket and for their own money, and takes both in one step.  So
; the ticket is never sold twice, and nobody pays without getting it.  Both can have it as
; long as neither has: who gets it depends on what comes first.
;
; Proved for every order in MeTTapedia: InteractionLaws/BeforeOrAfter.
!(import! &self waiting)
!(bind! &shop (new-space))
!(bind! &door (new-space))

(= (wants $who)
   (await (transform &shop (, (take ticket) (take (money $who))) (add-atom &door (in $who)))))
(= (shown $when)
   (let* (($ann (is-in ann)) ($bob (is-in bob)) ($left (collapse (match &shop $x $x))))
     (println! ($when ann $ann bob $bob left-in-the-shop $left))))
(= (is-in $who)
   (let $all (collapse (match &door (in $who) here)) (if (== (size-atom $all) 1) inside outside)))

; Ann has waited longer, and Bob's money comes first.
!(wants ann)
!(wants bob)
!(add-atom &shop ticket)
!(add-atom &shop (money bob))
!(add-atom &shop (money ann))
!(shown one-ticket)

; Ann still waits, and her money is still hers.  The next ticket is for her.
!(add-atom &shop ticket)
!(shown another-ticket)

; Now everything is there before anybody asks.  It is the same: who comes first gets it.
!(transform &door (take (in $who)) ())
!(add-atom &shop ticket)
!(add-atom &shop (money bob))
!(add-atom &shop (money ann))
!(wants ann)
!(wants bob)
!(shown everything-was-there)
