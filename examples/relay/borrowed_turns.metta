; One task may ask another to work. A visit can reach through the
; request without promising that the inner computation will finish.
(= (silence) (silence))
!(bind! &radio (work:live (silence)))
!(bind! &listen (work:live (take &radio 1)))
!(bind! &desk (work:live (amb (take &listen 1) ready)))
!(take &desk 2 (Dispatches tree 80))
!(work:view &desk)
!(work:cancel &desk)
!(work:cancel &listen)
!(work:cancel &radio)

; The observer borrows a reader. The reader borrows an instrument.
; Two observations precede revocation. A further operation would
; record a sample, but the observer may no longer ask for it.
!(bind! &hall (world:recorded (quote ((Active)))))
!(bind! &pass (world:grant &hall (quote (Rule (read (Active)) (,)))))
!(bind! &ticket (propose &pass))
!(preview &ticket)
!(bind! &instrument
   (work:live
     (amb reading reading
          (let* (($n (+ 1 4)) ($_ (world:revoke &hall &pass))
                 ($_ (add-atom &self (sample $n)))) measured))))
!(bind! &reader (work:live (take &instrument 3)))
!(bind! &observer (work:live (take &reader 1)))
!(work:watch &observer &pass &ticket)
!(take &observer 1 (Dispatches tree 100))
!(count (reify (match &self (sample $x) $x)))

; Only the observer was revoked. Its stopped request did not consume
; the reader's page. The independent owner explicitly continues it.
!(take &reader 1 (Dispatches tree 100))
!(match &self (sample $x) $x)
!(take &observer 1)
