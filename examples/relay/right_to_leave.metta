; What makes a bond free is not how often its members agree, but what
; each of them could do. Two people, and acts that are chosen at the same
; time. All that is claimed about them is shown by a certificate.
!(import! &self bonds)

; Two houses with the same past. In both, the two have stayed together,
; and in both each can say "go". Only what comes of it differs.
(= (houses) (fn p (fn s (stay go))))
(= (open-house) (Arena (ann bo) (together apart) (houses)
   (fn s (fn acts (if (== s apart) apart (if (bonds:member go acts) apart together))))))
(= (locked-house) (Arena (ann bo) (together apart) (houses)
   (fn s (fn acts (if (== s apart) apart (if (== acts (go go)) apart together))))))
(= (next (Arena $people $states $acts $step) $state $chosen) (($step $state) $chosen))
(= (lives $house $days)
   (foldl-atom $days (together) $past $acts
     (union-atom $past ((next $house (index-atom $past (- (size-atom $past) 1)) $acts)))))
(= (years) ((stay stay) (stay stay) (stay stay)))
!(== (lives (open-house) (years)) (lives (locked-house) (years)))
; An allowed step shows the difference: ann says "go".
!(lives (open-house) (union-atom (years) ((go stay))))
!(lives (locked-house) (union-atom (years) ((go stay))))
; What ann can bring about alone, whatever bo does, with the evidence.
(= (apart) (fn s (== s apart)))
!(bonds:forces (open-house) (ann) (apart) together)
!(bonds:forces (locked-house) (ann) (apart) together)
!(bonds:check (locked-house) (ann) (apart) together (Kept together))

; An agreement that can be ended. A proposal needs an answer. Whoever is
; not content can say so, and then both can put it right, or one leaves.
; The lamp that ann has promised to carry does not vanish when she
; leaves: it stands open until somebody takes it, and nobody has to.
; To come back needs a new proposal and a new yes.
(= (states) (apart asked together strained lamp-open lamp-taken))
(= (choices) (fn p (fn s
   (case s ((apart (wait ask)) (asked (wait yes no)) (together (stay speak leave)) (strained (stay mend leave))
            (lamp-open (wait take)) (lamp-taken (wait ask)))))))
(= (becomes) (fn s (fn acts
   (case s
     ((apart (if (bonds:member ask acts) asked apart))
      (asked (if (bonds:member no acts) apart (if (== acts (yes yes)) together asked)))
      (together (if (bonds:member leave acts) lamp-open (if (bonds:member speak acts) strained together)))
      (strained (if (bonds:member leave acts) lamp-open (if (== acts (mend mend)) together strained)))
      (lamp-open (if (bonds:member take acts) lamp-taken lamp-open))
      (lamp-taken (if (bonds:member ask acts) asked lamp-taken)))))))
(= (agreement) (Arena (ann bo) (states) (choices) (becomes)))
(= (is $x) (fn s (== s $x)))
(= (free-of-it) (fn s (bonds:member s (apart lamp-open lamp-taken))))
(= (can $group $goal $from) (car-atom (bonds:forces (agreement) $group $goal $from)))
; Each can leave alone. Neither can bind the other. Both can agree, mend
; what is strained, and do so again and again.
!((can (ann) (free-of-it) together) (can (bo) (free-of-it) strained))
!((can (ann) (is together) apart) (can (bo) (is together) apart) (can (ann bo) (is together) apart))
!((can (ann) (is together) strained) (can (ann bo) (is together) strained))
!(bonds:again (agreement) (ann bo) (is together) strained)
; Each of them can take the lamp up, but nothing makes it sure that
; somebody does.
!((can (bo) (is lamp-taken) lamp-open) (bonds:forces (agreement) () (is lamp-taken) lamp-open))
; Being left can always happen: to stay together is not in one's power.
!((can (ann) (fn s False) together) (car-atom (bonds:again (agreement) (ann) (is together) together))
  (car-atom (bonds:again (agreement) (ann bo) (is together) together)))
