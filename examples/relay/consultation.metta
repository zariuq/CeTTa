; A scientist proposes a distinguishing experiment. The participant
; keeps the offer and can withdraw it until delivery.
!(import! &self study)
!(import! &self study (reported))
!(import! &self consult)

; Draw a fair bit once, then keep it. The repeated rows are deliberate.
(Edge early start read 0 zero)
(Edge early start read 1 one)
(Edge early zero read 0 zero)
(Edge early zero read 0 zero)
(Edge early one read 1 one)
(Edge early one read 1 one)

; Draw afresh on each read.
(Edge late start read 0 start)
(Edge late start read 1 start)


(: approved (Definition Nat zero))
; The same path will be visited twice. One response is insufficient.
!(bind! &trial (study:design (study:plan) 2 early late (quote (read)) 3))
!(study:describe &trial)
!(bind! &j (study:run &trial))
!(bind! &q1 (take &j 2))
!(bind! &yes (quote (Has (Refl zero) (Id Nat (Ref approved) zero))))
!(bind! &a (consult:offer &q1 north (quote (reported zero zero)) &yes))
!(consult:describe &q1)
!(consult:state &a)
!(consult:offer &q1 north (quote (reported (succ zero) zero)) &yes)
!(consult:submit &j &q1 (consult:letter &a))
!(bind! &selected (take &j 2))
!(consult:describe &selected)
!(consult:state &a)
!(consult:decide &j &selected Continue)
!(bind! &first (take &j 1))
!(let (Page $events more) &first (study:assess &trial $events))
!(bind! &q2 (take &j 2))
!(consult:describe &q2)

; Selection is not delivery. A withdrawal wins over an earlier offer.
!(bind! &b (consult:offer &q2 north (quote (reported zero (succ zero))) &yes))
!(consult:submit &j &q2 (consult:letter &b))
!(bind! &sel2 (take &j 2))
!(consult:describe &sel2)
!(consult:withdraw &b)
!(consult:decide &j &sel2 Continue)
!(bind! &retry (take &j 2))
!(consult:describe &retry)
!(consult:state &b)

; Fresh invitation for the second visit only. The first is not repeated.
!(bind! &c (consult:offer &retry north (quote (reported zero (succ zero))) &yes))
!(consult:submit &j &retry (consult:letter &c))
!(bind! &sel3 (take &j 2))
!(consult:decide &j &sel3 Continue)

!(bind! &final (take &j 3))
!(let (Page ($o (Finished $x $events)) complete) &final (study:assess &trial $events))
!(consult:state &b)
!(take &j 1)

; Without another measurement the observation history still fits.
; Alter one transition count: equal ticket widths no longer hold.
!(add-atom &self (Edge late start read 1 start))
!(let (Page ($o (Finished $x $events)) complete) &final (study:assess &trial $events))
