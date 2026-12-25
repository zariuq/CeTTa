; A candidate explains an actual interaction. Can this edition now
; be published? The two contributors and the referee are separate
; local roles; their private keys stay with those roles.
!(import! &self report)
!(import! &self report (conclusion Finding inconclusive sampled selected))
!(import! &self lists (cons nil))
!(import! &self policy (pass veto Vote))
!(import! &self care)
(: measured (Definition (Pi s Finding Vote)
   (fn s (IndG Finding (Params) (fn f Vote)
     (Cases (Case inconclusive veto)
            (Case conclusion (fn i veto))
            (Case selected (fn d (fn tail (fn rest rest))))
            (Case sampled (fn q (fn v (fn tail (fn rest pass))))))
     (Indices) s))))
(: editorial (Definition (Pi s Finding Vote) (fn s pass)))

; Use the live job and completed transcript from the experiment.
!(include "diagnosis.metta")

!(bind! &criteria (quote (cons (Pi s Finding Vote) (Ref measured)
      (cons (Pi s Finding Vote) (Ref editorial) (nil (Pi s Finding Vote))))))
!(bind! &paper (let* (($r &rows) ($p &source) ($f &rank) ($events &tape) ($gs &criteria))
     (quote (StudyReport $r $p 2 $f $events $gs))))
!(bind! &basis (report:derive &m &rows &source 2))
!(bind! &edition (let (Reviewed $body $claim) (report:prepare &m &paper &basis) $body))
!(let (Edition $s $doc $id) &edition (Result $id))

!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &central-key $k) (bind! &central $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &west-key $k) (bind! &west $a)))
!(let (Mailbox $k $a) (mail:new) (let $_ (bind! &judge-key $k) (bind! &judge $a)))
!(bind! &members ((To central &central) (To west &west) (To Referee &judge)))
!(bind! &panel (report:panel &m &paper &basis &members))
!(bind! &issue (care:delegate-of &panel))
!(bind! &alice (care:invite &panel central))
!(bind! &bob (care:invite &panel west))
!(bind! &ref (care:invite &panel Referee))
!(care:reply &central-key &alice Yes &edition)
!(care:reply &west-key &bob Yes &edition)
!(propose &issue)

; A local referee votes on the exact edition. A contributor reconsiders
; after selection. Nothing from this offer can then be published.
!(care:reply &judge-key &ref Yes &edition)
!(bind! &selected (propose &issue))
!(preview &selected)
!(care:reply &west-key &bob Withdraw &edition)
!(commit &issue &selected)
!(propose &issue)

; Repeat the review, not the measurements. Earlier votes do not count.
!(bind! &next-panel (report:panel &m &paper &basis &members))
!(bind! &fresh (care:delegate-of &next-panel))
!(propose &fresh)
!(care:reply &central-key (care:invite &next-panel central) Yes &edition)
!(care:reply &west-key (care:invite &next-panel west) Yes &edition)
!(care:reply &judge-key (care:invite &next-panel Referee) Yes &edition)
!(bind! &ticket (propose &fresh))
!(commit &fresh &ticket)
!(commit &fresh &ticket)
