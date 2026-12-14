; Three forecasts, two settled events, and a second-hand report.
; A report of a forecast supplies no additional first-hand evidence.
!(bind! &log (new-space))
!(add-atom &log (forecast alix ferry 70))
!(add-atom &log (forecast bo ferry 40))
!(add-atom &log (forecast alix train 90))
!(add-atom &log (hearsay cy alix ferry 70))
!(add-atom &log (outcome ferry on-time))
!(add-atom &log (outcome shuttle late))

; How many possible pairs? How many concern the SAME event?
(= (pairs)
   (size-atom (collapse (match &log
       (, (forecast $who $event $percent) (outcome $other $result)) 1))))
(= (settled)
   (size-atom (collapse (match &log
       (, (forecast $who $event $percent) (outcome $event $result)) 1))))
(= (audit) (counts (pairs) (settled)))

; Here each witness matters. Read the issued number and the outcome separately.
(= (evidence)
   (match &log (, (forecast $who $event $percent) (outcome $event $result))
       (checked $who $event $percent $result)))

!(audit)
!(collapse (evidence))
!(add-atom &log (outcome train late))
!(audit)
; Retract exactly Bo's forecast. Alix's two forecasts still count.
!(remove-atom &log (forecast bo ferry 40))
!(audit)
!(collapse (evidence))
