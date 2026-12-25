; Maps between theories whose rules leave the rest of a collection open.
; The image of a rule has to be proved for every rest at once. By steps
; the image of a rewrite is one step, by paths it can be several.
!(import! &self "../../lib/tcalc_gslt_family.metta")

(= (maps:at $theory) ("tests/tcalc/rest_maps.module" $theory))
(= (maps:same) (interpret (sorts) (operators) (judgments)))
(= (maps:check steps $from $to)
   (gslt:check-transform-map (maps:at $from) (maps:at $to) LNil (maps:same) "budget=32000"))
(= (maps:check paths $from $to)
   (gslt:check-transform-path-map (maps:at $from) (maps:at $to) LNil (maps:same) "budget=32000"))
(= (maps:answer (TheoryMapWitnesses $a $b $c $d)) map)
(= (maps:answer (TransportPending $phase $reason)) no-map)

(= (maps:all () $count $right) (maps $count as-expected $right))
(= (maps:all $rows $count $right)
   (let* ((($row $more) (decons-atom $rows)) (($by $from $to $want) $row) ($answer (maps:answer (maps:check $by $from $to))))
     (if (== $answer $want) (maps:all $more (+ $count 1) (+ $right 1))
       (let $_ (println! (unexpected $row $answer)) (maps:all $more (+ $count 1) $right)))))

!(println! (maps:all (
  (steps "One" "One" map)
  (steps "One" "Two" no-map)
  (paths "One" "Two" map)
  (paths "One" "NoEnd" no-map)
  (paths "One" "OnlyWithA" no-map)
  (steps "OnlyWithA" "One" map)
  (steps "Member" "MemberTwo" no-map)
  (paths "Member" "MemberTwo" map)
  (paths "Member" "MemberLost" no-map)) 0 0))
!(println! (maps:all (
  (steps "Direct" "Around" map)
  (steps "Direct" "Half" no-map)
  (steps "DirectA" "Direct" map)
  (steps "Direct" "DirectA" no-map)
  (steps "DirectA" "AroundA" map)
  (steps "DirectA" "TwiceA" no-map)
  (steps "TwiceA" "DirectA" map)
  (steps "DirectL" "AroundL" map)
  (steps "DirectS" "AroundS" map)
  (steps "AroundS" "DirectS" no-map)) 0 0))
