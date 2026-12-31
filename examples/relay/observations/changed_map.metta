!(include "paired_maps.metta")

; The two branches start alike. The eastern map predicts 7 at 3.
!(bind! &first (learn:study &programs &trials matches-map (By instrument)))
!(request &first Comparisons)
!(chosen (request &first (Why (seed west))))
!(bind! &original (let (Selected $m) (request &first (At (seed west))) $m))
!(bind! &world (let $m &original (world:recorded (quote ((Samples (seed west)) (Slot 3) (Using $m))))))
!(bind! &old (prepare-east &world &first 3))
!(summary &old)

; Change only the east program. It still passes its test at 1.
; The old proposal loses its station. The new one predicts 5.
!(bind! &second (request &first (replace-east &typed-checked &original)))
!(request &second Comparisons)
!(chosen (request &second (Why (seed west))))
!(bind! &replacement (let (Selected $m) (request &second (At (seed west))) $m))
!(replace-program &world &original &replacement)
!(let (Proposal $_m $_claim $job $_g $_ticket) &old
    (Earlier (publish &old) (work:cancel $job)))
!(bind! &new (prepare-east &world &second 3))
!(summary &new)
!(publish-east &world &second &new)
!(let (Proposal $_m $_claim $job $_g $_ticket) &new (work:cancel $job))
!(filter-atom (world:facts &world) $row (not (== (car-atom $row) Using)))
!(request &first Close)
!(request &second (At (seed west)))
!(request &second Close)
