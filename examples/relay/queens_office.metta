; A queen already sits in column 2. Try 1 before 4.
!(include "observations/queens_watch.metta")
!(bind! &b (cell 2 nil))
!(bind! &start (ordered-rows (1 4) 1 &b ()))
!(bind! &office (world:new (quote ((Open)))))
!(bind! &needs (subscriptions &start))
!(show-needs &needs)
!(bind! &reader (let ($worker) (listen-for &office &needs) $worker))
!(visit &reader 8000)

; A proof for this square authorizes sending. The receiver checks
; the proof before committing the take. A ticket can be spent once.
!(bind! &reply (send-square &office (entry 4 &b)))
!(bind! &sent (commit &reply (propose &reply)))
!(bind! &ticket (let (Page ($p) complete) (visit &reader 8000) $p))
!(bind! &accepted (receive-square &reader &ticket))
!(receive-square &reader &ticket)
!(bind! &table (let (Received $row) &accepted ($row)))
!(bind! &found (more-rows &table &start))
!(subscriptions &found)
!(available &found)

; Returning boards in order needs one more piece of evidence.
!(bind! &both (union-atom &table (facts (1) &b)))
!(bind! &all (more-rows &both &found))
!(available &all)
!(resume-page &all ((4 2)) &table)
!(show-needs (subscriptions (withdraw-guard 4 &b &found)))
