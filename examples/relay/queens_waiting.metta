; Change the order while every guard is waiting.
!(include "observations/queens_frontier.metta")
!(bind! &from (1 3 5))
!(bind! &to (1 5 3))
!(bind! &saved (path &from 2 nil ()))
!(bind! &moved (reorder &to &saved))
!(bind! &known (both-rows &from))
!(available (wake &known &saved))
!(available (wake &known &moved))

; One board is already on screen. Two other choices are waiting.
!(bind! &start (cell 1 nil))
!(bind! &partial (facts (3) &start))
!(bind! &complete (facts (1 3) &start))
!(bind! &prior (path (3 1 1) 1 &start &partial))
!(available &prior)
!(switch (1 1 3) &prior ((3 1)) &complete)
!(switch (1 1 3) &prior () &complete)

; Column 1 occurs twice at both rows. One missing guard accounts
; for four questions, even though its final decision is rejection.
!(bind! &counted (weigh (1 1 3) 2 nil &known))
!(display-count (weights (withhold &known 1 &start) &counted))
!(display-count (weights &known &counted))

; Start eight rows with no replies. Clearing 1 opens only its children.
!(bind! &game (ask-rows (8 7 6 5 4 3 2 1) 8 nil ()))
!(count (reify (row-answer &game)))
!(bind! &next (more-rows (facts (1) nil) &game))
!(count (reify (row-answer &next)))

; Withdraw a rejection and then the earlier clearance. No future
; rows have been built beneath the seven untouched first moves.
!(bind! &open-eight (ordered-rows (8 7 6 5 4 3 2 1) 8 nil ()))
!(bind! &one (facts (1) nil))
!(bind! &known-eight (union-atom &one (facts (1) &start)))
!(bind! &eight (more-rows &known-eight &open-eight))
!(count (reify (row-answer &eight)))
!(count (reify (row-answer (more-rows &one &eight))))
!(== &open-eight (more-rows () &eight))

; The rejection of 1 after 1 is before the first legal board.
; Withdrawing it prevents a reader from carrying that board forward.
!(bind! &all (both-rows (1 3)))
!(bind! &ready (ordered-rows (1 3) 2 nil &all))
!(available &ready)
!(resume-page &ready ((3 1)) &all)
!(resume-page &ready ((3 1)) (withhold &all 1 &start))
; The question itself identifies the affected path.
!(available (withdraw-guard 1 &start &ready))
