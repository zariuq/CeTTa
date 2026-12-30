!(include "shared_frontier.metta")
!(import! &self history)
; Retain the second request. Discarding the first continuation
; still preserves the observations and their parent edges.
!(bind! &selected (open:retain ((succ zero)) &record))
!(bind! &revised (open:repair &right &selected))
!(Same (== (history:graph &record) (history:graph &selected))
       (== (reify (open:rows &record)) (reify (open:rows &selected)))
       (== &revised (open:retain ((succ zero)) &repaired)))
; The first answer now changes too. Its missing code is reported.
!(bind! &both ((zero zero) ((succ zero) (succ zero))))
!(open:rows (open:repair &both &selected))
; Keeping the first continuation suffices when both replies change.
; Its new program asks the second question afresh.
!(let* (($first (open:retain (zero) &record))
        ($fixed (open:repair &both $first))
        ($new (open:save &both (reading))))
   (Earlier (== $fixed (open:retain (zero) $new))
            (== (reify (open:rows $fixed)) (reify (open:run &both (reading))))))
; A sibling independent of the discarded continuation still answers.
!(open:rows (open:repair &right (open:retain () &record)))
!(open:retain (zero) &selected)

; The answer bag only needs a question at a withdrawal. The code to
; resume it is a separate matter. Reinstating an old reply works again.
!(bind! &small (open:save &left (reading) ()))
!(open:view &base &small)
!(open:view () &small)
!(open:view &right &small)
!(open:view &right &selected)
!(== (open:repair &left (open:repair &right &small)) &small)
