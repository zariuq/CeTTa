; Ordered answer occurrences from a generated CEK program. The query accepts
; first, (take N) or all. The budget counts source contraction frontiers,
; starting at depth zero. Each native table follows administrative frame
; transitions to their decision states. (limits FRONTIERS WORK) also sets the
; native work allowance per frontier. Answers are encoded object terms
; in breadth-first order. Only CekDone reports a value.
;
; An optional final argument (closed FACTS) supplies the entire ordered table
; of a static external provider. Each fact has the ordinary (NAME TERMS) shape.
; A contraction reads one indexed fact per positive query. Its edge carries
; the rule ordinal and the sequence of fact ordinals, including repeated uses
; of the same fact. Source order is recovered from these keys at each seed.
; (open FACTS) stops at the first queried contraction frontier with a still-open request.
;
!(import! &self "tcalc_gslt_cek.metta")
!(import! &self "gslt/execution/cek_occurrences.metta")
