; A replacement keeps the old atom's place, even when it joins a different
; relation. Taking by the new head must see both sides of that place.
!(import! &self waiting)
!(bind! &s (new-space))
!(add-atom &s (job 1))
!(add-atom &s (pending 2))
!(add-atom &s (job 3))
!(__cetta_lib_space_replace_first &s (pending 2) (job 2))
!(await (transform &s (take (job $n)) (println! (first-job $n))))
!(let $rest (collapse (transform &s (take (job $n)) $n)) (println! (rest $rest)))
