; S names only U. D collects all self-members.
; C collects those self-members containing U.
!(import! &self relay_descriptions)
!(bind! &u (quote (Collect (fn p (Same p p)))))
!(bind! &d (quote (Collect (fn p (In p p)))))
!(bind! &s (PairSet &u &u))
!(bind! &c (let $a &u (quote (Collect (fn y (Both (In y y) (In $a y)))))))

; A named exception, an inclusion, and three fresh challenges.
!(compact:separate &s EmptySet 5000)
!(compact:separate &d &u 5000)
!(compact:separate &u &d 5000)
!(compact:separate &d &s 5000)
!(compact:separate &c &s 5000)

; The sole Contains site in C requires U. The witness needs both
; the self bit and that member. Test the wrong bit, index and list.
!(compact:check-separation &c &s (Fresh True (0)) 5000)
!(compact:check-separation &c &s (Fresh False (0)) 5000)
!(compact:check-separation &c &s (Fresh True (1)) 5000)
!(compact:check-separation &c &s (Fresh True ()) 5000)
