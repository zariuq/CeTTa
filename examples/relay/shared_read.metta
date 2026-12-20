; Can the members of a group use the same sample at the same time?
!(import! &self relay_waves)
!(bind! &read (quote (Action test ((Job)) ((Sample)) ((Report)))))
!(bind! &loan (quote (Action test ((Job) (Sample)) () ((Report) (Sample)))))
!(bind! &one (quote ((Job) (Sample))))

; In isolation both experiments return the sample and a report.
!(wave:run &one () &read)
!(wave:run &one () &loan)

; A second experimenter needs the same sample at that instant.
!(wave:run &one (quote ((Sample))) &read)
!(wave:run &one (quote ((Sample))) &loan)
!(wave:run (cons-atom (quote (Sample)) &one) (quote ((Sample))) &loan)

; The comparison is directed. Find the experiment using counts,
; then run the proposed witnesses in fresh Spaces.
!(bind! &readers (cons-atom &read ()))
!(bind! &borrowers (cons-atom &loan ()))
!(bind! &test (wave:cover &readers &borrowers))
!(bind! &receipt (wave:cover &borrowers &readers))
!(let $t &test $t)
!(let $r &receipt $r)
!(wave:replay &readers &borrowers &test)
!(wave:replay &borrowers &readers &receipt)
!(wave:replay &readers &borrowers &receipt)

; Two different paths may share a certificate of possibility.
; That certificate does not preserve their number.
!(wave:cover (cons-atom &loan &readers) &readers)

; Resource identity can depend on lexical binding.
!(bind! &fns (quote ((Action apply ((fn x x)) () ()))))
!(wave:cover &fns (quote ((Action apply ((fn y y)) () ()))))
!(wave:cover &fns (quote ((Action apply ((fn y (succ y))) () ()))))
