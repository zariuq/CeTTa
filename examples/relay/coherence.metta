!(import-as! &self coherence qc)

; Same branches, distinguishable or identical records.
!(qc:basis 5 (quote ((Path out a 3 0) (Path out b 3 0))))
!(qc:basis 5 (quote ((Path out a 3 0) (Path out a 3 0))))
!(qc:check 5 (quote (((Path out a 3 0) (Path out b 3 0)))))
!(qc:check 5 (quote (((Path out a 3 0) (Path out a 3 0)))))

; Each basis state can pass separately. Their overlap can still be
; inadmissible. The relative phase here is imaginary, not real.
!(qc:check 1 (quote (((Path out a 1 0)) ((Path out a 0 1)))))
!(qc:check 5 (quote (((Path out a 4 0)) ((Path out a 0 4)))))
!(qc:check 5 (quote (((Path out a 3 0)) ((Path out a 0 4)))))
!(qc:check 1 (quote (((Path out a 1 0)) ((Path out b 0 1)))))

; Opposite contributions to one record interfere destructively.
!(qc:basis 5 (quote ((Path out a 3 0) (Path out a -3 0))))
!(qc:check 5 (quote (((Path out a 3 0) (Path out a -3 0)))))
!(qc:check 5 (quote (((Path out a 3.0 0)))))
