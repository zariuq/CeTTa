; A study remembers the matches that supplied its comparisons.
; Both batches read the same Space under different keys.
!(import! &self learn)
!(bind! &readings (new-space))
!(add-atom &readings (Value a First 1))
!(add-atom &readings (Value a Next 2))
!(add-atom &readings (Value b First 2))
!(add-atom &readings (Value b Next 3))
(= (judge $m (Seen $p $expect)) (match &readings (Value $m $p $v) (== $v $expect)))
(= (test $x $q) (let (Ready $ask) $x ($ask $q)))
!(bind! &seed (quote ((Trial (Given east) (Seen First 2)))))
!(bind! &later (quote ((Trial (Given west) (Seen Next 3)))))

; Start one study in two stages and another with all the data.
!(bind! &base (learn:study (a b) &seed judge))
!(bind! &both (learn:study (a b) (union-atom &seed &later) judge))
!(bind! &grown (test &base (More &later)))
!(test &grown (Why (east west)))

; This new answer affects only the second experiment. Neither
; full table is current. The first batch can still be reused.
!(add-atom &readings (Value a Next 3))
!(test &both (At (east)))
!(test &grown (At (east)))
!(test &base (At (east)))

; Rebuild just the extension. The two answers for a leave it
; unresolved at west. East still excludes a outright.
!(bind! &refresh (test &base (More &later)))
!(test &refresh (At (west)))
!(test &refresh (At (east west)))

; A new answer to First invalidates the borrowed result too.
!(add-atom &readings (Value b First 3))
!(test &refresh (At (east west)))
!(test &base (More &later))
!(test &refresh Close)
!(test &grown Close)
!(test &both Close)
!(test &base Close)
