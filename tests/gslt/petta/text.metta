; What the program of a definition looks like.
!(import! &self (library gslt_petta))
(= (shown $program) (let $text (gslt:metta-text $program) (println! $text)))
!(shown (gslt:to-metta "tests/gslt/petta/SmallPeTTa.module" "Small" LNil))
!(shown (gslt:to-metta "tests/tcalc/modules/gslt/FullLambda.module" "FullLambda" LNil))
!(shown (gslt:checker-in-metta "langdef/mm0/MM0Logic.module" "MM0" LNil))
