; A host definition for ask would rewrite the clause language's own ask terms.
; The guest compiler and its data constructors live together in a fresh space.
(= (ask $relation $input $output) host-result)
!(bind! &guest-compiler (new-space))
!(import! &guest-compiler "../../../../lib/tcalc_gslt_cek_occurrences.metta")
!(ask instantiate input output)
!(metta (tcalc:cek-answers all 3 "tests/tcalc/modules/cek/SharedLambdaBody.module" "" LNil
   (evaluation (values "Ok" "Lam")) "Term" "\"Agree\"(\"Lam\"(^x.x),\"Lam\"(^y.y),\"Ok\")") %Undefined% &guest-compiler)
