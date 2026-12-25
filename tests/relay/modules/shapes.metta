; This file and area.metta are one module and use each other's names.
(= (shapes:square $n) (Square $n))
(= (shapes:twice $s) (+ (shapes:area $s) (shapes:area $s)))
(: shapes:Unit Shape)
