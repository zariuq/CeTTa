; The order of one question must not change the next question.
!(import! &self "../../lib/tcalc_gslt_articles.metta")
!(bind! &order:session (new-state none))
!(let* (($program (signature:compile "tests/tcalc/transform_allowances.module" "Main" (some "Timed")))
        ((Typed $text $ports) $program)
        ($session (tcalc:open (typed $text $ports) "budget=4000,again=900")))
   (change-state! &order:session $session))
(= (order:ask $query $limit)
   (tcalc:command (get-state &order:session) (ask t $query $limit)))

; The early rule yields after one unit in fair search and wins in
; source order. The table keeps both results across requests.
!(test (order:ask (race ("A")) (budget 900))
       ((asked answered (terms t 1 "C" (app "@tuple" 1)) (2))))
!(test (order:ask (race ("A")) (budget 900 in-order))
       ((asked answered (terms t 3 "B" (app "@tuple" 3)) (4))))
!(test (order:ask (race ("A")) (budget 900))
       ((asked answered (terms t 5) (2))))

; A looping first rule exhausts only its ordered request.
!(test (order:ask (pick ("A")) (budget 900 in-order)) ((asked incomplete (terms t 5))))
!(test (order:ask (pick ("A")) (budget 900)) ((asked answered (terms t 5) (2))))

; The declaration names a judgment that also has a premise spelling.
!(test (order:ask ("inhabited" ("B")) (budget 900)) ((asked answered (terms t 5))))
!(test (order:ask ("inhabited" ("C")) (budget 900)) ((asked empty (terms t 5))))
