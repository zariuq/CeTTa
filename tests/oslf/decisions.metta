; A local catalog supplies every import. No path is granted by the host.
!(import! &self oslf)

(= (traffic:source)
   (("app/Steps.module" "import \"../Signals.module\" as S Module Steps { Theory Play { S.Lights Rewrites { Turn: Red ~> Green; } } theory Play }")
    ("Signals.module" "Module Signals { Theory Lights { Types { Light; } Terms { Light ::= \"Red\" | \"Green\"; } } }")))

(= (traffic:questions)
   (("(dia top)" "Red" 0) ("(dia top)" "Red" 2) ("(dia top)" "Green" 2) ("(dia top)" "Red" 2)))

!(let* (($source (traffic:source))
        ($rows (traffic:questions))
        ($predicates (oslf:predicates $source "" ()))
        (established (oslf:decide $predicates "" "(typed PredLight)" "(dia:Turn built:Green)" 0 ()))
        (refuted (oslf:decide $source "" "(dia:Turn built:Red)" "Red" 2 ()))
        (established (oslf:decide $source "" "(dia:Turn built:Green)" "Red" 2 ()))
        ((suspended established refuted established) (oslf:decide-many $source "" $rows 1 ()))
        ((suspended established refuted established) (oslf:decide-many $source "" $rows 4 ()))
        ((suspended suspended suspended suspended) (oslf:decide-many $source "" $rows 3 ((work 1))))
        (() (oslf:decide-many $source "" () 3 ()))
        (established (oslf:decide $source "" "(dia top)" "Red" 2 ()))
        (refuted (oslf:decide $source "" "(dia top)" "Green" 2 ())))
   (oslf-questions passed))
!(oslf:decide-many (traffic:source) "" (("top" "Red" 2) ("top" "Red")) 1 ())
