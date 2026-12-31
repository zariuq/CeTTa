; Each row gives the subject, its representation as an authored rule
; argument, and the complete list of results (empty or a singleton).
(= (scope:cases $name)
   (let* (($identity ("(Lam (lam a (Pair (Lam (lam x a)) B)))"
                        "(\"Lam\" (a. (\"Pair\" (\"Lam\" (x. a)) (\"B\"))))"))
          ($x ("(Pair (Lam (lam x x)) B)" "(\"Pair\" (\"Lam\" (x. x)) (\"B\"))"))
          ($A ("(Pair (Lam (lam x A)) B)" "(\"Pair\" (\"Lam\" (x. (\"A\"))) (\"B\"))")))
     (case $name
       (("ScopedStep"
          ((("(Both (lam a (lam b A)))" "(\"Both\" (a. (b. (\"A\"))))")
             ("(Both (lam a (lam b B)))" "(\"Both\" (lam (lam (\"B\"))))"))
           (("(Both (lam a (lam b B)))" "(\"Both\" (a. (b. (\"B\"))))") ())
           (("(Both (lam a (lam b a)))" "(\"Both\" (a. (b. a)))") ())))
        ($_ (if (or (== $name "Explicit") (== $name "Implicit"))
             (($identity (if (== $name "Explicit") () ("(Lam (lam a a))" "(\"Lam\" (lam ^0))")))
              (("(Lam (lam a (Pair (Lam (lam x x)) B)))" "(\"Lam\" (a. (\"Pair\" (\"Lam\" (x. x)) (\"B\"))))")
               ("(Lam (lam a B))" "(\"Lam\" (lam (\"B\")))"))
              (("(Lam (lam a (Pair (Lam (lam x A)) B)))" "(\"Lam\" (a. (\"Pair\" (\"Lam\" (x. (\"A\"))) (\"B\"))))")
               ("(Lam (lam a A))" "(\"Lam\" (lam (\"A\")))")))
             (($A (if (== $name "AppliedAnswer") ("B" "(\"B\")") ("A" "(\"A\")")))
              ($x (if (== $name "Named") ("B" "(\"B\")") ())))))))))

(= (scope:row (($term $_raw) $result))
   (case $result
     ((() ("(dia (rule Run) top)" $term 4 "refuted"))
      (($value $_repr) ((format-args "(dia (rule Run) (is {}))" ($value)) $term 4 "established")))))
(= (scope:run $bin $dir $program (($_term $raw) $result))
   (let* (($text (format-args "{}\n(derivations \"E\" {})\n" ($program $raw)))
          ($file (exam:save (str:concat $dir "/Scoped.tcalc") $text))
          ($lines (str:split "\n" (str:trim (exam:run $bin ("--run" $file)))))
          ($n (if (== $result ()) 0 1))
          (ok (exam:check $raw (size-atom $lines) (+ $n 1)))
          (ok (exam:check $raw (str:find (index-atom $lines $n) "(derivations complete ") 0)))
     (if (== $n 0) ok
        (let* (($edge (car-atom $lines))
               (ok (exam:check $raw (str:find $edge "(edge (prove \"E\" ") 0)))
          (exam:contains $raw $edge (format-args " ~> {} " ((index-atom $result 1))))))))

(= (scope:guard $key $program)
   (case $key
     (("LocalValue" (exam:contains $key $program "(inhabited \"E\" $!"))
      ("SharedTests" (exam:check $key (exam:count $program "(inhabited \"E\" $y)") 1))
      ("Shared" (exam:contains $key $program "(relation \"reply\" (sorts \"E\" \"E\") $y (\"Lam\""))
      ; Pair(Lam(p), n) gives p. It can be checked, but it is not chosen.
      ("ConditionalAlias" (let ok (exam:contains $key $program "(step \"E\" ")
                            (exam:check $key (exam:count $program "(inhabited (Arrow \"E\" \"E\") $!") 0)))
      ($_ (exam:contains $key $program "(inhabited (Arrow \"E\" \"E\")")))))

(= (scope:page) "tests/oslf/ScopedGuards.module")
(= (scope:questions $bin)
   (let* (($page (scope:page))
          (ok (exam:refuse $bin ("--transform" (exam:select $page "DifferentScopes")) "binder domain"))
          ((ok ok ok) (map-atom ("Explicit" "Implicit" "Named") $key
            (let* (($pair "(Pair (Lam (lam x (fvar k))) B)")
                   ($term (if (== $key "Named") $pair (format-args "(Lam (lam a {}))" ($pair)))))
              (exam:checked $bin (exam:select $page $key) () (("(dia top)" $term 4 "refuted"))))))
          ((ok ok ok) (map-atom ("LocalValue" "LocalFunction" "LocalBody") $key
            (let $term (if (== $key "LocalValue") "(Pack (lam z (Items (bag))))" "(Items (bag))")
              (exam:checked $bin (exam:select $page $key) () (("(dia (is Done))" $term 4 "established")))))))
     ok))

(= (scope:program $bin $key $prepared)
   (if (== $prepared ()) (exam:run $bin ("--transform" (exam:select (scope:page) $key)))
       (authored:program $prepared $key)))
(= (scope:all $bin $dir $prepared)
   (let* (($guards ("LocalFunction" "LocalBody" "FunctionTest" "LocalValue" "SharedTests" "Shared" "ConditionalAlias"))
          ($terms ("Explicit" "Implicit" "AppliedAnswer" "AppliedChain" "AppliedTest" "Named" "ScopedStep"))
          (ok (if (== $prepared ()) (scope:questions $bin)
                (exam:contains sorts (authored:refusal $prepared "DifferentScopes") "binder sorts")))
          ($checked (map-atom $guards $key (scope:guard $key (scope:program $bin $key $prepared))))
          (ok (exam:check guards $checked (ok ok ok ok ok ok ok)))
          ($answers (map-atom $terms $key
              (let* (($program (scope:program $bin $key $prepared))
                     ($cases (scope:cases $key))
                     ($results (map-atom $cases $row (scope:run $bin $dir $program $row)))
                     (ok (exam:check $key $results (map-atom $cases $_ ok))))
                (if (== $prepared ())
                   (exam:checked $bin (exam:select (scope:page) $key) () (map-atom $cases $row (scope:row $row)))
                   ok)))))
     (exam:check scopes $answers (ok ok ok ok ok ok ok))))
