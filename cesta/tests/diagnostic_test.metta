; Require a unique field for every fact used in an assertion.
(= (diag:object $text)
   (case (json:parse $text)
     (((JsonObject $pairs) (JsonObject $pairs))
      ($bad (ct:fail (ExpectedDiagnosticObject $bad $text))))))

(= (diag:field $doc $key)
   (case (json:get-all $doc $key)
     (((JsonMatchesV1 ($one)) $one)
      ($_ (ct:fail (MissingOrRepeatedField $key $doc))))))

(= (diag:fields $doc $expected)
   (foldl-atom $expected true $_ ($key $value)
     (ct:require (== (diag:field $doc $key) $value) (ExpectedField $key $value $doc))))

(= (diag:number $doc $key)
   (let* (($value (diag:field $doc $key))
          ($_check (ct:require (and (== (get-type $value) Number) (str:is-all-in digit (repr $value)))
                               (ExpectedInteger $key $doc))))
     $value))

(= (diag:one $doc)
   (case (diag:field $doc "diagnostics")
      (((JsonArray ($one)) $one)
       ($_ (ct:fail (ExpectedSingleDiagnostic $doc))))))
