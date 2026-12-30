; A field is text, a named block of text, or a concatenation. Keep the
; two judgments separate because one name occurs in both tables.
!(import! &self "ownership_test.metta")
!(import! &self "ownership/core.metta")

(= (oc:resolve $part $seen)
   (case (get-metatype $part)
      ((Grounded (if (== (get-type $part) String) $part (ct:fail (ExpectedText $part))))
       (Expression (str:join "" (map-atom $part $item (oc:resolve $item $seen))))
       (Symbol
         (if (ct:member $part $seen) (ct:fail (CyclicFragment $part $seen))
           (case (collapse (match &self (OwnershipText $part $value) $value))
             ((($one) (oc:resolve $one (cons-atom $part $seen)))
              ($_ (ct:fail (MissingOrRepeatedFragment $part)))))))
       ($_ (ct:fail (BadFragment $part))))))
(= (oc:heap-c) (oc:resolve HEAP_C ()))
(= (oc:heap-contract) (oc:resolve HEAP_CONTRACT ()))

(= (oc:rows $entries)
   (let* (($names (map-atom $entries $row (car-atom $row)))
          ($_unique (ct:require (== (size-atom $names) (size-atom (list:unique $names))) DuplicateCase)))
      (map-atom $entries $row (map-atom $row $field (oc:resolve $field ())))))
(= (oc:positive)
   (oc:rows (collapse (match &self (OwnershipAccept $name $body $contract)
                                    ($name $body $contract)))))
(= (oc:negative)
   (oc:rows (collapse (match &self (OwnershipRefuse $name $body $contract $why)
                                    ($name $body $contract $why)))))

(= (oc:find $rows $name)
   (case (filter-atom $rows $row (== (car-atom $row) $name))
     ((($one) $one)
      ($_ (ct:fail (MissingOrRepeatedCase $name))))))
