(= (gslt:unused-binder-name $name $scope)
   (if (gslt:member $name $scope)
       (gslt:unused-binder-name (format-args "{}_" ($name)) $scope)
       $name))

(= (gslt:argument-types LNil) LNil)
(= (gslt:argument-types (LCons $param $params))
   (let (some $type) (gslt:parameter-type $param)
     (LCons $type (gslt:argument-types $params))))

(= (gslt:conversion-formals LNil $i $taken) LNil)
(= (gslt:conversion-formals (LCons $type $rest) $i $taken)
   (let $name (gslt:unused-binder-name (format-args "index{}" ($i)) $taken)
     (LCons ($name $type) (gslt:conversion-formals $rest (+ $i 1) (LCons $name $taken)))))

(= (gslt:indexed-types LNil) LNil)
(= (gslt:indexed-types (LCons $type $rest)) (LCons (gslt:indexed-type $type) (gslt:indexed-types $rest)))
