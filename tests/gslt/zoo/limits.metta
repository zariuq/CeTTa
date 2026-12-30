; Only send the two unstratified theories to the Transform compiler.
; An open search for a negative premise cannot establish an empty bag.
!(import! &self "trials.metta")

(= (zoo:lower "transform" $path $name)
   (case (gslt:compile-transform $path $name LNil)
     (((Compiled $_rules $_frames $_text) compiled) ($other $other))))
(= (zoo:lower "equations" $path $name)
   (case (gslt:to-metta $path $name LNil)
     (((MeTTa $_count $_text) compiled) ($other $other))))

(= (zoo:boundary ($route $name $expected))
   (let $result (zoo:one $name (collapse (zoo:lower $route (zoo:path "Limits") $name)))
     (if (== $result $expected)
         pass
         (zoo:fail ($route $name expected $expected got $result)))))

(= (zoo:limits)
   (let $cycle "a judgment after not leads back to the one that asks"
     (("transform" "Flip" compiled)
      ("transform" "Mirror" compiled)
      ("transform" "Shadow" compiled)
      ("transform" "Liar" (gslt:invalid $cycle ("Sentence" "same")))
      ("transform" "Circle" (gslt:invalid $cycle ("Copy" "other")))
      ("equations" "Projections" compiled)
      ("equations" "Collapse" (gslt:invalid "two laws may give this constructor different values" "\"Pair\""))
      ("equations" "Ordinary" compiled)
      ("equations" "Quicksand"
        (gslt:invalid "a variable is applied to other terms than the binders around it"
          ("Invert" (LCons (form (LCons (token "\"Ok\"") LNil)) LNil)))))))

!(let* (($rows (zoo:limits))
        ($checks (map-atom $rows $row (zoo:one $row (collapse (zoo:boundary $row)))))
        ($n (zoo:coverage limits $rows $checks)))
   (println! (PASS limits $n)))
