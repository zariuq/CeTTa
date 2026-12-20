; Reading the records of a file, and what a declaration needs to be accepted.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (A) (Const ("A") ()))
(= (a) (Const ("a") ()))
(= (line $e) (typed () $e))
(= (record $pairs) (kernel:hear (Record (JsonObject $pairs))))
(= (object $pairs) (JsonObject $pairs))
!(assume ("A") 0 (Sort (Succ Zero)))
; There is one line now, so a variable could stand for its number only.
!(refused "a message with a variable" (collapse (step (Symm $i))))
!(assume ("a") 0 (A))
!(assume ("b") 0 (A))
!(assume ("P") 0 (Sort Zero))
!(assume ("p") 0 (Const ("P") ()))
!(change-state! &a-id (term (a)))
(= (a-id) (get-state &a-id))

; ---- Records of names, levels and terms. The numbers from 5000 on are new.
(= (pair-of $k $x) (JsonPair $k $x))
!(answers "a name"
  (collapse (record ((JsonPair "in" 5000) (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "new"))))))) Stored)
!(answers "its keys in another order"
  (collapse (record ((JsonPair "str" (JsonObject ((JsonPair "str" "newer") (JsonPair "pre" 0)))) (JsonPair "in" 5001)))) Stored)
!(refused "a number that is taken"
  (collapse (record ((JsonPair "in" 5000) (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "other"))))))))
!(refused "a number below zero"
  (collapse (record ((JsonPair "in" -1) (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "other"))))))))
!(refused "a name below one that is not there"
  (collapse (record ((JsonPair "in" 5002) (JsonPair "str" (JsonObject ((JsonPair "pre" 4999) (JsonPair "str" "x"))))))))
!(refused "a key missing" (collapse (record ((JsonPair "in" 5002) (JsonPair "str" (JsonObject ((JsonPair "pre" 0))))))))
!(refused "a key too many"
  (collapse (record ((JsonPair "in" 5002)
                     (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "x") (JsonPair "more" 0))))))))
!(refused "a key twice"
  (collapse (record ((JsonPair "in" 5002)
                     (JsonPair "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" "x") (JsonPair "str" "y"))))))))
!(refused "a numeric part below zero"
  (collapse (record ((JsonPair "in" 5002) (JsonPair "num" (JsonObject ((JsonPair "i" -1) (JsonPair "pre" 0))))))))
!(refused "a term in the table of names" (collapse (record ((JsonPair "in" 5002) (JsonPair "bvar" 0)))))
!(refused "a level in the table of terms" (collapse (record ((JsonPair "ie" 5002) (JsonPair "succ" 0)))))
!(refused "a record of nothing known" (collapse (record ((JsonPair "ie" 5002) (JsonPair "magic" 0)))))
!(refused "a maximum of three levels"
  (collapse (record ((JsonPair "il" 5002) (JsonPair "max" (JsonArray (0 0 0)))))))
!(refused "the same for the other maximum"
  (collapse (record ((JsonPair "il" 5002) (JsonPair "imax" (JsonArray (0 0 0)))))))
; What is no natural number is not read, and is no fault either.
!(refused "a half" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" 0.5)))))
!(refused "a number with a point" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" 0.0)))))
!(refused "a text in the place of a number" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" "0")))))
!(refused "a word in the place of a number" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" zero)))))
!(refused "a truth value in the place of a number" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" true)))))
!(refused "a list in the place of a number" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" (0))))))
!(refused "a text for the number of the record" (collapse (record ((JsonPair "ie" "5002") (JsonPair "bvar" 0)))))
!(refused "a variable below zero" (collapse (record ((JsonPair "ie" 5002) (JsonPair "bvar" -1)))))
!(refused "a numeral below zero" (collapse (record ((JsonPair "ie" 5002) (JsonPair "natVal" -1)))))
!(refused "a string with a code below zero" (collapse (record ((JsonPair "ie" 5002) (JsonPair "strVal" (97 -1))))))
!(refused "a string with half a character" (collapse (record ((JsonPair "ie" 5002) (JsonPair "strVal" (55300))))))
!(refused "a field below zero"
  (collapse (record ((JsonPair "ie" 5002)
                     (JsonPair "proj" (JsonObject ((JsonPair "idx" -1) (JsonPair "struct" (a-id)) (JsonPair "typeName" 0))))))))
!(answers "data of other tools say nothing"
  (collapse (record ((JsonPair "ie" 5003) (JsonPair "mdata" (JsonObject ((JsonPair "expr" (a-id)))))))) Stored)
!(holds "the term is the same" (collapse (== (kernel:at "ie" 5003) (known (a)))))

; ---- Declarations with their universe parameters. FIELDS are made from numbers of the file.
(= (axiom-with $name $params $type)
   (let* (($n (name ($name))) ($i (term $type)))
     (declare "axiom" ((JsonPair "isUnsafe" false) (JsonPair "levelParams" (JsonArray $params)) (JsonPair "name" $n)
                       (JsonPair "type" $i)))))
(= (u) (parameter 0))
(= (v) (parameter 1))
!(refused "a parameter twice" (collapse (let $u (u) (axiom-with "x1" ($u $u) (Sort Zero)))))
!(refused "a later parameter twice" (collapse (let* (($u (u)) ($v (v))) (axiom-with "x1" ($u $v $v) (Sort Zero)))))
!(refused "a parameter that is not declared" (collapse (let $u (u) (axiom-with "x1" ($u) (Sort (Param 1))))))
!(refused "a loose variable" (collapse (axiom-with "x1" () 0)))
!(refused "one below a binder" (collapse (axiom-with "x1" () (Pi (A) 1))))

; ---- One declaration after the other. FRESH is asked for and then proved.
!(refused "the end before the proof"
  (collapse (let* (($_goal (axiom-record ("x2") 0 (A))) ($found (collapse (kernel:hear End)))
                   ($_accepted (kernel:hear (Proof (line (A)) () ()))))
              (if (== $found ()) (empty) ended))))
!(refused "a declaration before the last one is proved"
  (collapse (let* (($_goal (axiom-record ("x3") 0 (A))) ($found (collapse (axiom-record ("x4") 0 (A))))
                   ($_accepted (kernel:hear (Proof (line (A)) () ()))))
              (if (== $found ()) (empty) declared))))
!(answers "the rest of the file goes on" (collapse (assume ("x4") 0 (A))) Accepted)

; A wrong proof is refused, and the right one is accepted afterwards.
(= (proof-of $goal $wrong $right)
   (let* (($_goal $goal) ($found (collapse (kernel:hear $wrong))) ($verdict (kernel:hear $right)))
     (Pair $found $verdict)))
(= (def $c $t $v) (value-record "def" ($c) 0 $t $v))
(= (thm $c $t $v) (value-record "thm" ($c) 0 $t $v))
(= (value $j) (Proof (line (A)) $j ()))
!(answers "a value of another type"
  (collapse (let* (($goal (def "y1" (A) (a))) ($i (line (Const ("p") ()))) ($j (line (a)))) (proof-of $goal (value $i) (value $j))))
  (Pair () Accepted))
!(answers "the line of another element"
  (collapse (let* (($goal (def "y2" (A) (a))) ($i (line (Const ("b") ()))) ($j (line (a)))) (proof-of $goal (value $i) (value $j))))
  (Pair () Accepted))
!(answers "an equation from the value"
  (collapse (let* (($_goal (def "y3" (A) (Const ("y2") ()))) ($i (step (Equation (name ("y2")) 0 ()))))
              (kernel:hear (value $i)))) Accepted)
!(answers "an equation to the value"
  (collapse (let* (($goal (def "y4" (A) (a))) ($i (step (Equation (name ("y2")) 0 ()))) ($j (line (a))))
              (proof-of $goal (value $i) (value $j)))) (Pair () Accepted))
; c = c : A through a function of a variable for a proof: the line rests on this variable.
(= (through $c $h-type)
   (let* (($i (line $c)) ($h (step (Var 0 $h-type))) ($k (step (Beta ($h) $i ($h)))))
     (step (Trans (step (Symm $k)) $k))))
!(answers "a value that rests on an assumption"
  (collapse (let* (($goal (def "y5" (A) (a))) ($i (through (a) (line (Const ("P") ())))) ($j (line (a))))
              (proof-of $goal (value $i) (value $j)))) (Pair () Accepted))
!(answers "a theorem about data"
  (collapse (let* (($goal (thm "z1" (A) (a))) ($i (line (A))) ($j (line (a)))) (collapse (kernel:hear (Proof $i $j ())))))
  ())
!(summary records)
