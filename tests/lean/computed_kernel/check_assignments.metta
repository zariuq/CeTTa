; A scope crossing two batch boundaries. The outside binding is Prop,
; the next one is Type, and a later domain refers to the first of them.
; The final expression uses the oldest slot and ignores the middle.
!(import! &self "../../../lib/lean_session.metta")
!(import! &self fs)
!(import! &self integer)
!(import! &self str)
!(import! &self system)
!(bind! &program (new-state ""))
!(let* (((cons $path $_args) (system:args))
        ($text (checker:definition (str:concat $path ""))))
   (change-state! &program $text))
!(lean-session:use-reader "json")

(= (prefix-rows)
   ("{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}"
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"result\"}}"
    "{\"il\":1,\"succ\":0}"
    "{\"il\":2,\"succ\":1}"
    "{\"ie\":0,\"sort\":0}"
    "{\"ie\":1,\"sort\":1}"
    "{\"ie\":2,\"sort\":2}"
    "{\"ie\":3,\"bvar\":0}"
    "{\"ie\":4,\"bvar\":1}"
    "{\"ie\":5,\"bvar\":129}"
    "{\"ie\":6,\"bvar\":128}"
    "{\"ie\":7,\"bvar\":130}"
    "{\"ie\":8,\"forallE\":{\"binderInfo\":\"default\",\"name\":0,\"type\":0,\"body\":3}}"))
(= (domain-value $i $change)
   (case $i
     ((2 (4 8))
      (65 (if (== $change Unused) (1 1) (2 1)))
      (129 (1 6))
      ($_ (if (== (% $i 2) 0) (1 0) (2 1))))))
(= (chain-rows $n $body $change)
   (if (== $n 0)
       ("{\"def\":{\"all\":[1],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":1,\"value\":138}}")
       (let* (($id (- 139 $n)) ($i (- $n 1)) (($t $v) (domain-value $i $change))
              ($row (str:join "" ("{\"ie\":" (integer:digits $id 10) ",\"letE\":{\"body\":"
                   (integer:digits $body 10) ",\"name\":0,\"nondep\":false,\"type\":"
                   (integer:digits $t 10) ",\"value\":" (integer:digits $v 10) "}}")))
              ($more (chain-rows $i $id $change)))
         (cons $row $more))))
(= (assignment-case $body $change)
   (let* (($lines (union-atom (prefix-rows) (chain-rows 130 $body $change)))
          ((Checked $answer $_asked $_computed (axioms ()) (aside ()))
           (lean-session:check-by Session (get-state &program) (Lines $lines))))
     (case $answer
       (((Invalid 0 $line (TypeMismatch (Assignment $_id))) (Mismatch $line))
        ((Invalid 0 $line $_why) (Invalid $line))
        ($_ $answer)))))
!(test (assignment-case 5 Good) (Stated 1))
!(test (get-state &assignment:next) 130)
!(test (assignment-case 5 Unused) (Mismatch 144))
!(test (assignment-case 6 Good) (Invalid 144))
!(test (assignment-case 7 Good) (Invalid 144))
; Two distinct declarations can name the very same value. The second
; scope starts after the released rows of the first.
!(test (let* (($suffix ("{\"in\":2,\"str\":{\"pre\":0,\"str\":\"again\"}}"
                       "{\"def\":{\"all\":[2],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":1,\"value\":138}}"))
              ($rows (union-atom (prefix-rows) (chain-rows 130 5 Good)))
              ((Checked $answer $_asked $_computed (axioms ()) (aside ()))
               (lean-session:check-by Session (get-state &program) (Lines (union-atom $rows $suffix)))))
         ($answer (get-state &assignment:next)))
       ((Stated 2) 260))
