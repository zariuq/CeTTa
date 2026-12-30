; Records of theorems of HOL Light, checked by the program that is computed from the definition of HOL Light's logic.
; Nothing else says that a proof is right. Run it in its own directory, with the file of the program as its first
; argument.
;
; small.txt is a right record of the theorems of small.ml, and parts.txt has the same theorems, in a new part after
; every two lemmas. Both were made from inferences.txt, which has what HOL Light's kernel does for small.ml. axioms.txt
; is that of axioms.ml: the three axioms and all that they mention. For (WHAT VERDICT OLD NEW) the text OLD, which
; stands there once, is replaced by NEW. So a wrong record differs in one place from a right one. The last line of a
; record says how many lines stand before it: (WHAT VERDICT END LINES) puts these lines in front of it in small.txt and
; changes the number.
!(import! &self fs)
!(import! &self str)
!(import! &self system)
!(import! &self "../../../lib/hol_light_session.metta")
!(bind! &definition (new-state ""))
!(let* (((cons $argument $_more) (system:args)) ($path (checker:text $argument)) ($text (checker:definition $path)))
   (change-state! &definition $text))
; The lines are cut at their signs. That they are read by their grammar with the same result is tested at the end.
!(hol-session:use-reader "lines")
(= (checked $source) (let $definition (get-state &definition) (hol-session:check-by $definition $source)))
!(test (checked (File "small.txt"))
       (Checked (Accepted 115) (asked 24) (theorems 17)
         (axioms ("ETA_AX")) (definitions 4) (type-definitions 4) (declared ())))
!(test (checked (File "parts.txt"))
       (Checked (Accepted 193) (asked 24) (theorems 17)
         (axioms ("ETA_AX")) (definitions 4) (type-definitions 4) (declared ())))
!(test (checked (File "axioms.txt"))
       (Checked (Accepted 84) (asked 12) (theorems 3) (axioms ("ETA_AX" "SELECT_AX" "INFINITY_AX"))
         (definitions 9) (type-definitions 0) (declared ("constant @" "type ind"))))

; What is said of a text: (Accepted N), or (Invalid LINE WHY) without the words of the calculus.
(= (without-end $text)
   (if (str:ends-with $text "\n") (str:byte-slice $text 0 (- (str:byte-length $text) 1)) $text))
(= (said $text)
   (let* (($lines (str:split "\n" (without-end $text)))
          ((cons $_checked (cons $verdict $_parts)) (checked (Lines $lines))))
     (case $verdict
       (((Invalid $line (NotFormed $_text)) (Invalid $line NotFormed))
        ((Invalid $line (NotInOrder $_text)) (Invalid $line NotInOrder))
        ((Invalid $line (NoLine $_line)) (Invalid $line NoLine))
        ((Invalid $line (NoStep $_step)) (Invalid $line NoStep))
        ($_ $verdict)))))
(= (right-changes) (
   ("a step uses another one that shows the same" (Accepted 115)
    "R,0,1 12 12;M,6,0,15" "R,0,1 12 12;M,4,0,15")
   ("a further definition" (Accepted 116) END
    "d|35|1 9|\"small\"")
   ("another type from the same theorem" (Accepted 119) END
    "w|35|19|\"two\"|\"two_ABS\"|\"two_REP\"\nb|127||\"two\"\nb|128|1 127|\"fun\"\nc|129|128|\"two_ABS\"")
   ("a type for any type" (Accepted 118) END
    "w|35|22|\"wide\"|\"wide_ABS\"|\"wide_REP\"\nb|127|26|\"wide\"\nb|128|127|\"wide\"")
   ("a type does not take a type variable that only the value has" (Accepted 119) END
    "t|127|e,13 126\np|35|26|||127|h,1,126;h,1,12|I,2,,,2,12;I,30,26,,3,126;Z,1 2,1,1 12 126|M,3\nw|36|35|\"two\"|\"two_ABS\"|\"two_REP\"\nb|128||\"two\"")
   ("an axiom is told once more" (Accepted 116) END
    "x|35|26 51|65")
   ("a variable is called as a constant" (Accepted 118) END
    "v|127|1|\"T\"\np|35||127 1||1 127 127|||R\nn|35|\"AGAIN\"")
   ("a type is called as a constant" (Accepted 116) END
    "y|0|\"T\"")
   ("a name has a | in it" (Accepted 118) END
    "d|35|1 9|\"a|b\"\nc|127|1|\"a|b\"\nn|35|\"a|b\"")
   ("a constant takes two types in the order of its type" (Accepted 120) END
    "b|127|51 26|\"fun\"\nk|127|\"other\"\nc|128|52|\"other\"\nk|1|\"other|\"\nc|129|1|\"other|\"")
   ("a further part uses what the first one has shown" (Accepted 122) END
    "g|2 24 25\nb|1||\"bool\"\nc|2|1|\"T\"\na|3|\"A\"\nb|4|3|\"copy\"\np|35||||2|||I,2,,\nn|35|\"TRUTH_IN_A_PART\"")))
; What HOL Light's kernel does not do, or what a record leaves out.
(= (wrong-changes) (
   ("a malformed opening record stops before any valid record" (Invalid 1 NoLine)
    "b|1||\"bool\"" "?|1||\"bool\"")
   ("TRUTH keeps its proof but claims the defining body of T" (Invalid 13 (NotAdmitted (ProofOf 2)))
    "p|2||||12||" "p|2||||9||")
   ("TRANS of equations whose middle terms differ" (Invalid 33 (NotAdmitted (ProofOf 8)))
    "B,1,26 33 30|V,3 4" "B,1,26 33 30|V,3 2")
   ("TRANS in a theorem that is false: it does not say a hypothesis" (Invalid 20 (NotAdmitted (ProofOf 4)))
    "|17 18|1 17 18|" "|17|1 17 18|")
   ("EQ_MP with a theorem that is not the left side" (Invalid 13 (NotAdmitted (ProofOf 2)))
    "M,10,0,9|P,9 11" "M,10,0,9|P,9 7")
   ("ABS for a variable of a hypothesis" (Invalid 116 (NotAdmitted (ProofOf 35))) END
    "t|127|f,1 12\np|35||17 1|17|2 7 127||U,2,1,17;J,3,17,1,1,1 17 12|F,1,2")
   ("ABS for a variable that stays free" (Invalid 95 (NotAdmitted (ProofOf 27)))
    "R,2,26 97 97|F,8,1" "R,2,26 97 97|F,7,1")
   ("ABS for the variable of the binder inside" (Invalid 99 (NotAdmitted (ProofOf 28)))
    "F,8,1,2,27 112 112|F,7,2" "F,8,1,2,27 112 112|F,8,2")
   ("MK_COMB of a function and a value of another type" (Invalid 33 (NotAdmitted (ProofOf 8)))
    "R,1,26 30 30;E,1 2,1,26 32 33" "R,1,1 12 12;E,1 2,1,26 32 33")
   ("INST with a value of another type" (Invalid 37 (NotAdmitted (ProofOf 9)))
    "J,8,1 12," "J,8,1 7,")
   ("INST for a constant" (Invalid 16 (NotAdmitted (ProofOf 3)))
    "I,2,,,3,12|Z,1 2" "I,2,,,3,17|Z,1 2")
   ("BETA of an equation" (Invalid 33 (NotAdmitted (ProofOf 8)))
    "B,1,26 33 30" "B,1,26 32 30")
   ("a step uses itself" (Invalid 13 (NotAdmitted (ProofOf 2)))
    "M,10,0,9|P,9 11" "M,10,0,9|P,9 12")
   ("a theorem cites itself" (Invalid 37 NotInOrder)
    "J,8,1 12," "J,9,1 12,")
   ("a theorem says something else than its proof" (Invalid 37 (NotAdmitted (ProofOf 9)))
    "|1 35 12|" "|1 12 35|")
   ("a theorem does not tell its hypothesis" (Invalid 16 (NotAdmitted (ProofOf 3)))
    "p|3||17 1|17|" "p|3||17 1||")
   ("a constant at a type that it does not have" (Invalid 115 NotFormed) END
    "c|127|26|\"T\"")
   ("a definition has a type variable that its type does not have" (Invalid 115 NotFormed) END
    "d|35|1 65|\"small\"")
   ("a definition has a free variable" (Invalid 115 NotFormed) END
    "d|35|1 17|\"small\"")
   ("a definition mentions its constant" (Invalid 115 NotFormed) END
    "c|127|1|\"small\"\nd|35|1 127|\"small\"")
   ("a constant is defined a second time" (Invalid 115 NotInOrder) END
    "d|35|1 9|\"T\"")
   ("a formula of another type is no definition of this constant" (Invalid 115 NotFormed) END
    "d|35|1 7|\"small\"")
   ("a type definition without its theorem" (Invalid 115 (NoTheorem 35)) END
    "w|35|35|\"two\"|\"two_ABS\"|\"two_REP\"")
   ("a type definition whose theorem has a wrong proof" (Invalid 76 (NotAdmitted (ProofOf 19)))
    "I,2,,,0,12|P,9 10" "I,2,,,0,12|P,1 10")
   ("a type definition whose theorem has a hypothesis" (Invalid 116 (HasHypotheses 35)) END
    "p|35|||89|89|||U,1\nw|36|35|\"two\"|\"two_ABS\"|\"two_REP\"")
   ("a type definition whose theorem is no P x" (Invalid 115 (NotOfTheForm 2)) END
    "w|35|2|\"two\"|\"two_ABS\"|\"two_REP\"")
   ("a type definition whose predicate has a free variable" (Invalid 117 NotFormed) END
    "t|127|e,40 32;e,127 30\np|35|26|30 26||128||J,8,26 30,,1,26 32 30|M,1\nw|36|35|\"two\"|\"two_ABS\"|\"two_REP\"")
   ("a type does not take the type variable of its predicate" (Invalid 116 NotFormed) END
    "w|35|22|\"wide\"|\"wide_ABS\"|\"wide_REP\"\nb|127||\"wide\"")
   ("a type is defined a second time" (Invalid 115 NotInOrder) END
    "y|0|\"one\"")
   ("an axiom that HOL Light does not have" (Invalid 115 (NotAdmitted (Axiom "ETA_AX"))) END
    "x|35|26 51|12")
   ("an axiom for another connective of the same name" (Invalid 62 (NotHolLights "constant !"))
    "f,26 12;e,47 48;" "f,26 12;e,47 46;")

   ("REFL of two terms" (Invalid 13 (NotAdmitted (ProofOf 2)))
    "R,0,1 12 12;E,3 4,0,1 15 16" "R,0,1 12 9;E,3 4,0,1 15 16")
   ("TRANS of a formula" (Invalid 33 (NotAdmitted (ProofOf 8)))
    "B,1,26 33 30|V,3 4" "M,3,1,33|V,3 4")
   ("EQ_MP of an equation as an equation" (Invalid 13 (NotAdmitted (ProofOf 2)))
    "M,10,0,9|P,9 11" "M,10,0,9|P,10 11")
   ("an equation at another type" (Invalid 37 (NotAdmitted (ProofOf 9)))
    "|1 35 12|" "|2 35 12|")
   ("INST_TYPE with a term" (Invalid 37 (NotAdmitted (ProofOf 9)))
    "J,8,1 12," "J,8,12 12,")
   ("a function is applied to a value of another type" (Invalid 115 NotFormed) END
    "t|127|e,11 7")
   ("what is applied is no function" (Invalid 115 NotFormed) END
    "t|127|e,12 12")
   ("an abstraction over a term" (Invalid 115 NotInOrder) END
    "t|127|f,12 6")
   ("a bound variable whose type is a term" (Invalid 115 NotInOrder) END
    "t|127|i,0 12")
   ("a theorem about a bound variable outside of its binder" (Invalid 115 (NotAdmitted (ProofOf 35))) END
    "p|35||||1 6 6|||R")
   ("INST with a bound variable outside of its binder" (Invalid 116 (NotAdmitted (ProofOf 35))) END
    "t|127|e,34 6\np|35||||1 127 6|||J,8,1 6,")
   ("a theorem that is no formula" (Invalid 115 (NotAdmitted (ProofOf 35))) END
    "p|35||||8|||I,2,,")

   ("a theorem has no proof" (Invalid 33 NoStep)
    "J,7,26,,1,27 31 29;R,1,26 30 30;E,1 2,1,26 32 33;B,1,26 33 30|V,3 4" "|")
   ("a proof stops early" (Invalid 33 (NotAdmitted (ProofOf 8)))
    ";E,1 2,1,26 32 33;B,1,26 33 30|V,3 4" "|E,1 2")
   ("a proof leaves out a step in the middle" (Invalid 33 (NotAdmitted (ProofOf 8)))
    "R,1,26 30 30;E,1 2,1,26 32 33" "E,1 2,1,26 32 33")
   ("an axiom is not listed" (Invalid 66 (AnotherNumber 15))
    "x|14|26 51|65\n" "")
   ("an axiom is listed as a theorem" (Invalid 62 NoStep)
    "x|14|26 51|65" "p|14|26 51|||65|||")
   ("an axiom is an assumption, and what uses it does not say so" (Invalid 67 (NotAdmitted (ProofOf 15)))
    "x|14|26 51|65" "p|14|26 51||65|65|||U,3")
   ("two theorems have one name" (Invalid 92 (NamedTwice "TRUTH"))
    "n|26|\"COPY\"" "n|26|\"TRUTH\"")
   ("a name for a theorem that is not there" (Invalid 92 (NoTheorem 27))
    "n|26|\"COPY\"" "n|27|\"COPY\"")
   ("a definition is left out" (Invalid 30 NotFormed)
    "d|7|27 29|\"I\"\n" "")
   ("a theorem has the number of the next one" (Invalid 23 (AnotherNumber 6))
    "p|5||17 1|23|" "p|6||17 1|23|")
   ("a theorem with a name is left out" (Invalid 37 (NoTheorem 9))
    "p|9||||1 35 12|||J,8,1 12,\n" "")
   ("a type is left out" (Invalid 26 NotInOrder)
    "a|26|\"A\"\n" "")
   ("a name is left out" (Invalid 114 (NotTheEnd 114))
    "n|26|\"COPY\"\n" "")
   ("the end is left out" (Invalid 114 NoEnd)
    "\nz|114" "")
   ("a line comes after the end" (Invalid 116 (NotTheEnd 114))
    "z|114" "z|114\nn|26|\"ANOTHER\"")
   ("a line comes after the end, and is counted" (Invalid 115 (NotTheEnd 115))
    "z|114" "z|115\nn|26|\"ANOTHER\"")
   ("the end comes twice" (Invalid 116 (NotTheEnd 115))
    "z|114" "z|114\nz|115")

   ("NONEMPTY for a variable of the theorem" (Invalid 116 (NotAdmitted (ProofOf 35))) END
    "t|127|e,40 30;e,127 30\np|35|26|||128|x,1,30 26|R,2,26 30 30;M,1,2,128|N,4,26,2")
   ("NONEMPTY at another type" (Invalid 46 (NotAdmitted (ProofOf 11)))
    "|N,4,26,7" "|N,4,1,7")
   ("DEDUCT_ANTISYM_RULE from the same side twice" (Invalid 16 (NotAdmitted (ProofOf 3)))
    "|Z,1 2" "|Z,1 1")
   ("ASSUME of a term that is no formula" (Invalid 115 (NotAdmitted (ProofOf 35))) END
    "p|35|26|30 26|30|30|||U,3")
   ("a step uses a hypothesis of another scope" (Invalid 16 (NotAdmitted (ProofOf 3)))
    "U,2,2,17;I,2,,,3,12" "U,3,2,17;I,2,,,3,12")
   ("a hypothesis of a theorem is not shown where it is used" (Invalid 20 (NotAdmitted (ProofOf 4)))
    "J,3,17,1,1,1 17 12" "J,3,17,,1,1 17 12")
   ("a theorem at too few types" (Invalid 73 NotInOrder)
    "J,17,26 26 31," "J,17,26 31,")
   ("a theorem at too many terms" (Invalid 37 NotInOrder)
    "J,8,1 12," "J,8,1 12 12,")
   ("a function is applied to nothing" (Invalid 115 NotFormed) END
    "t|127|e,34")
   ("an abstraction without a body" (Invalid 115 NotInOrder) END
    "t|127|f,26")
   ("two numbers with a wrong sign between them" (Invalid 20 NotInOrder)
    "|17 18|1 17 18|" "|17;18|1 17 18|")
   ("a term is made of a later one" (Invalid 115 NotInOrder) END
    "t|127|e,11 128;e,12 12")
   ("a term has the number of the next one" (Invalid 115 NotInOrder) END
    "t|128|e,7 12")
   ("a theorem has a type variable that it does not declare" (Invalid 40 NotInOrder)
    "p|10|26|||27 37 29|" "p|10||||27 37 29|")
   ("a scope is not there" (Invalid 40 NotInOrder)
    "|J,8,26 30,,2,26 32 30|F,4,1" "|J,8,26 30,,3,26 32 30|F,4,1")
   ("a scope is there for no step" (Invalid 13 NotInOrder)
    "p|2||||12||" "p|2||||12|h,0,12|")
   ("an equation is cited as a formula" (Invalid 37 NotInOrder)
    "J,8,1 12," "I,8,1 12,")
   ("a variable is of no type" (Invalid 82 NotInOrder)
    "v|97|26|\"r\"" "v|97|12|\"r\"")
   ("a type of too many types" (Invalid 85 NotFormed)
    "b|102|26|\"copy\"" "b|102|26 26|\"copy\"")
   ("a type of too few types" (Invalid 85 NotFormed)
    "b|102|26|\"copy\"" "b|102||\"copy\"")
   ("a type of a term" (Invalid 85 NotFormed)
    "b|102|26|\"copy\"" "b|102|12|\"copy\"")
   ("a type that is not there" (Invalid 85 NotFormed)
    "b|102|26|\"copy\"" "b|102|26|\"copies\"")
   ("a constant that is not there" (Invalid 87 NotFormed)
    "c|104|103|\"copy_REP\"" "c|104|103|\"copy_PER\"")
   ("a constant of no type" (Invalid 115 (NoType 12)) END
    "k|12|\"small\"")
   ("a constant is defined that is a primitive one of the logic" (Invalid 115 NotInOrder) END
    "d|35|4 5|\"=\"")
   ("a type is declared that is one of the logic" (Invalid 115 NotInOrder) END
    "y|2|\"fun\"")
   ("a type definition gives a constant a second time" (Invalid 77 NotInOrder)
    "w|20|19|\"one\"|\"one_ABS\"|\"one_REP\"" "w|20|19|\"one\"|\"T\"|\"one_REP\"")
   ("a type definition gives two functions one name" (Invalid 77 NotInOrder)
    "w|20|19|\"one\"|\"one_ABS\"|\"one_REP\"" "w|20|19|\"one\"|\"one_ABS\"|\"one_ABS\"")
   ("a type definition starts from an equation as an equation" (Invalid 115 (NotOfTheForm 9)) END
    "w|35|9|\"two\"|\"two_ABS\"|\"two_REP\"")
   ("an axiom with its types the other way round" (Invalid 115 (NotAdmitted (Axiom "ETA_AX"))) END
    "x|35|51 26|65")
   ("an axiom for a type that is no variable" (Invalid 115 (NoTypeVariable 1)) END
    "x|35|26 1|65")
   ("an axiom for three types" (Invalid 115 (NoAxiom 3)) END
    "x|35|26 51 26|65")
   ("an axiom whose connectives are not there" (Invalid 115 (NotHolLights "constant /\\")) END
    "x|35|26|65")
   ("a further part uses what it does not name" (Invalid 118 NotInOrder) END
    "g|3\nb|1||\"bool\"\nc|2|1|\"T\"\np|35||||2|||I,2,,")
   ("a further part names a theorem that is not there" (Invalid 115 (NoTheorem 35)) END
    "g|2 35")
   ("a further part uses terms of the first one" (Invalid 116 NotInOrder) END
    "g|2\np|35||||12|||I,2,,")
   ("a further part defines a constant a second time" (Invalid 117 NotInOrder) END
    "g|2\nb|1||\"bool\"\nk|1|\"T\"")
   ("a further part names a theorem a second time" (Invalid 119 (NamedTwice "TRUTH")) END
    "g|2\nb|1||\"bool\"\nc|2|1|\"T\"\np|35||||2|||I,2,,\nn|35|\"TRUTH\"")
   ("a further part gives a name to a theorem of the first one" (Invalid 116 (NoTheorem 3)) END
    "g|2\nn|3|\"ANOTHER\"")
   ("a line of terms has no number" (Invalid 115 (NoNumber "")) END
    "t||e,7 12")
   ("a number has a point" (Invalid 82 (NoNumber "97.0"))
    "v|97|26|\"r\"" "v|97.0|26|\"r\"")
   ("a number has a bracket behind it" (Invalid 37 NoLine)
    "J,8,1 12," "J,8,1 12),")
   ("a term has a bracket behind it" (Invalid 115 NoLine) END
    "t|127|e,7 12)")
   ("a term of no kind" (Invalid 115 (NoTerm "t,7 12")) END
    "t|127|t,7 12")
   ("a scope of no kind" (Invalid 16 (NoScope "p,1,17"))
    "|h,1,12;h,1,17|" "|h,1,12;p,1,17|")
   ("a line is cut off" (Invalid 37 NoLine)
    "p|9||||1 35 12|||J,8,1 12," "p|9||||1 35")
   ("a line has a letter that no line has" (Invalid 92 NoLine)
    "n|26|\"COPY\"" "q|26|\"COPY\"")
   ("a line is empty" (Invalid 92 NoLine)
    "n|26|\"COPY\"" "")))
; In axioms.txt a connective is something else than in HOL Light, or an axiom says something else.
(= (wrong-axioms) (
   ("T is declared and not defined" (Invalid 61 (NotHolLights "constant T"))
    "d|1|1 9|\"T\"" "k|1|\"T\"\nd|1|1 9|\"other\"")
   ("the first part of a conjunction is not looked at" (Invalid 69 (NotHolLights "constant /\\"))
    "t|15|i,0 10;i,2 1;" "t|15|i,0 10;i,1 1;")
   ("p implies q if q implies p" (Invalid 69 (NotHolLights "constant ==>"))
    "e,33 18;" "e,33 6;")
   ("everything holds for all" (Invalid 60 (NotHolLights "constant !"))
    "e,43 44;" "e,43 42;")
   ("there is a value if a formula says so for all" (Invalid 82 (NotHolLights "constant ?"))
    "e,48 56;e,57 6;" "e,48 6;e,57 56;")
   ("F is true" (Invalid 82 (NotHolLights "constant F"))
    "d|6|1 62|\"F\"" "d|6|1 9|\"F\"")
   ("not p is p" (Invalid 82 (NotHolLights "constant ~"))
    "d|7|2 66|\"~\"" "d|7|2 7|\"~\"")
   ("a function is one-one if it has one value" (Invalid 82 (NotHolLights "constant ONE_ONE"))
    "e,76 77;" "e,76 75;")
   ("every function is onto" (Invalid 82 (NotHolLights "constant ONTO"))
    "e,94 77;" "e,94 93;")
   ("ETA_AX says that a function is another one" (Invalid 60 (NotAdmitted (Axiom "ETA_AX")))
    "x|10|37 67|112" "x|10|37 67|22")
   ("SELECT_AX says nothing about the choice" (Invalid 69 (NotAdmitted (Axiom "SELECT_AX")))
    "e,118 121;" "e,118 117;")
   ("INFINITY_AX says that the function is onto" (Invalid 82 (NotAdmitted (Axiom "INFINITY_AX")))
    "e,135 139;" "e,135 138;")
   ("SELECT_AX without the choice" (Invalid 67 NotFormed)
    "k|113|\"@\"" "k|113|\"choice\"")
   ("the type ind takes a type" (Invalid 72 NotFormed)
    "y|0|\"ind\"" "y|1|\"ind\"")))
(= (each-change $file $table)
   (let* ((($what $verdict $old $new) (superpose $table)) ($text (fs:read-text $file))
          ($changed (changed $text $old $new)) ($said (said $changed)))
     (if (== $said $verdict) right ($what $said))))
(= (changed $text $old $new) (if (== $old END) (with-lines $text $new) (replaced $text $old $new)))
(= (replaced $text $old $new)
   (case (str:split $old $text)
     ((($before $after) (str:join $new ($before $after))) ($_ "OLD does not stand there once"))))
(= (with-lines $text $new)
   (let* (($added (str:split "\n" $new)) ($n (+ 114 (size-atom $added)))
          ($end (str:join "" ($new "\nz|" (str:number->string $n)))))
     (replaced $text "z|114" $end)))
; How many came out as they say, and those that did not.
(= (tally $results)
   (let* (($wrong (collapse (let $r (superpose $results) (if (== $r right) (empty) $r))))
          ($n (- (size-atom $results) (size-atom $wrong))))
     ($n $wrong)))
!(test (let $table (right-changes) (tally (collapse (each-change "small.txt" $table)))) (11 ()))
!(test (let $table (wrong-changes) (tally (collapse (each-change "small.txt" $table)))) (107 ()))
!(test (let $table (wrong-axioms) (tally (collapse (each-change "axioms.txt" $table)))) (14 ()))
; A type definition has three names. Bars belong to a quoted name,
; including after an escaped quote and in the one-character name "|".
(= (quoted-copy $text)
   (let* (($type (str:join "\"|\"" (str:split "\"copy\"" $text)))
          ($abs (str:join "\"a\\\"|b\"" (str:split "\"copy_ABS\"" $type))))
     (str:join "\"r\\\\\"" (str:split "\"copy_REP\"" $abs))))
!(test (said (quoted-copy (fs:read-text "small.txt"))) (Accepted 115))
!(test (said (replaced (fs:read-text "small.txt") "w|23|22|\"copy\"|\"copy_ABS\"|\"copy_REP\""
                       "w|23|22|\"copy\"|\"a|b\"|\"a|b\"")) (Refused 81 NotInOrder))
!(test (said (replaced (fs:read-text "small.txt") "w|23|22|\"copy\"|\"copy_ABS\"|\"copy_REP\""
                       "w|23|22|\"copy\"|\"a|b\"")) (Refused 81 NoLine))
!(test (let $bad (str:from-bytes (34 65 255 66 34))
         (said (replaced (fs:read-text "small.txt") "\"TRUTH\"" $bad)))
       (NotRead 14 (NoText 14 7)))
; INFINITY_AX speaks of a type of which nothing else is known. About a type that is defined it can be false.
!(test (let* (($text (fs:read-text "axioms.txt"))
              ($defined (replaced $text "y|0|\"ind\""
                          "p|12||||9||R,0,2 7 7|M,1\nw|13|12|\"ind\"|\"ind_ABS\"|\"ind_REP\"")))
         (said (replaced $defined "x|12||142" "x|15||142")))
       (Invalid 83 (NotHolLights "type ind")))

; A question that meets the budget is no verdict on the record, and neither is something that is not read here. A
; program of another logic is none.
!(test (let* (($_small (change-state! &checker:budget 20))
              ((cons $_checked (cons $verdict $_parts)) (checked (File "small.txt")))
              ($_usual (change-state! &checker:budget 1000000000)))
         (case $verdict (((Limit $_line $name) $name) ($_ $verdict))))
       budget)
(= (with-a-type-of $arity)
   (let* (($small (fs:read-text "small.txt")) ($line (str:join "" ("y|" $arity "|\"many\"")))
          ($text (with-lines $small $line)))
     (said $text)))
!(test (with-a-type-of "1000") (Accepted 116))
!(test (with-a-type-of "1001") (NotRead 115 (Arity 1001)))
(= (program-of $change)
   (let* (($text (get-state &definition)) ($program ($change $text))
          ((cons $_checked (cons $verdict $_parts)) (hol-session:check-by $program (File "small.txt"))))
     $verdict))
(= (with-another-inference (typed $text $table))
   (let* (($extra "(transform \"FALSE\" (take (goal (theorem (\"proof:FALSE\" $p) $p) $k)) (make (* $k)))\n")
          ($port "(clause FALSE theorem (parameters ($p \"Bool\")) (inputs 0) (children))\n"))
     (typed (str:concat $text $extra) (str:concat $table $port))))
(= (none-of-it $_text) (typed "(step one)" "(result-sort \"A\" \"Sort\")"))
!(test (let ($verdict $_why) (program-of with-another-inference) $verdict) NoProgram)
!(test (let ($verdict $_why) (program-of none-of-it) $verdict) NoProgram)

; ---- The grammar of the lines, as a parser and as a program of the calculus.
!(bind! &readers (new-state ()))
(= (one-more)
   (let* (($parser (hol-record:source-parser)) ($others (get-state &readers)))
     (change-state! &readers (cons $parser $others))))
!(checker:use-reader "parser")
!(one-more)
!(checker:use-reader "transform")
!(one-more)
; Each of them finds in LINE what is found by its signs, or the line has no tree and none of the forms. The reader of
; signs does not count the numbers that belong together. So there are lines without a tree that have a form, which the
; calculus refuses: for such a line this is (Form BEGINNING).
(= (read-in-each-way $line)
   (let* (($_right (checker:begin-entry)) ($by-signs (hol-record:line $line)) ($wrong (checker:wrong))
          ($meant (meaning $by-signs)) ($readers (get-state &readers))
          ($read (map-atom $readers $reader (hol-record:read $reader $line 1)))
          ($same (map-atom $read $r (meaning $r))))
     (case $same
       ((($meant $meant) right)
        (((NoParse 1 $column $_one) (NoParse 1 $column $_other))
         (if (== $wrong none) (let $beginning (str:codepoint-slice $line 0 10) (Form $beginning)) right))
        (((NoToken 1 $column) (NoToken 1 $column)) (if (== $wrong none) ($line none NoToken) right))
        ($_ ($line $wrong $read))))))
(= (meaning $record)
   (case $record
     (((Theorem $id $text) (let $proof (parse $text) (Theorem $id $proof)))
      ((Terms $text) (let $terms (parse $text) (Terms $terms)))
      ($_ $record))))
(= (lines-of $file)
   (let* (($text (fs:read-text $file)) ($lines (str:split "\n" (without-end $text)))) (superpose $lines)))
!(test (let $files ("small.txt" "parts.txt" "axioms.txt")
         (tally (collapse (read-in-each-way (lines-of (superpose $files))))))
       (392 ()))
!(test (read-in-each-way (quoted-copy "w|23|22|\"copy\"|\"copy_ABS\"|\"copy_REP\"")) right)
!(test (read-in-each-way (str:from-bytes (110 124 50 124 34 65 255 66 34))) right)
; The lines that a change of the tables brings.
(= (new-lines $file $table)
   (let* ((($_what $_verdict $old $new) (superpose $table)) ($text (fs:read-text $file))
          ($changed (changed $text $old $new)) ($before (str:split "\n" $text)) ($after (str:split "\n" $changed))
          ($lines (subtraction-atom $after $before)))
     (superpose $lines)))
(= (all-new-lines) (new-lines "small.txt" (right-changes)))
(= (all-new-lines) (new-lines "small.txt" (wrong-changes)))
(= (all-new-lines) (new-lines "axioms.txt" (wrong-axioms)))
!(test (let $lines (unique-atom (collapse (all-new-lines))) (tally (collapse (read-in-each-way (superpose $lines)))))
       (155 ((Form "t|127|e,34") (Form "t|127|f,26") (Form "p|4||17 1;"))))
; A space between the signs is nothing to the grammar, and the reader of signs wants a number there.
!(test (read-in-each-way "v| 97|26|\"r\"") ("v| 97|26|\"r\"" (NoNumber " 97") ((Variable 97 26) (Variable 97 26))))
; A record is invalid at the place where its line goes wrong, whatever its other lines say.
!(hol-session:use-reader "transform")
!(test (let $table (
           ("a line is cut off" (Invalid 37 (NoParse 37 12 (expected Number)))
             "p|9||||1 35 12|||J,8,1 12," "p|9||||1 35")
           ("a name is no string" (Invalid 92 (NoParse 92 6 (expected Text))) "n|26|\"COPY\"" "n|26|7")
           ("a sign that no line has" (Invalid 85 (NoToken 85 9)) "b|102|26|\"copy\"" "b|102|26#|\"copy\"")
           ("a step says something else" (Invalid 13 (NotAdmitted (ProofOf 2))) "M,10,0,9|P,9 11" "M,10,0,9|P,9 7")
           ("a step uses another one that shows the same" (Accepted 115) "M,6,0,15" "M,4,0,15"))
         (tally (collapse (each-change "small.txt" $table))))
       (5 ()))
