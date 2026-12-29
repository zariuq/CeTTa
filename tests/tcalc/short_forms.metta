; Every short form of a clause or of a constructor makes the program of the same thing written out. Below stands what is
; refused, with the reason and the place.
!(import! &self "../../lib/tcalc_gslt_transform.metta")

(= (short:program $module $theory) (gslt:compile-transform $module $theory LNil))
(= (short:compare $module $short $full)
   (let ($a $b) ((short:program $module $short) (short:program $module $full))
     (println! (case $a (((Compiled $rules $frames $text) (if (== $a $b) (same $short $full $rules $frames) (other $short $full)))
                         ($refused (refused $short $refused)))))))
!(short:compare "tests/tcalc/short_forms.module" "Names" "NamesInFull")
!(short:compare "tests/tcalc/short_forms.module" "Found" "FoundInFull")
!(short:compare "tests/tcalc/short_forms.module" "Declared" "DeclaredInFull")
!(short:compare "tests/tcalc/short_forms.module" "Signs" "SignsInFull")
!(short:compare "tests/tcalc/short_forms.module" "Several" "EachAlone")
!(short:compare "tests/tcalc/short_forms.module" "Contexts" "ContextsInFull")
!(short:compare "tests/tcalc/short_forms.module" "Handed" "HandedInFull")
!(short:compare "tests/tcalc/short_forms.module" "WithBrackets" "Names")
!(short:compare "tests/tcalc/short_forms_in_words.module" "Short" "InFull")

; The lines of a program that begin so
(= (short:lines $module $theory $begin)
   (case (short:program $module $theory)
     (((Compiled $rules $frames $text) (short:each-line $begin (gslt:tuple-list (str:split "\n" $text)))) ($refused (println! $refused)))))
(= (short:each-line $begin LNil) ())
(= (short:each-line $begin (LCons $line $lines))
   (let $_ (if (str:starts-with $line $begin) (println! (line $line)) ()) (short:each-line $begin $lines)))
!(short:lines "tests/tcalc/short_forms.module" "AnyReply" "(rewrite")
!(short:lines "tests/tcalc/short_forms.module" "TermReply" "(rewrite")
!(short:lines "tests/tcalc/short_forms.module" "Nameless" "(infer")
!(short:lines "tests/tcalc/short_forms_in_words.module" "Nameless" "(infer")
!(short:lines "tests/tcalc/short_forms.module" "Parts" "(rewrite")
!(short:lines "tests/tcalc/short_forms.module" "Forms" "(telescope")
!(short:lines "tests/tcalc/short_forms.module" "Forms" "(infer")

(= (short:refused $module $theories)
   (if (== $theories ()) ()
       (let* ((($theory $more) (decons-atom $theories))
              ($_ (println! (case (short:program $module $theory)
                              (((gslt:refused $why $where) (refused $theory $why $where)) ($other (compiled $theory)))))))
         (short:refused $module $more))))
!(short:refused "tests/tcalc/short_forms.module"
  ("RestBelow" "BinderInCall" "BinderInBoth" "AskedOutside" "StepOutside" "EqualOutside" "OtherBinder" "TwoSorts" "NoSort" "NameAndBinder" "NoSuchSign" "TwoAlike" "MentionedW" "TwoChanges" "ReadLater" "ChangeLost"
   "NothingHandsOn" "InARewrite" "NoSuchPart" "NoSuchWord" "NotWritten" "NotListed" "NoLists" "NoLaws"))
!(short:refused "tests/tcalc/short_forms_in_words.module" ("Mentioned" "Outside"))
