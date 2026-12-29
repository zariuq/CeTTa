; Statements with the short and explicit notation must have the same
; checked declarations and the same executable alternatives.
!(import! &self "../../lib/tcalc_gslt_transform.metta")
!(import! &self "short_forms_projection.metta")
!(short:compare "tests/tcalc/short_forms.module" "Names" "NamesInFull" ())
!(short:compare "tests/tcalc/short_forms.module" "Found" "FoundInFull" ())
!(short:compare "tests/tcalc/short_forms.module" "Declared" "DeclaredInFull" ())
!(short:compare "tests/tcalc/short_forms.module" "Signs" "SignsInFull" ())
!(short:compare "tests/tcalc/short_forms.module" "Several" "EachAlone" ())
!(short:compare "tests/tcalc/short_forms.module" "Contexts" "ContextsInFull"
  (("Pair:1" "PairLeft") ("Pair:2" "PairRight") ("First:1" "FirstLeft") ("Bag:1" "Member") ("Lam:1" "Body")))
!(short:compare "tests/tcalc/short_forms.module" "Handed" "HandedInFull" ())
!(short:compare "tests/tcalc/short_forms.module" "WithBrackets" "Names" ())
!(short:compare "tests/tcalc/short_forms_in_words.module" "Short" "InFull" ())

!(short:show "tests/tcalc/short_forms.module" "AnyReply")
!(short:show "tests/tcalc/short_forms.module" "TermReply")
!(short:show "tests/tcalc/short_forms.module" "Nameless")
!(short:show "tests/tcalc/short_forms_in_words.module" "Nameless")
!(short:show "tests/tcalc/short_forms.module" "Parts")
!(short:show "tests/tcalc/short_forms.module" "Forms")

(= (short:invalid $module $theories)
   (if (== $theories ()) ()
       (let* ((($theory $more) (decons-atom $theories))
              ($_ (println! (case (gslt:compile-transform $module $theory LNil)
                              (((gslt:invalid $why $where) (invalid $theory $why $where)) ($other (compiled $theory)))))))
         (short:invalid $module $more))))
!(short:invalid "tests/tcalc/short_forms.module"
  ("RestBelow" "BinderInCall" "BinderInBoth" "AskedOutside" "StepOutside" "EqualOutside" "OtherBinder" "TwoSorts" "NoSort" "NameAndBinder" "NoSuchSign" "TwoAlike" "MentionedW" "TwoChanges" "ReadLater" "ChangeLost"
   "NothingHandsOn" "InARewrite" "NoSuchPart" "NoSuchWord" "NotWritten" "NotListed" "NoLists" "NoLaws"))
!(short:invalid "tests/tcalc/short_forms_in_words.module" ("Mentioned" "Outside"))
