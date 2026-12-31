; A definition as a MeTTa program. See lib/gslt/petta/.
;
; (gslt:to-metta PATH THEORY LIBRARY) runs the judgments and the rewrites of a
; theory, inputs to outputs. (gslt:checker-in-metta PATH THEORY LIBRARY) checks
; its proofs: a judgment is asked with a proof and answers what the proof
; proves. Both give (MeTTa COUNT EQUATIONS), COUNT inferences as a list of
; texts, or what is wrong.
;
; A judgment J is called THEORY:J, and the program is for the dialect that runs
; here. Two operands more come first where it has to be another NAME:J, or for
; the DIALECT petta, he or relay. As a name, own stands for THEORY. (texts NAME) asks
; for functions that take and give terms as the texts of a language are read,
; with names for bound variables, see binding.metta. A program for Relay has with it
; what it needs of the libraries, but not yet the functions for such texts.
;
; (gslt:metta-text PROGRAM) is the text of a file. (gslt:define SPACE PROGRAM)
; adds the equations to a space. A program needs (library binding)
; and (library collection). What comes out of a module is kept until one of its
; texts changes, see gslt/petta/prepared.metta.
!(import! &self "tcalc_gslt_transform.metta")
!(import! &self "gslt/petta/terms.metta")
!(import! &self "gslt/petta/sorts.metta")
!(import! &self "gslt/petta/rewrites.metta")
!(import! &self "gslt/petta/laws.metta")
!(import! &self "gslt/petta/equations.metta")
!(import! &self "gslt/petta/relay_definitions.metta")
!(import! &self "gslt/petta/sharing.metta")
!(import! &self "gslt/petta/prepared.metta")
!(import! &self (library binding))
!(import! &self (library collection))
!(import! &self (library gslt_dialect))
!(import! &self (library str))
!(import! &self (library fs))
!(import! &self (library system))

(= (gslt:to-metta $path $theory $library) (let $dialect (gslt:dialect) (gslt:to-metta own $dialect $path $theory $library)))
(= (gslt:to-metta $called $dialect $path $theory $library) (prepared:kept (LCons $path LNil) petta:runs ($called $dialect $path $theory $library)))
(= (petta:runs $called $dialect $path $theory $library)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:transform-presentation $name $value ())
         (((Presentation $language $page)
           (petta:with-libraries $dialect (petta:program-called run LNil $dialect (gslt:called $called $name) (gslt:goals-of direct $language $page LNil)))) ($bad $bad))))
      ($bad2 $bad2))))

(= (petta:with-libraries $dialect $program)
   (if (== $dialect relay) (case $program (((MeTTa $count $texts) (MeTTa $count (relay:with-support $texts))) ($bad $bad))) $program))

(= (gslt:checker-in-metta $path $theory $library) (let $dialect (gslt:dialect) (gslt:checker-in-metta own $dialect $path $theory $library)))
(= (gslt:checker-in-metta $called $dialect $path $theory $library) (prepared:kept (LCons $path LNil) petta:checks ($called $dialect $path $theory $library)))
(= (petta:checks $called $dialect $path $theory $library)
   (case (gslt:compiler-page $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (scheme:elaborate $value)
         (((Ok $page $_)
           (case (proof:page $page check-proof)
             (((Ok $checker)
               (case (gslt:transform-presentation $name $checker ())
                 (((Presentation $language (gvalue $items $exports $origins $collections $bare))
                   (let $judgments (gslt:items-of-kind judgment $items)
                     (petta:with-libraries $dialect (petta:program-called check (gslt:judgment-names $judgments) $dialect (gslt:called $called $name)
                       (gslt:goals-of layered $language (gvalue $items $exports $origins $collections $bare)
                         (gslt:proof-inputs check-proof $judgments))))))
                  ($bad $bad))))
              ($bad2 (gslt:diagnostic $bad2)))))
          ($bad3 (gslt:diagnostic $bad3)))))
      ($bad4 $bad4))))

(= (gslt:called $called $name) (if (== $called own) $name $called))

; A program of a language, see gslt_programs.metta, also says which words are data in it.
(= (gslt:metta-text $program)
   (case $program
     (((MeTTa $count $equations) (str:join "\n" (gslt:list-to-tuple $equations)))
      ((Beside $count3 $equations3) (str:join "\n" (gslt:list-to-tuple $equations3)))
      ((PeTTa $count2 $texts $data $stay) (str:join "\n" (gslt:list-to-tuple $texts)))
      ($refused $refused))))
; A definition that is put into a space again takes the place of the earlier one: its
; functions lose the equations that they have from there. The equations that a program
; has beside its language are for functions of the language, so these keep theirs. One
; that is there from an earlier program is not put in once more.
!(bind! &gslt-defined (new-space))
(= (gslt:define $space $program)
   (case $program
     (((MeTTa $count $equations) (petta:define-anew $space $equations))
      ((Beside $count3 $equations3) (petta:define-beside $space $equations3))
      ((PeTTa $count2 $texts $data $stay)
       (case (petta:called-data $space $data)
         ((none (petta:define-anew $space $texts))
          ((some $word) (gslt:invalid "this space has a function where the program has data" $word)))))
      ($refused $refused))))
; A word of the program's data that is a function of the space, or none. The
; number of its operands does not matter: with fewer than the function has PeTTa
; makes a partial call, and with more it stops.
(= (petta:called-data $space LNil) none)
(= (petta:called-data $space (LCons (Data $name $count) $rest))
   (let $symbol (str:string->symbol $name)
     (if (petta:function-of? $space $symbol) (some ($name $count)) (petta:called-data $space $rest))))
; All of them, each with its declared types.
(= (petta:functions-there $space LNil) LNil)
(= (petta:functions-there $space (LCons (Data $name $count) $rest))
   (let* (($more (petta:functions-there $space $rest)) ($symbol (str:string->symbol $name)))
     (if (or (petta:there? $name $more) (not (petta:function-of? $space $symbol))) $more
         (let $types (collapse (match $space (: $symbol $type) (repr $type))) (LCons (There $name (ast:tuple->list $types)) $more)))))
(= (petta:there? $name LNil) False)
(= (petta:there? $name (LCons (There $here $_) $rest)) (if (== $here $name) True (petta:there? $name $rest)))
; Without operands a function is a partial call, and data stays as it is.
(= (petta:function-of? $space $symbol)
   (let* (($call (cons-atom $symbol ())) ($constant (collapse (once (match $space (= $call $body) found)))))
     (if (== $constant ()) (let $value (collapse (evalc $call $space)) (not (== $value ($call)))) True)))
(= (petta:define-anew $space $texts)
   (let* (($names (petta:defined-names $texts)) ($_ (petta:forget $space $names)) ($_1 (petta:remember $space $texts))) (petta:define $space $texts)))
; The function that an equation is for, as a text, or none.
(= (petta:defined-name $text)
   (if (str:starts-with $text "(=")
       (let* (($equation (parse $text)) ($head (index-atom $equation 1))) (if (== (get-metatype $head) Expression) (let $name (car-atom $head) (repr $name)) (repr $head))) none))
(= (petta:defined-names LNil) LNil)
(= (petta:defined-names (LCons $text $texts))
   (let* (($name (petta:defined-name $text)) ($more (petta:defined-names $texts))) (if (or (== $name none) (gslt:member $name $more)) $more (LCons $name $more))))
(= (petta:remember $space LNil) remembered)
(= (petta:remember $space (LCons $text $texts))
   (let $name (petta:defined-name $text) (let $_ (if (== $name none) () (add-atom &gslt-defined (Defined $space $name $text))) (petta:remember $space $texts))))
(= (petta:define-beside $space $texts)
   (let* (($there (collapse (match &gslt-defined (Beside $space $text) $text))) ($written (gslt:list-to-tuple $texts)) ($new (subtraction-atom $written $there)) ($list (ast:tuple->list $new))
          ($_ (petta:remember-beside $space $list))) (petta:define $space $list)))
(= (petta:remember-beside $space LNil) remembered)
(= (petta:remember-beside $space (LCons $text $texts)) (let $_ (add-atom &gslt-defined (Beside $space $text)) (petta:remember-beside $space $texts)))
(= (petta:forget $space LNil) forgotten)
(= (petta:forget $space (LCons $name $names))
   (let* (($texts (collapse (match &gslt-defined (Defined $space $name $text) $text))) ($_ (petta:forget-each $space $name (ast:tuple->list $texts)))) (petta:forget $space $names)))
(= (petta:forget-each $space $name LNil) forgotten)
(= (petta:forget-each $space $name (LCons $text $texts))
   (let* (($equation (parse $text)) ($_ (remove-atom $space $equation)) ($_1 (remove-atom &gslt-defined (Defined $space $name $text)))) (petta:forget-each $space $name $texts)))
(= (petta:define $space LNil) defined)
(= (petta:define $space (LCons $text $texts))
   (let* (($equation (parse $text)) ($done (add-atom $space $equation))) (petta:define $space $texts)))
