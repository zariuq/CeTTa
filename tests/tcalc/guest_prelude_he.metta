; --lang he --no-results tests/tcalc/guest_prelude_he.metta
; Independent experiment with the actual HE prelude. Let its own two
; equations decide which arm to enter, including calls through a value.
; A private reference keeps the surface word from selecting a builtin
; before the typed equations in the document have been consulted.
!(import! &self "../../langdef/definitions/ho/MeTTa.backend_he.metta")
!(import! &self fs)
!(import! &self str)
!(import! &self system)

(: trial:run (-> String String GuestSyntax))
(= (trial:run $prelude $source)
   (let* (($s (new-space))
          ($ops (new-space))
          ($tag (new-space))
          ((GuestTerm ($token)) (guest:read "&self"))
          ($_0 (add-atom $ops (operator $token $s)))
          ($_1 (add-atom $ops (operator if (GuestRef $tag if))))
          ((GuestTerm $library) (guest:read $prelude))
          ((GuestTerm ()) (guest:forms $s $ops $tag $library))
          ((GuestTerm $calls) (guest:read $source)))
     (guest:forms $s $ops $tag $calls)))

(= (trial:swap $text)
   (let $one (str:join "(= (if True $then $else) $else)"
               (str:split "(= (if True $then $else) $then)" $text))
     (str:join "(= (if False $then $else) $then)"
       (str:split "(= (if False $then $else) $else)" $one))))

(: trial:check (-> Atom Bool %Undefined%))
(= (trial:check $name $ok)
   (if $ok (println! (PASS $name))
       (let $_ (println! (FAIL $name)) (system:exit 1))))

!(let* (($original (fs:read-text "langdef/definitions/ho/HE.prelude.metta"))
        ($swapped (trial:swap $original))
        ($_edit (trial:check edited (not (== $original $swapped))))
        ($calls "(= (follow $x) (if $x first second))
                 !(if True first second) !(if False first second)
                 !(if True (add-atom &self (touched left)) (add-atom &self (touched right)))
                 !(match &self (touched $x) $x)
                 !(let $test False (if $test first second))
                 !(quote (if True first second))
                 !(follow True) !(let $op if ($op True first second))")
        ($before (collapse (trial:run $original $calls)))
        ($after (collapse (trial:run $swapped $calls)))
        ($_a (trial:check original
               (=alpha $before ((GuestTerm ((first) (second) (()) (left) (second)
                                            ((quote (if True first second))) (first) (first)))))))
        ($_b (trial:check swapped
               (=alpha $after ((GuestTerm ((second) (first) (()) (right) (first)
                                           ((quote (if True first second))) (second) (second))))))))
   (trial:check ambient (== (if True first second) first)))
