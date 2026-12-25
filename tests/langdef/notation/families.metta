; A page can hold families of theories beside rules in its own notation. Their
; questions are read as on a page that the format reads.
!(import! &self (library tcalc_gslt_family))
(= (question-of $page $name)
   (case (gslt:read-family $page "Steps" $name)
     (((Ok $listing $question) $question)
      ($refused $refused))))
!(println! (question-of "tests/langdef/notation/families.module" "step"))
!(println! (question-of "tests/langdef/notation/families.module" "jump"))

; A page that is in no notation is refused at the same place as without a family.
(= (place-of $refused)
   (case $refused
     (((gslt:refused $why ($page (LangDef:AuthoredParseRejected $parser $grammar $source $byte $expected))) (refused $byte))
      ((gslt:refused $why2 (LangDef:AuthoredParseRejected $parser2 $grammar2 $source2 $byte2 $expected2)) (refused $byte2))
      ($other $other))))
!(println!
  (let* (($family (place-of (question-of "tests/langdef/notation/unclosed.module" "step")))
         ($theory (place-of (gslt:read-theory-in "tests/langdef/notation/unclosed.module" "Adding" LNil))))
    (case (both $family $theory)
      (((both (refused $byte) (refused $byte)) (refused at the same place))
       ($other $other)))))
