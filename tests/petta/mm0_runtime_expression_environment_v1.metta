!(import! &self langdef)

; Repeated-variable matching preserves the literal constructor representation.
(= (mm0:test:expression_environment:matched-data $data $data)
   MM0RuntimeMatchedDataV1)

(= (mm0:test:expression_environment:same-data $actual $expected)
   (==
     (collapse
       (mm0:test:expression_environment:matched-data
         (quote $actual) (quote $expected)))
     (MM0RuntimeMatchedDataV1)))

(= (mm0:expr:name:set)
   (quote (cons (cp 115) (cons (cp 101) (cons (cp 116) nil)))))
(= (mm0:expr:name:wff)
   (quote (cons (cp 119) (cons (cp 102) (cons (cp 102) nil)))))
(= (mm0:expr:name:raw)
   (quote (cons (cp 114) (cons (cp 97) (cons (cp 119) nil)))))
(= (mm0:expr:name:imp)
   (quote (cons (cp 105) (cons (cp 109) (cons (cp 112) nil)))))
(= (mm0:expr:name:all)
   (quote (cons (cp 97) (cons (cp 108) (cons (cp 108) nil)))))
(= (mm0:expr:name:rawc)
   (quote (cons (cp 114) (cons (cp 97) (cons (cp 119) (cons (cp 99) nil))))))
(= (mm0:expr:name:x) (quote (cons (cp 120) nil)))
(= (mm0:expr:name:ph) (quote (cons (cp 112) (cons (cp 104) nil))))

(= (mm0:expr:scalars:imp-ph-ph)
   (MM0MathScalarsConsV1 (cp 105)
     (MM0MathScalarsConsV1 (cp 109)
       (MM0MathScalarsConsV1 (cp 112)
         (MM0MathScalarsConsV1 (cp 32)
           (MM0MathScalarsConsV1 (cp 112)
             (MM0MathScalarsConsV1 (cp 104)
               (MM0MathScalarsConsV1 (cp 32)
                 (MM0MathScalarsConsV1 (cp 112)
                   (MM0MathScalarsConsV1
                     (cp 104) MM0MathScalarsNilV1))))))))))
(= (mm0:expr:scalars:all-x-ph)
   (MM0MathScalarsConsV1 (cp 97)
     (MM0MathScalarsConsV1 (cp 108)
       (MM0MathScalarsConsV1 (cp 108)
         (MM0MathScalarsConsV1 (cp 32)
           (MM0MathScalarsConsV1 (cp 120)
             (MM0MathScalarsConsV1 (cp 32)
               (MM0MathScalarsConsV1 (cp 112)
                 (MM0MathScalarsConsV1
                   (cp 104) MM0MathScalarsNilV1)))))))))
(= (mm0:expr:scalars:all-ph-ph)
   (MM0MathScalarsConsV1 (cp 97)
     (MM0MathScalarsConsV1 (cp 108)
       (MM0MathScalarsConsV1 (cp 108)
         (MM0MathScalarsConsV1 (cp 32)
           (MM0MathScalarsConsV1 (cp 112)
             (MM0MathScalarsConsV1 (cp 104)
               (MM0MathScalarsConsV1 (cp 32)
                 (MM0MathScalarsConsV1 (cp 112)
                   (MM0MathScalarsConsV1
                     (cp 104) MM0MathScalarsNilV1))))))))))
(= (mm0:expr:scalars:imp-x-ph)
   (MM0MathScalarsConsV1 (cp 105)
     (MM0MathScalarsConsV1 (cp 109)
       (MM0MathScalarsConsV1 (cp 112)
         (MM0MathScalarsConsV1 (cp 32)
           (MM0MathScalarsConsV1 (cp 120)
             (MM0MathScalarsConsV1 (cp 32)
               (MM0MathScalarsConsV1 (cp 112)
                 (MM0MathScalarsConsV1
                   (cp 104) MM0MathScalarsNilV1)))))))))
(= (mm0:expr:scalars:rawc)
   (MM0MathScalarsConsV1 (cp 114)
     (MM0MathScalarsConsV1 (cp 97)
       (MM0MathScalarsConsV1 (cp 119)
         (MM0MathScalarsConsV1
           (cp 99) MM0MathScalarsNilV1)))))

(= (mm0:expr:context)
   (let* (($x (mm0:expr:name:x))
          ($set (mm0:expr:name:set))
          ($ph (mm0:expr:name:ph))
          ($wff (mm0:expr:name:wff)))
     (quote
       (cons
         (MM0BinderV1
           MM0BoundBinderKindV1
           (MM0NamedBinderV1 $x)
           (MM0TypeV1 $set nil))
         (cons
           (MM0BinderV1
             MM0RegularBinderKindV1
             (MM0NamedBinderV1 $ph)
             (MM0TypeV1 $wff (cons $x nil)))
           nil)))))

(= (mm0:expr:source-state)
   (let $mm0-langdef (langdef:load "langdef/mm0/langdef.metta")
     (let
       (LangDef:ParseAccepted MM0TextualV1 $digest ($ast))
       (langdef:parse-file $mm0-langdef
         "tests/langdef/mm0/expression_environment_positive.mm0")
       (let
         (gslt:result:MM0SourceEnvironmentFromAstV1:1000
           MM0AcceptedV1 $state $history)
         (gslt:fn:MM0SourceEnvironmentFromAstV1:1000 $ast)
         (quote $state)))))

; Each canary reports independently: one mismatch cannot hide later evidence.
(= (mm0:expr:check-expression $scalars $expected $accepted $mismatch)
   (let* (($state (mm0:expr:source-state))
          ($context (mm0:expr:context)))
     (if
       (mm0:test:expression_environment:same-data
         (collapse
           (gslt:mode:MM0RuntimeExpressionElaborateV1:11110
             NatZeroV1 $state $context $scalars))
         (quote
           ((gslt:result:MM0RuntimeExpressionElaborateV1:11110
              $expected))))
       $accepted
       $mismatch)))

(= (mm0:expr:check-provable $scalars $expected $accepted $mismatch)
   (let* (($state (mm0:expr:source-state))
          ($context (mm0:expr:context)))
     (if
       (mm0:test:expression_environment:same-data
         (collapse
           (gslt:mode:MM0RuntimeProvableExpressionElaborateV1:11110
             NatZeroV1 $state $context $scalars))
         (quote
           ((gslt:result:MM0RuntimeProvableExpressionElaborateV1:11110
              $expected))))
       $accepted
       $mismatch)))

!(let* (($imp (mm0:expr:name:imp))
         ($ph (mm0:expr:name:ph))
         ($wff (mm0:expr:name:wff)))
   (mm0:expr:check-expression
     (mm0:expr:scalars:imp-ph-ph)
     (quote
       (MM0ExpressionAcceptedV1
         (MM0ExpressionTermApplicationV1
           $imp
           (MM0ExpressionArgumentsConsV1
             (MM0ExpressionVariableV1 $ph $wff)
             (MM0ExpressionArgumentsConsV1
               (MM0ExpressionVariableV1 $ph $wff)
               MM0ExpressionArgumentsNilV1))
           $wff)
         $wff))
     MM0RuntimeExpressionImplicationAcceptedV1
     MM0RuntimeExpressionImplicationMismatchV1))

!(let* (($all (mm0:expr:name:all))
         ($x (mm0:expr:name:x))
         ($set (mm0:expr:name:set))
         ($ph (mm0:expr:name:ph))
         ($wff (mm0:expr:name:wff)))
   (mm0:expr:check-expression
     (mm0:expr:scalars:all-x-ph)
     (quote
       (MM0ExpressionAcceptedV1
         (MM0ExpressionTermApplicationV1
           $all
           (MM0ExpressionArgumentsConsV1
             (MM0ExpressionVariableV1 $x $set)
             (MM0ExpressionArgumentsConsV1
               (MM0ExpressionVariableV1 $ph $wff)
               MM0ExpressionArgumentsNilV1))
           $wff)
         $wff))
     MM0RuntimeExpressionBoundApplicationAcceptedV1
     MM0RuntimeExpressionBoundApplicationMismatchV1))

!(let $ph (mm0:expr:name:ph)
   (mm0:expr:check-expression
     (mm0:expr:scalars:all-ph-ph)
     (quote
       (MM0ExpressionRefusedV1
         (MM0RefusedBoundArgumentKindV1
           NatZeroV1 $ph MM0RegularBinderKindV1)))
     MM0RuntimeExpressionBoundArgumentKindRefusedV1
     MM0RuntimeExpressionBoundArgumentKindMismatchV1))

!(let* (($x (mm0:expr:name:x))
         ($set (mm0:expr:name:set))
         ($wff (mm0:expr:name:wff)))
   (mm0:expr:check-expression
     (mm0:expr:scalars:imp-x-ph)
     (quote
       (MM0ExpressionRefusedV1
         (MM0RefusedExpressionSortV1
           NatZeroV1
           (MM0ExpressionVariableV1 $x $set)
           $wff $set)))
     MM0RuntimeExpressionSortMismatchRefusedV1
     MM0RuntimeExpressionSortMismatchMismatchV1))

!(let* (($imp (mm0:expr:name:imp))
         ($ph (mm0:expr:name:ph))
         ($wff (mm0:expr:name:wff)))
   (mm0:expr:check-provable
     (mm0:expr:scalars:imp-ph-ph)
     (quote
       (MM0ExpressionAcceptedV1
         (MM0ExpressionTermApplicationV1
           $imp
           (MM0ExpressionArgumentsConsV1
             (MM0ExpressionVariableV1 $ph $wff)
             (MM0ExpressionArgumentsConsV1
               (MM0ExpressionVariableV1 $ph $wff)
               MM0ExpressionArgumentsNilV1))
           $wff)
         $wff))
     MM0RuntimeProvableExpressionAcceptedV1
     MM0RuntimeProvableExpressionMismatchV1))

!(let $raw (mm0:expr:name:raw)
   (mm0:expr:check-provable
     (mm0:expr:scalars:rawc)
     (quote
       (MM0ExpressionRefusedV1
         (MM0RefusedNonProvableSortV1 NatZeroV1 $raw)))
     MM0RuntimeProvableExpressionNonProvableRefusedV1
     MM0RuntimeProvableExpressionNonProvableMismatchV1))
