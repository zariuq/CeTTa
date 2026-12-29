; Additional whitespace accepted by CeTTa's .module profile. The native
; reader compiles the same declaration together with the name classes.
(= (gslt:module-trivia) "comment \"/-\" \"-/\" ;")

(= (gslt:id-initial)
   (rx-alt
     (rx-alt
       (rx-alt (rx-range (cp 65) (cp 90)) (rx-char (cp 95)))
       (rx-alt (rx-range (cp 97) (cp 122)) (rx-range (cp 192) (cp 214))))
     (rx-alt
       (rx-alt
         (rx-alt (rx-range (cp 216) (cp 246)) (rx-range (cp 248) (cp 383)))
         (rx-alt (rx-range (cp 913) (cp 927)) (rx-range (cp 929) (cp 930))))
       (rx-alt
         (rx-alt (rx-range (cp 932) (cp 937)) (rx-range (cp 945) (cp 954)))
         (rx-alt (rx-range (cp 956) (cp 1019))
           (rx-alt (rx-range (cp 7936) (cp 8190))
             (rx-alt (rx-range (cp 8448) (cp 8527)) (rx-range (cp 119964) (cp 120223)))))))))

(= (gslt:id-suffix)
   (rx-alt (gslt:id-initial)
     (rx-alt
       (rx-alt (rx-char (cp 39)) (rx-range (cp 48) (cp 57)))
       (rx-alt
         (rx-alt (rx-range (cp 7522) (cp 7530)) (rx-char (cp 8242)))
         (rx-alt (rx-range (cp 8320) (cp 8329))
           (rx-alt (rx-range (cp 8336) (cp 8348)) (rx-char (cp 11388))))))))

(= (gslt:in-alphabet $n (rx-char (cp $c))) (== $c $n))
(= (gslt:in-alphabet $n (rx-range (cp $a) (cp $b))) (and (<= $a $n) (<= $n $b)))
(= (gslt:in-alphabet $n (rx-alt $left $right))
   (if (gslt:in-alphabet $n $left) True (gslt:in-alphabet $n $right)))

; Transform also accepts ! and ? as suffixes in display hints.
(= (gslt:display-suffix $points)
   (if (== (size-atom $points) 0) True
     (let $cp (car-atom $points)
       (if (or (or (== $cp 33) (== $cp 63)) (gslt:in-alphabet $cp (gslt:id-suffix)))
           (gslt:display-suffix (cdr-atom $points)) False))))
(= (gslt:display-name $name)
   (if (str:is-all-in word $name)
       (or (str:is-initial-in alpha $name) (str:starts-with $name "_"))
       (let $points (str:codepoint-values $name)
         (if (gslt:in-alphabet (car-atom $points) (gslt:id-initial))
             (gslt:display-suffix (cdr-atom $points)) False))))

; Give the built-in Ident declaration a new alphabet and origin. Preserve
; custom tokens, layout, productions, comments and their declaration sites.
; A Sign, in a text that is read later, is a character that begins no name and no number.
; A Hole, a variable of the program in a text, is what the grammar gives and a name after it; a HoleCall has a bracket too.
(= (gslt:module-token-classes LNil) LNil)
(= (gslt:module-token-classes (LCons $decl $rest))
   (case $decl
     (((RegularTokenDeclV1 "Ident" (bnfc-builtin-token "Ident") $_old TokenIdentV1 $_origin)
       (LCons (RegularTokenDeclV1 "Ident" (bnfc-builtin-token "Ident")
                (rx-seq (gslt:id-initial) (rx-star (gslt:id-suffix))) TokenIdentV1
                (SyntaxOriginV1 "ModuleV1:identifier-alphabet" "Ident"))
              (gslt:module-token-classes $rest)))
      ((RegularTokenDeclV1 "Sign" $tag $any $kind $origin)
       (LCons (RegularTokenDeclV1 "Sign" $tag (rx-minus $any (rx-alt (gslt:id-initial) (rx-range (cp 48) (cp 57)))) $kind $origin)
              (gslt:module-token-classes $rest)))
      ((RegularTokenDeclV1 "Hole" $tag2 $begin $kind2 $origin2)
       (LCons (RegularTokenDeclV1 "Hole" $tag2 (rx-seq $begin (rx-seq (gslt:id-initial) (rx-star (gslt:id-suffix)))) $kind2 $origin2)
              (gslt:module-token-classes $rest)))
      ((RegularTokenDeclV1 "HoleCall" $tag3 $begin3 $kind3 $origin3)
       (LCons (RegularTokenDeclV1 "HoleCall" $tag3
                (rx-seq $begin3 (rx-seq (gslt:id-initial) (rx-seq (rx-star (gslt:id-suffix)) (rx-char (cp 91))))) $kind3 $origin3)
              (gslt:module-token-classes $rest)))
      ($other (LCons $other (gslt:module-token-classes $rest))))))

; A word of the grammar is a name wherever the grammar cannot take the word.
(= (gslt:module-syntax $document $start)
   (let* (($plain (lbnf:lower-document $document "ModuleV1" $start (SyntaxLexicalPolicyV1 bnfc-documented)))
          ($syntax (langdef:words-as-names $plain)))
     (case $syntax
       (((SyntaxGSLTAdmittedV1 $_entry)
         (let (SyntaxGSLTInspectionV1 $language
                (GSLTParserProfileLayerV2 $name $root $classes $states
                  (ParserTokenLayerV1 $base $tokens $comments $metadata $entries)) $policy $origins)
              (langdef:inspect-syntax-gslt $syntax)
           (let $profile (GSLTParserProfileLayerV2 $name $root $classes $states
                           (ParserTokenLayerV1 $base (gslt:module-token-classes $tokens)
                             $comments $metadata $entries))
             (langdef:syntax-gslt $language $profile $policy $origins))))
        ($refused $refused)))))
