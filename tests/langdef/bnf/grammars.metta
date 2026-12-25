; Grammars for tests: from their text, with words that can also be names, and
; what a parser answers in a short form.
!(import! &self (library lib_lbnf))
!(import! &self (library langdef))
!(import! &self str)

(= (words:syntax $text $start)
   (let (LbnfReadValueV1 $binding $origin $document) (lbnf:read-text $text)
     (lbnf:lower-document $document "Words" $start (SyntaxLexicalPolicyV1 bnfc-documented))))
(= (words:one $word $syntax)
   (let (SyntaxGSLTInspectionV1 $language
          (GSLTParserProfileLayerV2 $name $root $classes $states
            (ParserTokenLayerV1 $base $tokens $comments $metadata $entries))
          $policy $origins)
        (langdef:inspect-syntax-gslt $syntax)
     (langdef:syntax-gslt $language
       (GSLTParserProfileLayerV2 $name $root $classes $states
         (ParserTokenLayerV1 $base $tokens
           (LCons (ParserSoftKeywordV1 $word "parser" $word (SyntaxOriginV1 "words" $word)) $comments)
           $metadata $entries))
       $policy $origins)))

; A tree as its label and the texts of its parts
(= (words:tree $tree)
   (case $tree
     (((LbnfAstNodeV1 $c $label $s $children) (let $below (words:tree $children) ($label $below)))
      ((LbnfAstListV1 $c2 $s2 $items) (words:tree $items))
      ((LCons $a $b) (let* (($x (words:tree $a)) ($y (words:tree $b))) (cons-atom $x $y)))
      (LNil ())
      ((LbnfAstTokenV1 $k $lex $value $p $o $r) (words:text $value))
      ($other $other))))
(= (words:text $value)
   (case $value
     (((bnf-v1:text-nil) "")
      ((bnf-v1:text-cons $c $more)
       (let* (($rest (words:text $more)) ($one (str:from-codepoints ($c)))) (str:concat $one $rest)))
      ($other $other))))
