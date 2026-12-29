; Read only values supplied by the library or by the current document.
; The syntax service owns the parser. Its handle is closed before the
; declaration or the diagnostic leaves the reader.
!(import! &self langdef)
!(import-as! &self lib_lbnf lbnf)
!(import! &self reader)
!(import-as! &self lib_module module)

(= (compiler:document $text)
   (case (lbnf:bootstrap-document)
     (((LbnfDocumentV1 $name $rows)
       (let* (($syntax (lbnf:lower-document (LbnfDocumentV1 $name $rows)
                         "LbnfReaderV1" "Grammar" (SyntaxLexicalPolicyV1 bnfc-documented)))
              ($parser (langdef:compile-parser $syntax auto))
              ($answer (reader:unique $parser $text))
              ($_ (langdef:close-parser $parser)))
         (case $answer
           (((Parsed $tree)
             (case (lbnf:document-from-ast (sha256 $text) $tree)
               (((LbnfDocumentV1 $source $decls) (SourceGrammar (LbnfDocumentV1 $source $decls)))
                ($bad $bad))))
            ($bad $bad)))))
      ($other (gslt:no-reading grammar)))))

(= (compiler:soft-words $syntax)
   (case (langdef:inspect-syntax-gslt $syntax)
     (((SyntaxGSLTInspectionV1 $language
        (GSLTParserProfileLayerV2 $name $root $classes $states
          (ParserTokenLayerV1 $base $tokens $comments $metadata $entries)) $policy $origins)
       (let $rule (ParserSoftKeywordV1 "every keyword" "all" "parser" (SyntaxOriginV1 "words-as-names" 0))
         (langdef:syntax-gslt $language (GSLTParserProfileLayerV2 $name $root $classes $states
           (ParserTokenLayerV1 $base $tokens (LCons $rule $comments) $metadata $entries)) $policy $origins)))
      ($none $syntax))))

(= (gslt:grammar-document)
   (case (compiler:document (compiler:module-grammar))
     (((SourceGrammar $document) (Ok $document)) ($other $other))))
(= (gslt:grammar-cached $category $use $reason)
   (case (gslt:grammar-document)
     (((Ok $document)
       (let (Entry $grammar $start) (gslt:grammar-entry $category $document)
         (case (gslt:module-syntax $grammar $start)
           (((SyntaxGSLTAdmittedV1 $entry)
             (Uncached (langdef:compile-parser (SyntaxGSLTAdmittedV1 $entry) auto)))
            ($bad (gslt:invalid $reason $bad))))))
      ($other $other))))
(= (gslt:category-reader $category)
   (case (gslt:grammar-cached $category reader "the module grammar has no matching entry")
     (((Uncached $parser) (gslt:reader $parser)) ($other $other))))

; Use the complete trees in the value parser's response. This retains
; every alternative without a mutable memo table or a forest handle.
(= (concrete:trees-from (note:notation $parser $map $tables) $text $count)
   (case (langdef:parser-parse-text $parser $text)
     (((ParserAcceptedV1 $trees $span)
       (Ok (note:trees (gslt:tuple-list $trees) (note:notation LNil $map $tables) none)))
      ($other $other))))
(= (concrete:row-readings $t $scope $elements) (concrete:read-row $t $scope $elements))
(= (concrete:part-ways $parts $k)
   (case $k
     (((note:as $mode $j) (concrete:ways-in $mode (concrete:part-ways $parts $j)))
      ($key (gslt:get-or (gslt:lookup-type $parts $key) LNil)))))
(= (concrete:part-names $parts $k)
   (gslt:dedup (concrete:names-in-ways (concrete:part-ways $parts $k))))
(= (concrete:rules $env $seen LNil $rules) $rules)
(= (concrete:rules $env $seen (LCons $what $todo) $rules)
   (let $name (concrete:name-of $what)
     (if (gslt:member $name $seen) (concrete:rules $env $seen $todo $rules)
       (let $alternatives (concrete:alternatives $env $what)
         (concrete:rules $env (LCons $name $seen) (concrete:asked $alternatives $todo)
                         (concrete:named-rules $name $alternatives $rules))))))

(= (written:position (note:place (SourceText $source) $byte) $text $i)
   (let* (($before (str:concat (str:byte-slice $source 0 $byte) (str:char-slice $text 0 $i)))
          ($lines (gslt:tuple-list (str:split "\n" $before))) ($last (gslt:last-or $lines "")))
     (note:position (gslt:length $lines) (+ (str:char-length $last) 1))))
; The alternate grammar changes only the contents of rule blocks.
; A failure at the first byte or after a complete module therefore
; cannot be repaired by reading its rules in a different notation.
(= (guest:needs-rules $parser $text $issue)
   (case $issue
     (((ParserRejectedV1 $_ $offset $wanted)
       (if (== $offset 0) False
           (case (reader:unique $parser (str:byte-slice $text 0 $offset))
             (((Parsed $whole) False) ($short True)))))
      ((ParserLexicalRejectedV1 $_1 $offset $reason) (> $offset 0))
      ($other False))))
(= (guest:read-written $syntax $text $issue)
   (if (not (guest:needs-rules $syntax $text $issue)) (Refused parse $issue)
     (case (gslt:grammar-cached rule-texts parser "the grammar of rules as texts did not parse")
       (((Uncached $parser)
         (let* (($result (reader:unique $parser $text)) ($_ (langdef:close-parser $parser)))
           (case $result
             (((Parsed $tree) (gslt:decode-document (written:with-rows (SourceText $text) $text $tree)))
              ((Pending $why) (Pending $why))
              ((Refused multiplicity $n) $result)
              ($other (Refused parse $issue))))))
        ($bad $bad)))))

; A syntax miss alone can select the module builder grammar. The
; compiler owns entry selection, import traversal and assembly. Every
; dependency has to be present in the caller's closed document catalog.
(= (guest:module-value $key $parsed)
   (case $parsed
     (((ParserIncompleteV1 $_ $_1 $_2) (Pending parser))
      ((ParserAcceptedV1 ($tree) $span)
       (case (module:finish-read $key $parsed)
         (((ModuleRefusedV1 incomplete $_3 $_4) (Pending parser))
          ($module $module))))
      ($miss none))))

(= (builder:dependency $reader $docs $key)
   (case (guest:lookup $docs $key)
     (((some $text) (guest:module-value $key (langdef:parser-parse-text $reader $text)))
      (none none))))

(= (guest:builders $text $docs $issue)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($key (sha256 $text))
          ($module (guest:module-value $key (langdef:parser-parse-text $reader $text)))
          ($result (case $module
             (((ModuleValueV1 $_ $_1 $imports $_2 $_3 $_4 $_5)
               (case (builder:imports $reader $docs $key $imports LNil)
                 (((Ok $seen) (Resolved $key (builder:catalog $seen) (BuilderSource $module)))
                  ($bad $bad))))
              (none (Refused parse $issue))
              ((Pending $why) (Pending $why))
              ($error (builder:issue $key $error)))))
          ($_6 (langdef:close-parser $reader)))
     $result))

(= (guest:other-grammar $text $docs $issue)
   (case $issue
     (((ParserRejectedV1 $_ $_1 $_2) (guest:builders $text $docs $issue))
      ((ParserLexicalRejectedV1 $_ $_1 $_2) (guest:builders $text $docs $issue))
      ($other (Refused parse $issue)))))

(= (guest:selection $env $scope $source $entry)
   (case $source
     (((BuilderSource $module) (builder:select $env $module $entry $scope))
      ((ModuleSource $module $blocks)
       (case (gslt:entry-in $env $scope $module $entry)
         (((gslt:theory-value $name $value) (gslt:theory-document $name $value $blocks))
          ($bad $bad)))))))
