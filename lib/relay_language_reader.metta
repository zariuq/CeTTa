; Compile an authored syntax entirely from the supplied module text.
!(import-as! &self lib_module module)
!(import! &self langdef)

; This observer requires one complete tree. Do not select by parser
; scheduling, even if the returned trees look alike.
(= (reader:unique $parser $text)
   (reader:single (langdef:parser-parse-text $parser $text)))
(= (reader:single $result)
   (case $result
     (((ParserAcceptedV1 ($tree) $span) (Parsed $tree))
      ((ParserAcceptedV1 $trees $span) (Refused multiplicity (size-atom $trees)))
      ((ParserIncompleteV1 $at $offset $detail) (Pending parser))
      ($bad (Refused parse $bad)))))

(= (reader:compile $ns $name $start $module-source)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($module (module:read-text $reader $ns $module-source))
          ($_ (langdef:close-parser $reader))
          ($theory (module:assemble $module "Syntax" LNil LNil OriginViewV1 $ns))
          ($language (module:language $theory $name $start (SyntaxLexicalPolicyV1 bnfc-documented)))
          ($syntax (module:language-syntax $language)))
     (langdef:compile-parser $syntax auto)))
