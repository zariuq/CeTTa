; Equations and rewrites carry their declaration origins through a join.
; At the boundary, qualify only names used by more than one declaration.
(= (gslt:transform-rule-names LNil) LNil)
(= (gslt:transform-rule-names (LCons (item $origin $label $body) $rest))
   (let $tail (gslt:transform-rule-names $rest)
     (case $body
       (((dequation (equation $name $c $ps $l $r $b)) (LCons $name $tail))
        ((drewrite (rewrite $name $c $ps $l $r $b)) (LCons $name $tail))
        ((dinference $name $c $ps $goal) (LCons $name $tail))
        ($other $tail)))))

(= (gslt:rule-prefix-used $prefix LNil) False)
(= (gslt:rule-prefix-used $prefix (LCons $name $rest))
   (if (str:starts-with $name $prefix) True (gslt:rule-prefix-used $prefix $rest)))
(= (gslt:unused-rule-prefix $prefix $names)
   (if (gslt:rule-prefix-used $prefix $names)
       (gslt:unused-rule-prefix (str:concat "@" $prefix) $names)
       $prefix))
(= (gslt:qualify-rules LNil $repeated $prefix) LNil)
(= (gslt:qualify-rules (LCons (item $origin $label $body) $rest) $repeated $prefix)
   (let $named
     (case (Pair $label $body)
       (((Pair (lbl equation $qualified) (dequation (equation $name $c $ps $l $r $b)))
         (if (gslt:member $name $repeated)
             (dequation (equation (str:concat $prefix $qualified) $c $ps $l $r $b))
             $body))
        ((Pair (lbl rewrite $qualified) (drewrite (rewrite $name $c $ps $l $r $b)))
         (if (gslt:member $name $repeated)
             (drewrite (rewrite (format-args "{}{}:rewrite" ($prefix $qualified)) $c $ps $l $r $b))
             $body))
        ($other $body)))
     (LCons (item $origin $label $named) (gslt:qualify-rules $rest $repeated $prefix))))

(= (gslt:qualify-rule-names (gvalue $items $exports $origins $collections $bare))
   (let* (($names (gslt:transform-rule-names $items))
          ($tuple (gslt:list-to-tuple $names))
          ($unique (unique-atom $tuple)))
     (if (== (size-atom $tuple) (size-atom $unique))
         (gvalue $items $exports $origins $collections $bare)
         (let $repeated (gslt:tuple-list (gslt:distinct (subtraction-atom $tuple $unique)))
           (gvalue (gslt:qualify-rules $items $repeated (gslt:unused-rule-prefix "@" $names))
                   $exports $origins $collections $bare)))))

; ---- the module ----
; Resolve declaration origins after module application and qualification.
(= (literal:label (drewrite (rewrite $name $_ $_2 $_3 $_4 $_5))) (rewrite $name))
(= (literal:label (dequation (equation $name $_ $_2 $_3 $_4 $_5))) (equation $name))
(= (literal:label (dinference $name $_ $_2 $_3)) (inference $name))

(= (literal:labels LNil $owners) LNil)
(= (literal:labels (LCons (CarrierDecl $origin $name $result $kind $_element $_marked) $rest) $owners)
   (let $tail (literal:labels $rest $owners)
     (case (gslt:lookup-type $owners $origin)
       ((none $tail)
        ((some named) (LCons ($name (named (some (tbase $result)) $kind)) $tail))
        ((some $mode) (LCons ($name $mode) $tail))))))

(= (literal:resolve $carriers $sites LNil) LNil)
(= (literal:resolve $carriers $sites (LCons (item $key $_ $body) $items))
   (let $tail (literal:resolve $carriers $sites $items)
     (case (gslt:lookup-type $sites $key)
       ((none $tail)
        ((some $owners)
         (LCons ((literal:label $body) (literal:labels $carriers $owners)) $tail))))))

(= (gslt:call-telescopes LNil) LNil)
(= (gslt:call-telescopes (LCons (djudgment $name $fields $_arity $_observation) $rest))
   (LCons ($name $fields) (gslt:call-telescopes $rest)))

(= (gslt:declared-types $types (gvalue $items $_exports $_origins $_collections (Notation $marked $sites $_written $_order)) $eqs $rules)
   (let $calls (if (or (gslt:any-decl-calls $eqs) (gslt:any-decl-calls $rules))
                   (gslt:call-telescopes (gslt:items-of-kind judgment $items)) LNil)
     (if (and (== $sites LNil) (== $calls LNil)) $types
         (DeclaredTypes $types
           (if (== $sites LNil) LNil (literal:resolve (literal:carriers $marked $items) $sites $items))
           $calls))))

(= (literal:scopes $types)
   (case $types
     (((PreparedTypes $raw $_) (literal:scopes $raw))
      ((Supported $raw $_extra $_roots) (literal:scopes $raw))
      ((DeclaredTypes $_raw $sites $_calls) $sites)
      ($_2 LNil))))

(= (gslt:declared-calls $types)
   (case $types
     (((PreparedTypes $raw $_) (gslt:declared-calls $raw))
      ((Supported $raw $_extra $_roots) (gslt:declared-calls $raw))
      ((DeclaredTypes $_raw $_sites $calls) $calls)
      ($_2 LNil))))

; Change only the menu for an omitted constructor. All named constructors
; remain in the index, including those with structural collection arguments.
(= (literal:select $owners LNil) LNil)
(= (literal:select $owners (LCons $rule $rules))
   (let $tail (literal:select $owners $rules)
     (case (gslt:lookup-type $owners (gslt:rule-label $rule))
       ((none $tail)
        ((some (named $_ $_2)) $tail)
        ((some $_3) (LCons $rule $tail))))))
(= (literal:index $owners (TermIndex $map $has $bare $list))
   (TermIndex $map $has (literal:select $owners $bare) $list))
(= (literal:index $owners (TermIndexRef $id $has $bare $nonstr $sigs))
   (TermIndexRef $id $has (literal:select $owners $bare) $nonstr $sigs))
(= (literal:raw $types)
   (case $types (((PreparedTypes $raw $_) $raw) ($_2 $types))))
(= (literal:local $types $key $owners)
   (case $types
     (((Supported $raw $extra $roots) (Supported (literal:local $raw $key $owners) $extra $roots))
      ((DeclaredTypes $raw $_ $calls) (DeclaredTypes $raw (LCons ($key $owners) LNil) $calls))
      ($_2 $types))))
(= (literal:at (language $name $types $terms $eqs $rules) $key)
   (let $lang (language $name $types $terms $eqs $rules)
     (case (gslt:lookup-type (literal:scopes $types) $key)
       ((none $lang)
        ((some $owners)
         (let $idx (gslt:language-term-index (gslt:prepare-language $lang))
           (language $name (PreparedTypes (literal:local (literal:raw $types) $key $owners)
                                          (literal:index $owners $idx))
             $terms $eqs $rules)))))))

(= (literal:argument-error (language $name $types $terms $eqs $rules) $type $term)
   (let* (($lang (language $name $types $terms $eqs $rules))
          ($owners (case (literal:scopes $types)
                     (((LCons ((inference $_) $xs) LNil) $xs) ($_2 LNil))))
          ($reading (gslt:rekind (diagnose $owners) (gslt:language-term-index $lang) (some $type) $term)))
     (case (gslt:bad-in $reading)
       (((some $bad) $bad)
        (none (gslt:bad "a judgment argument has the wrong sort" ($term $type)))))))

(= (gslt:unwrap-types $types)
   (case $types
     (((PreparedTypes $raw $_) (gslt:unwrap-types $raw))
      ((DeclaredTypes $raw $_sites $_calls) $raw)
      ($plain $plain))))
(= (gslt:language-types (language $name $types $terms $equations $rules)) (gslt:unwrap-types $types))
(= (gslt:language-terms (language $name $types $terms $equations $rules))
   (case $types
     (((PreparedTypes $_raw (TermIndexRef $id $_has $_bare $_other $_signatures)) (gslt:ref-all-terms $id))
      ($_ $terms))))
(= (gslt:language-term-index (language $name $types $terms $equations $rules))
   (case $types
     (((PreparedTypes $_ $idx) $idx)
      ($plain $terms))))
(= (gslt:prepare-language (language $name $types $terms $equations $rules))
   (case $types
     (((PreparedTypes $_raw $_idx) (language $name $types $terms $equations $rules))
      ($plain (language $name (PreparedTypes $plain (gslt:index-terms $terms)) $terms $equations $rules)))))
(= (gslt:decl-has-calls $decl)
   (not (== (gslt:schema-calls (gslt:decl-schema $decl)) LNil)))
(= (gslt:any-decl-calls LNil) False)
(= (gslt:any-decl-calls (LCons $d $ds))
   (if (gslt:decl-has-calls $d) True (gslt:any-decl-calls $ds)))
(= (gslt:open-prepared-language (language $name $types $terms $equations $rules))
   (let* (($raw (literal:raw $types))
          ($all-terms (gslt:language-terms (language $name $types $terms $equations $rules)))
          ($base (gslt:open-term-index-with $all-terms none))
          ((TermIndexRef $id $has $bare $nonstr $_signatures) $base)
          ($sigs (if (or (gslt:any-decl-calls $equations) (gslt:any-decl-calls $rules))
                     (some (gslt:infer-signatures $base (gslt:append $equations $rules)))
                     (case $types
                       (((PreparedTypes $_types (TermIndexRef $_old $_indexed $_carrier $_other $prev)) $prev)
                        ($_ none))))))
     (language $name (PreparedTypes $raw (TermIndexRef $id $has $bare $nonstr $sigs)) LNil LNil LNil)))
(= (gslt:close-prepared-language $lang)
   (case $lang
     (((language $_name (PreparedTypes $_types $idx) $_terms $_eqs $_rules) (gslt:close-term-index $idx))
      ($_ ok))))
(= (gslt:finish-prepared-language $lang $results)
   (let $_ (gslt:close-prepared-language $lang)
     (if (== $results ()) (empty) (superpose $results))))

; The expected sort determines where the author can omit a head in
; notation. The same declarations and operations feed both consumers.
; A whole-language inference pass is optional and cannot change them.
(= (gslt:language-of $name $value)
   (case (gslt:flatten-value by-sort $value)
     (((Flat $types $declared-terms $eqs $rws)
       (let* (((gvalue $items $_ $_1 $_2 $_3) $value)
              ($terms (ranked:signature $types $declared-terms $eqs $rws $items))
              ($implicit (gslt:dedup (gslt:undeclared (gslt:used-sorts $terms) $types)))
              ($known (gslt:append $types $implicit))
              ($idx (gslt:index-terms $terms))
              ($declared (gslt:declared-types $known $value $eqs $rws)))
         (language $name $declared $terms
           (gslt:represent-decls $declared $idx $eqs) (gslt:represent-decls $declared $idx $rws)))))))
; the sorts of a language: its relations' signatures, then its equations' and rules' variables read with them
(= (gslt:check $lang)
   (case (gslt:bad-in $lang)
     (((some (gslt:bad $why $what)) (gslt:invalid $why $what))
      (none
        (case $lang
          (((language $n $types $terms $eqs $rws)
            (let $idx (gslt:language-term-index (gslt:prepare-language (language $n $types $terms $eqs $rws)))
              (case (gslt:infer-signatures $idx (gslt:append $eqs $rws))
                (((Ok $rs)
                  (case (gslt:infer-decls $idx $rs $eqs)
                    (((Ok $eqs2)
                      (case (gslt:infer-decls $idx $rs $rws)
                        (((Ok $rws2) (gslt:language (language $n $types $terms $eqs2 $rws2)))
                         ((Err $why) (gslt:invalid "the variables of a rule have no unique sort" $why)))))
                     ((Err $why) (gslt:invalid "the variables of an equation have no unique sort" $why)))))
                 ((Err $why) (gslt:invalid "the arguments of a relation have no unique sort" $why))))))))))))

(= (gslt:grammar-path) (str:concat (system:runtime-root) "/langdef/parsers/module_v1.cf"))

; Process-local cache for the fixed module grammar, keyed by category, path,
; and exact file text. Any change to the grammar file invalidates the entry and
; closes the previously pinned parser handle; failed readings are never cached.
!(bind! &gslt-grammar-cache (new-space))

(= (gslt:module-format $text)
   (lbnf:read-text (str:concat $text (str:concat "\n" (gslt:module-trivia)))))

(= (gslt:grammar-load-fresh $text $category $tag $reason)
   (let $read (gslt:module-format $text)
     (case (lbnf:finish-read $read)
       (((LbnfReadValueV1 $binding $origin $document)
         (let* (((Entry $grammar $start) (gslt:grammar-entry $category $document))
                ($syntax (gslt:module-syntax $grammar $start)))
           (case $syntax
             (((SyntaxGSLTAdmittedV1 $entry) (Ok $syntax (langdef:load-syntax-gslt-parser $syntax)))
              ($issue (gslt:invalid $reason (if (== $tag parser) $issue ($category $issue))))))))
        ($failed (gslt:invalid "the module grammar does not read" $failed))))))

; The entry of a category, and rule-texts for a page with its rules as texts
(= (gslt:grammar-entry $category $document)
   (if (== (Key $category) (Key rule-texts))
       (let $grammar (written:text-grammar $document) (Entry $grammar "ModuleFile"))
       (Entry $document $category)))

(= (gslt:grammar-evict $category)
   (let $_ (collapse
             (match &gslt-grammar-cache (grammar $category $p $t $s $pinned)
               (let* (($_c (langdef:close-authored-parser $pinned))
                      ($_r (remove-atom &gslt-grammar-cache (grammar $category $p $t $s $pinned))))
                 done)))
     done))

(= (gslt:grammar-reload $path $text $category $tag $reason)
   (let $_evicted (gslt:grammar-evict $category)
     (case (gslt:grammar-load-fresh $text $category $tag $reason)
       (((Ok $syn $handle)
         (let $_stored (add-atom &gslt-grammar-cache (grammar $category $path $text $syn $handle))
           (Cached $syn $handle)))
        ($issue $issue)))))

(= (gslt:grammar-cached-at $path $category $tag $reason)
   (let $text (fs:read-text $path)
     (if (== (get-type $text) String)
         (case (collapse (match &gslt-grammar-cache (grammar $category $p $t $s $pinned) ($p $t $s $pinned)))
           (((($p $t $s $pinned))
             (if (and (== $p $path) (== $t $text))
                 (Cached $s $pinned)
                 (gslt:grammar-reload $path $text $category $tag $reason)))
            ($miss (gslt:grammar-reload $path $text $category $tag $reason))))
         (let $_ (gslt:grammar-evict $category)
           (gslt:invalid "the module grammar does not read" $path)))))

(= (gslt:grammar-cached $category $tag $reason)
   (gslt:grammar-cached-at (gslt:grammar-path) $category $tag $reason))

; The grammar itself, (Ok DOCUMENT), kept as long as its file does not change: rules in the notation of a page are read
; with what it says of rules (written:notation).
(= (gslt:grammar-document)
   (let* (($path (gslt:grammar-path)) ($text (fs:read-text $path)))
     (case (collapse (match &gslt-grammar-cache (note:module-grammar $path $text $kept) $kept))
       ((($document) (Ok $document))
        ($none
          (let $read (gslt:module-format $text)
            (case (lbnf:finish-read $read)
              (((LbnfReadValueV1 $binding $origin $document2)
                (let* (($_1 (collapse (match &gslt-grammar-cache (note:module-grammar $p $t $d) (remove-atom &gslt-grammar-cache (note:module-grammar $p $t $d)))))
                       ($_2 (add-atom &gslt-grammar-cache (note:module-grammar $path $text $document2))))
                  (Ok $document2)))
               ($failed (gslt:bad "the module grammar does not read" $failed))))))))))

; the parser of the module format: (gslt:parser PARSER) or the diagnostic
(= (gslt:module-parser)
   (case (gslt:grammar-cached "ModuleFile" parser "the module grammar did not parse")
     (((Cached $syntax $_) (gslt:parser (langdef:load-syntax-gslt-parser $syntax)))
      ((Uncached $parser) (gslt:parser $parser))
      ($issue $issue))))

; Claim terms and sort ascriptions use the corresponding entry of the
; module grammar, including its identifier alphabet.
(= (gslt:pattern-reader) (gslt:category-reader "Pattern"))
(= (gslt:category-reader $category)
   (case (gslt:grammar-cached $category reader "the module grammar has no matching entry")
     (((Cached $syntax $_) (gslt:reader (langdef:load-syntax-gslt-parser $syntax)))
      ((Uncached $parser) (gslt:reader $parser))
      ($issue $issue))))
(= (gslt:read-term $reader $lang $text)
   (case $reader
     (((gslt:reader $parser)
       (case (langdef:parse-authored-text $parser $text)
         (((LangDef:AuthoredParseAccepted $l $h1 $h2 ($tree))
           (let $terms (gslt:language-terms $lang)
             (gslt:represent-term (gslt:language-term-index $lang) (gslt:resolve (gslt:nullaries $terms) LNil (gslt:pattern LNil $tree)))))
          ($rejected (gslt:invalid "the term does not parse" $text)))))
      ($issue $issue))))

(= (gslt:read-at $reader $lang $type $text)
   (case (gslt:read-term $reader $lang $text)
     (((gslt:invalid $why $bad) (empty))
      ($p (gslt:rekind select (gslt:language-term-index $lang) (some $type) $p)))))
(= (gslt:readings $reader $lang $type $text)
   (gslt:dedup (gslt:tuple-list (collapse (gslt:read-at $reader $lang $type $text)))))

; Keep the exact grammar source that supplied the cached admission. A
; different grammar, an ambiguous derivation or an unavailable projection
; leaves the authored recognizer in charge of the already scanned input.
(= (gslt:parse-module-text $parser $source)
   (gslt:project-module-text $parser $source syntax))

; A named projection asks for a closed declared-step program. When the
; presentation needs richer formation the very same forest supplies its
; syntax, including the authored positions for later diagnostics.
(= (gslt:project-module-text $parser $source $view)
   (case (collapse (match &gslt-grammar-cache (grammar "ModuleFile" $p $t $s $h) $t))
     ((($grammar)
       (case (__cetta_lib_authored_parser_parse_module $parser $grammar $source $view)
         (((return $result) $result)
          ((gslt:module-read $route $parsed) (gslt:module-read $route $parsed))
          ((Error $op $why) (Error $op $why))
          ($unknown (gslt:module-read authored (langdef:parse-authored-text $parser $source))))))
      ($none (gslt:module-read authored (langdef:parse-authored-text $parser $source))))))

; Both the module grammar and the notation of a page read this snapshot.
; A file that cannot be read gives an Error atom. HE ends every call that
; holds a bare Error, so quote it inside the diagnostic.
(= (gslt:page-tree $parser $path)
   (gslt:page-projection $parser $path syntax))
(= (gslt:page-projection $parser $path $view)
   (case (gslt:read-page $parser $path $view)
     (((gslt:source $_text $tree) (Ok $tree)) ($other $other))))
(= (gslt:read-page $parser $path $view)
   (case (fs:read-text $path)
     (((Error $operation $why)
       (gslt:bad "a module that does not parse" ($path (quote (Error $operation $why)))))
      ($text
       (case (gslt:project-module-text $parser $text $view)
         (((gslt:module-read declared $program) $program)
          ((gslt:module-read $_ (LangDef:AuthoredParseAccepted $l $h1 $h2 ($tree))) (gslt:source $text $tree))
          ((gslt:module-read $_route (LangDef:AuthoredParseAccepted $_1 $_2 $_3 $trees))
           (gslt:bad "the module has multiple readings" ($path (size-atom $trees))))
          ((gslt:module-read $_route $rejected)
           (if (str:starts-with (str:trim $text) "(module:document")
               (gslt:portable-input $path)
               (written:page $path $text $rejected)))
          ((Error $op $message) (gslt:bad "a module that does not parse" ($path (quote (Error $op $message)))))
          ($other (gslt:bad "a module that does not parse" ($path $other)))))))))

; Portable module values share the file extension. Their reader checks
; the data envelope before we leave the theory request open.
(= (gslt:portable-input $path)
   (case (module:read-file ModulePortableV1 $path $path)
     (((ModulePortableValueV1 $src $value) (gslt:portable-document $path (ModulePortableValueV1 $src $value)))
      ((ModuleRefusedV1 $code $site $reason) (gslt:bad $reason ($path $code $site)))
      ($other $other))))

; Describe where parsing stopped using the same bytes as the reader.
(= (gslt:rejection $text $rejected)
   (case $rejected
     (((LangDef:AuthoredParseRejected $grammar $h1 $h2 $byte $expected)
       (gslt:stops-at $text $byte (concrete:expected-words (gslt:tuple-list $expected))))
      ((LangDef:AuthoredLexicalRefusedV1 $grammar2 $h3 $h4 $policy (ParserLexicalWitnessV1 $n $scalar $byte2 $why))
       (gslt:stops-at $text $byte2 LNil))
      ($other $other))))
(= (gslt:stops-at $file $byte $words)
   (let* (($before (str:byte-slice $file 0 $byte)) ($behind (str:byte-slice $file $byte (str:byte-length $file)))
          ($skipped (concrete:after-blanks $behind 0)) ($name (concrete:name-at $behind $skipped))
          ($found (if (== $name "") (str:char-slice $behind $skipped (+ $skipped 1)) $name))
          ($lines (gslt:tuple-list (str:split "\n" (str:concat $before (str:char-slice $behind 0 $skipped))))) ($last (gslt:last-or $lines "")))
     (note:at (note:line (gslt:length $lines)) (note:column (+ (str:char-length $last) 1)) (note:found (if (== $found "") the-end $found))
       (if (> (gslt:length $words) 12) (note:expected something else) (note:expected (gslt:list-to-tuple $words))))))
; a module file parsed and decoded: (gslt:parsed MODULE) or the diagnostic.
(= (gslt:parse-document-file $parser $path)
   (gslt:document-projection $parser $path syntax))
(= (gslt:document-projection $parser $path $view)
   (case (gslt:read-page $parser $path $view)
     (((gslt:source $text $tree)
       (if (or (== $view syntax) (or (not (== (gslt:label $tree) "MFile")) (== (gslt:items (gslt:child $tree 0)) LNil)))
           (gslt:decode-document $tree)
           (case (gslt:decode-document $tree)
             (((gslt:parsed-document $module $blocks) (gslt:imported $text $module $blocks))
              ($bad $bad)))))
      ((Ok $tree) (gslt:decode-document $tree))
      ($other $other))))
(= (gslt:parse-module-file $parser $path)
   (case (gslt:parse-document-file $parser $path)
     (((gslt:parsed-document $module $blocks) (gslt:parsed $module)) ($bad $bad))))
; A resolver may collect source texts with the environment. The
; algebra of scopes never needs to know how a page was obtained.
(= (gslt:import-tree $tree $next)
   (case (gslt:decode-document $tree)
     (((gslt:parsed-document $module $_blocks) (gslt:parsed $module $next)) ($bad $bad))))
(= (gslt:parse-module-file $parser $path $env)
   (case (gslt:read-page $parser $path syntax)
     (((gslt:source $text $tree)
       (let $next (case $env
              (((gslt:collect $base $files)
                (gslt:collect $base (LCons ((gslt:logical-key $path) $text) $files)))
               ($plain $plain)))
         (gslt:import-tree $tree $next)))
      ((Ok $tree)
       (let $next (case $env (((gslt:collect $base $_files) $base) ($plain $plain)))
         (gslt:import-tree $tree $next)))
      ($bad $bad))))
(= (gslt:canonical-file $path)
   (case (fs:try-canonical-path $path) (((FS:CanonicalPath $p) (some $p)) ($fault none))))
(= (gslt:theory-entries LNil) LNil)
(= (gslt:theory-entries (LCons (gtheory $n $ps $b) $ts)) (LCons $n (gslt:theory-entries $ts)))
; Theory selection can name a theory or apply it to other selected theories.
; Both spellings elaborate through the module's ordinary application rule.
(= (gslt:entry-arguments $module LNil) (Ok LNil))
(= (gslt:entry-arguments $module (LCons $selector $rest))
   (case (gslt:entry-of $module $selector)
     (((gentry $name $arguments)
       (case (gslt:entry-arguments $module $rest)
         (((Ok $more) (Ok (LCons (eapply $name $arguments) $more))) ($bad $bad))))
      ($bad $bad))))

(= (gslt:entry-of $module $theory)
   (if (== (get-metatype $theory) Expression)
       (if (== $theory ()) (gslt:bad "a theory application needs a name" $theory)
           (let ($name $arguments) (decons-atom $theory)
             (if (and (== (get-type $name) String) (not (== $name "")))
                 (case (gslt:entry-arguments $module (gslt:tuple-list $arguments))
                   (((Ok $args) (gentry (gslt:tuple-list (str:split "." $name)) $args))
                    ($bad $bad)))
                 (gslt:bad "a theory application needs a name" $theory))))
       (if (== (get-type $theory) String) (gslt:named-entry $module $theory)
           (gslt:bad "expected a theory name or application" $theory))))

(= (gslt:named-entry (gmodule $imports $name $theories $entry) $theory)
   (if (== $theory "")
       (case $entry
         (((gentry $path $args) (gentry $path $args))
          (noentry
            (case $theories
              (((LCons (gtheory $n $ps $b) LNil) (gentry (LCons $n LNil) LNil))
               ($other (gslt:bad "a module with several theories and no entry: name the theory to read" (gslt:theory-entries $theories))))))))
       (gentry (gslt:tuple-list (str:split "." $theory)) LNil)))
; The theory value at the selected entry retains all authored declarations.
(= (gslt:elaborate-entry $parser $library $key $module $theory)
   (case (gslt:theories-of $parser $library (genv LNil) $key $module 64)
     (((Scoped $env $scope) (gslt:entry-in $env $scope $module $theory))
      ($bad $bad))))

; Several selections can share the resolved lexical scope. Declaration
; instances and their numbering belong to each selection separately.
(= (gslt:entry-in $env $scope $module $theory)
   (case (gslt:entry-of $module $theory)
     (((gentry $path $args)
       (case (gslt:eval $env (gscope $scope LNil) 0 (eapply $path $args) 0)
         (((Val $value $next) (gslt:theory-value (gslt:path-text $path) $value))
          ($bad $bad))))
      ($bad $bad))))

; The language of a .module file's selected theory. Imports are found beside
; the file or in the directories of LIBRARY.
; (gslt:language LANGUAGE) or (gslt:invalid REASON DETAIL).
; Every consumer starts with the same application of the theory. Resolve
; sort parameters before names, so inherited occurrences and their
; typed declaration sites agree with a direct read of the source.
(= (gslt:read-presentation $name $value)
   (case (gslt:presentation-reading $name $value)
     (((Ok $presentation $_) $presentation) ($bad $bad))))

; A lexical or scope profile replies with a closed tree of data. Labels
; such as Points may have several arities in one reply. A vector of
; child trees retains arity, order and repeated occurrences. The raw
; module still supplies its original tree to the profile decoders.
(= (profile:data-message $sort $message $root)
   (case ($sort $message $root)
     ((("TokenProfileData" "GetTokenProfile" "TokenProfileV1") True)
      (("TokenProfileData" "GetTokenProfile" "TokenProfileV2") True)
      (("TokenProfileData" "GetTokenProfile" "BinaryTokenProfile") True)
      (("ScopeProfileData" "GetScopeProfile" "ScopeProfile") True)
      ($_ False))))

(= (profile:children LNil) (Data LNil LNil))
(= (profile:children (LCons $x $xs))
   (case (profile:tree $x)
     (((Data $term $names)
       (case (profile:children $xs)
         (((Data $terms $more) (Data (LCons $term $terms) (gslt:append $names $more)))
          ($bad $bad))))
      ($bad $bad))))

(= (profile:tree $x)
   (case $x
     (((apply $name $args)
       (case (profile:children $args)
         (((Data $items $names)
           (Data (apply $name (LCons (coll vec $items none) LNil)) (LCons $name $names)))
          ($bad $bad))))
      ($_ (gslt:bad "a profile reply must be a closed data tree" $x)))))

(= (profile:terms $sort LNil) LNil)
(= (profile:terms $sort (LCons $name $rest))
   (LCons (grule $name $sort (LCons (psimple "children" (tcoll vec (tbase $sort))) LNil) none bare)
          (profile:terms $sort $rest)))

(= (profile:signature $value)
   (case $value
     (((gvalue (LCons $type (LCons (item $o $label (dterm (grule $message $sort LNil none bare)))
        (LCons (item (origin $i rewrite $rule) $l (drewrite
          (rewrite $rule LNil LNil (apply $message LNil) (apply $root $args) none))) LNil)))
        $exports $inst $bin (Notation LNil LNil $written $order))
       (if (profile:data-message $sort $message $root)
           (case (profile:tree (apply $root $args))
             (((Data $reply $all)
               (let* (($names (gslt:dedup $all))
                      ($decls (gslt:term-items $i (profile:terms $sort $names)))
                      ($get (item $o $label (dterm (grule $message $sort LNil none bare))))
                      ($send (item (origin $i rewrite $rule) $l
                        (drewrite (rewrite $rule LNil LNil (apply $message LNil) $reply none)))))
                 (if (gslt:member $message $names)
                     (gslt:bad "a profile reply contains its request" $message)
                     (gvalue (LCons $type (LCons $get (gslt:append $decls (LCons $send LNil))))
                       $exports $inst $bin (Notation $names LNil $written $order)))))
              ($bad $bad)))
           $value))
      ($_ $value))))

; Operator templates use the lexical sort names of their source.
; Forward the signature made by the elaborator for that purpose.
(= (gslt:presentation-reading $name $value)
   (case (scheme:elaborate (profile:signature $value))
     (((Ok $decls $scope)
       (let* (($named (gslt:qualify-rule-names $decls))
              ($language (gslt:language-of $name $named)))
         (case (gslt:bad-in $language)
           ((none (Ok (Presentation $language $named) $scope))
            ((some (gslt:bad $reason $detail)) (gslt:invalid $reason $detail))))))
      ((gslt:bad $reason $detail) (gslt:invalid $reason $detail))
      ($bad $bad))))

; A consumer of a single sort assignment needs the additional global
; inference. The occurrence reader chooses at each use of a declaration.
(= (gslt:document-language by-kind $language) (gslt:check $language))
(= (gslt:document-language by-sort $language) (gslt:language $language))

; Import resolution remains with the ordinary module loader. Its scope
; and its catalog come from the same reads. A declined native projection
; continues in the resolved lexical scope without opening a file again.
(= (gslt:entry-document $env $scope $module $theory $blocks)
   (case (gslt:entry-in $env $scope $module $theory)
     (((gslt:theory-value $name $value) (gslt:theory-document $name $value $blocks)) ($bad $bad))))
(= (gslt:imported-projection $parser $key $theory $library $view $text $module $blocks)
   (case (gslt:theories-of $parser $library (gslt:collect (genv LNil) LNil) $key $module 64)
     (((Scoped (gslt:collect $env $files) $scope)
       (let $request (gslt:catalog $view (gslt:logical-key $key) (gslt:list-to-tuple $files)
                                   (gslt:logical-library $library))
         (case (gslt:project-module-text $parser $text $request)
           (((gslt:module-read declared $program) $program)
            ($_ (gslt:entry-document $env $scope $module $theory $blocks))))))
      ((Scoped $env $scope) (gslt:entry-document $env $scope $module $theory $blocks))
      ($bad $bad))))
(= (gslt:read-theory-with $parser $close $key $theory $library $view)
   (let* (($result (case (gslt:document-projection $parser $key $view)
            (((gslt:imported $text $module $blocks)
              (gslt:imported-projection $parser $key $theory $library $view $text $module $blocks))
             ((gslt:portable-document $file $document) (portable:theory $file $document $theory))
             ((gslt:parsed-document $module $blocks)
              (case (gslt:elaborate-entry $parser $library $key $module $theory)
                (((gslt:theory-value $name $value) (gslt:theory-document $name $value $blocks)) ($bad $bad))))
             ((gslt:bad "a module that does not parse" ($p $place))
              (builder:read $key $theory $library (gslt:invalid "the module does not parse" $place)))
             ($bad $bad))))
          ($closed (if $close (langdef:close-authored-parser $parser) done)))
     (case $result (((gslt:bad $reason $detail) (gslt:invalid $reason $detail)) ($answer $answer)))))

(= (gslt:read-theory-in $path $theory $library)
   (gslt:reply-or-hold (gslt:read-theory-file $path $theory $library) gslt:read-theory-in ($path $theory $library)))
(= (gslt:read-theory-file $path $theory $library)
   (gslt:read-projection $path $theory $library syntax))

(= (gslt:read-projection $path $theory $library $view)
   (case (gslt:canonical-file $path)
     ((none (gslt:invalid "no module file" $path))
      ((some $key)
       (case (gslt:grammar-cached "ModuleFile" parser "the module grammar did not parse")
         (((Cached $_ $pinned) (gslt:read-theory-with $pinned False $key $theory $library $view))
          ((Uncached $parser) (gslt:read-theory-with $parser True $key $theory $library $view))
          ($issue $issue)))))))
(= (gslt:read-document-in $path $theory $library)
   (gslt:reply-or-hold (gslt:read-document-file by-kind $path $theory $library) gslt:read-document-in ($path $theory $library)))
(= (gslt:read-document-in $reading $path $theory $library)
   (gslt:reply-or-hold (gslt:read-document-file $reading $path $theory $library) gslt:read-document-in ($reading $path $theory $library)))
(= (gslt:read-document-file $reading $path $theory $library)
   (case (gslt:read-theory-file $path $theory $library)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:read-presentation $name $value)
         (((Presentation $language $named)
           (case (gslt:document-language $reading $language)
             (((gslt:language $lang) (gslt:document $lang $blocks)) ($bad $bad))))
          ($bad $bad))))
      ($bad $bad))))
(= (gslt:read-module-in $path $theory $library)
   (gslt:reply-or-hold (gslt:read-module-file by-kind $path $theory $library) gslt:read-module-in ($path $theory $library)))
(= (gslt:read-module-in $reading $path $theory $library)
   (gslt:reply-or-hold (gslt:read-module-file $reading $path $theory $library) gslt:read-module-in ($reading $path $theory $library)))
(= (gslt:read-module-file $reading $path $theory $library)
   (case (gslt:read-document-file $reading $path $theory $library)
     (((gslt:document $lang $blocks) (gslt:language $lang)) ($bad $bad))))
(= (gslt:read-module-theory $path $theory)
   (gslt:reply-or-hold (gslt:read-module-file by-kind $path $theory LNil) gslt:read-module-theory ($path $theory)))
(= (gslt:read-module $path)
   (gslt:reply-or-hold (gslt:read-module-file by-kind $path "" LNil) gslt:read-module ($path)))
