; Shared core for first-class language packages, .module pages, MeTTa-IL
; execution, and the interactive step-explorer. Dialect entrypoints
; (lib/lang.metta for HE, lib/petta/lang.metta for PeTTa) supply the imports
; and the 6 lang-dialect:* hooks before importing this file.

(: LangComponentsV1 (-> Atom Atom Atom Atom Atom Atom))
; A fault keeps its error payload as data: in HE an Error argument of an
; undeclared constructor would replace the whole fault.
(: CompilerLibrary (-> Atom Atom Atom))
(: LangRuntimeErrorV1 (-> Atom Atom))
(: LangRuntimeErrorV1 (-> Atom Atom Atom))
(: LangPublicationErrorV1 (-> Atom Atom Atom Atom Atom Atom))
(: LangDefinitionV1 (-> Atom Atom))
(: LangDefinitionUnadmittedV1 (-> Atom Atom Atom))
(: SourceSubmissionRejectedV1 (-> Atom Atom))
(: WaitingRuleFailedV1 (-> Atom Atom))
(: WaitingRulesFailedV1 (-> Atom Atom))
(: lang:def (-> %Undefined% %Undefined%))
(: lang:module (-> %Undefined% %Undefined%))
(: LangPageV1 (-> Atom Atom Atom Atom Atom Atom))
(: LangMilV1 (-> Atom Atom Atom))
(: LangMilAtV1 (-> Atom Atom Atom))
(: LangMilResolvedV1 (-> Atom Atom Atom))
(: LangMilFaultV1 (-> Atom Atom))
(: LangNotMilV1 (-> Atom Atom))
(: LangNativeAdmitReportV1 (-> Atom Atom Atom Atom Atom Atom))
(: LangStepOutOfRangeV1 (-> Atom Atom Atom))
(: LangMilRetryV1 (-> Atom Atom Atom Atom))
(: LangMilRetryV1 (-> Atom Atom Atom Atom Atom))
(: LangMilRunCursorV1 (-> Atom Atom Atom Atom))
(: LangMilQueryCursorV1 (-> Atom Atom Atom))
(: LangMilAliasCursorV1 (-> Atom Atom))
(: AliasSeq (-> Atom Atom))
(: AliasEntry (-> Atom Atom Atom))
(: AliasPending (-> Atom Atom Atom Atom))
(: AliasDone (-> Atom Atom))
(: LangExplorerV1 (-> Atom Atom Atom Atom Atom))
(: LangExploreResultV1 (-> Atom Atom Atom))
(: LangExploreScriptV1 (-> Atom Atom Atom))
(: LangExploreUnknownCmdV1 (-> Atom Atom))
(: lang:revise (-> %Undefined% Atom %Undefined%))
(: lang:explore-cmd (-> %Undefined% Atom %Undefined%))
(: lang:explore-script (-> %Undefined% Atom %Undefined%))
(: MilProgramV1 (-> Atom Atom Atom Atom Atom))
(: MilErrorV1 (-> Atom Atom))
(: MilAdmitReportV1 (-> Atom Atom Atom))
(: MilCompleteV1 (-> Atom Atom Atom))
(: MilPendingV1 (-> Atom Atom Atom Atom))
(: MilUnadmittedV1 (-> Atom Atom))
(: UnsupportedExplicitInputSpace (-> Atom Atom Atom))
(: MilStepV1 (-> Atom Atom Atom))
(: MilProofV1 (-> Atom Atom Atom))
(: LangTermV1 (-> Atom Atom))
(: LangTextRefusedV1 (-> Atom Atom))
(: LangTermRefusedV1 (-> Atom Atom))
(: lang:use (-> Atom %Undefined% %Undefined%))
(: lang:use (-> Atom %Undefined% %Undefined% %Undefined%))
(: lang:use (-> Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(: lang:read-region (-> Atom Atom Atom %Undefined%))
(: lang-internal:repl-print (-> Expression %Undefined%))
; The results come unevaluated, so a rejected submission reaches the
; Error branch instead of replacing the call.
(: lang-internal:repl-results (-> Atom %Undefined%))
(: __cetta_lib_module_program_data_v1 (-> Atom Atom Atom))

!(bind! &lang-internal-mil-loaded (new-state False))
!(bind! &lang-internal-pages (new-space))
!(bind! &lang-internal-run-seq (new-space))
!(add-atom &lang-internal-run-seq (RunSeq 0))
!(bind! &lang-internal-run-done (new-space))

; Strict dialect-neutral helpers (safe under both HE and PeTTa argument rules).
(: lang-internal:cons (-> %Undefined% %Undefined% %Undefined%))
(= (lang-internal:cons $head $tail) (cons-atom $head $tail))
(: lang-internal:cadr (-> Expression %Undefined%))
(= (lang-internal:cadr $xs)
   (let $tail (cdr-atom $xs) (car-atom $tail)))

(= (lang-internal:export $module $name)
   (case (module:portable-export $module $name)
     (((ModuleValueFoundV1 $value) $value)
      ($other (LangDefinitionUnadmittedV1 $module (MissingExport $name $other))))))

(= (lang-internal:field $record $name)
   (case (module:portable-field $record $name)
     (((ModuleValueFoundV1 $value) $value)
      ($other (LangDefinitionUnadmittedV1 $record (MissingField $name $other))))))

(= (lang:load $reference)
   (case $reference
     ((Datalog
        (let $root (system:runtime-root)
          (lang:load (str:concat $root "/langdef/lang/Datalog.module"))))
      (CHR
        (let $root (system:runtime-root)
          (lang:load (str:concat $root "/langdef/lang/CHR.module"))))
      ($path
        (if (== (get-metatype $path) Grounded)
          (if (lang-internal:is-page $path) (lang:load $path "")
            (let $module (module:read-file ModulePortableV1 $path $path)
              (lang:def $module)))
          (LangDefinitionUnadmittedV1 $path UnknownPreset))))))

; A page (a .module file with theories) is a language too: the terms of a
; theory, by default the one that the page stands for, in the notation that
; the page gives its constructors. lang:use gives a language a name in the
; program, so that a text in the language, NAME#"TEXT"#, is the term it stands
; for, a pattern or a template with $x where TEXT has it.
(= (lang:load $path $theory) (lang:load $path $theory LNil))
(= (lang:load $path $theory $library)
   (case (quasi:language $path $theory $library)
     (((LangPageV1 $n $name $file $of $sort)
        (let $_ (add-atom &lang-internal-pages (lang-internal:page-library $n $library))
          (LangDefinitionV1 (LangPageV1 $n $name $file $of $sort))))
      ($refused (LangDefinitionUnadmittedV1 $path $refused)))))

; A portable package is one MeTTa form; a page is not.
(= (lang-internal:is-page $path)
   (case (fs:read-text-result $path 0 "raw")
     ((("ok" $text)
        (case (str:char-slice (str:trim $text) 0 1) (("(" False) (";" False) ($other True))))
      ($missing True))))

(= (lang:use $name $language)
   (lang-internal:use $name
     (case (lang-internal:language $language)
       (((LangDefinitionV1 $value) (LangDefinitionV1 $value))
        ((LangPageV1 $n $called $path $theory $sort)
          (LangDefinitionV1 (LangPageV1 $n $called $path $theory $sort)))
        ((MilProgramV1 $meta $spaces $ir $admission)
          (MilProgramV1 $meta $spaces $ir $admission))
        ((LangMilAtV1 $mil $sort) (LangMilAtV1 $mil $sort))
        ((LangDefinitionUnadmittedV1 $what $why) (LangDefinitionUnadmittedV1 $what $why))
        ($reference (lang:load $reference))))))
(= (lang:use $name $path $theory) (lang-internal:use $name (lang:load $path $theory)))
(= (lang:use $name $path $theory $library) (lang-internal:use $name (lang:load $path $theory $library)))

; A name keeps the reason when its language could not be loaded: its first
; text reports it.
(= (lang-internal:use $name $language)
   (case $language
     (((LangDefinitionV1 (LangPageV1 $n $called $path $theory $sort))
        (let $word (repr $name)
          (bind! $name (new-state (LangDefinitionV1 (LangPageV1 $n $word $path $theory $sort))))))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $called $path $theory $sort) $mil))
        (let $word (repr $name)
          (bind! $name (new-state (LangDefinitionV1 (LangMilV1 (LangPageV1 $n $word $path $theory $sort) $mil))))))
      ((LangDefinitionV1 $value) (bind! $name (new-state (LangDefinitionV1 $value))))
      ((MilProgramV1 $meta $spaces $ir $admission)
        (bind! $name (new-state (MilProgramV1 $meta $spaces $ir $admission))))
      ((LangMilAtV1 $mil $sort) (bind! $name (new-state (LangMilAtV1 $mil $sort))))
      ($refused (let $bound (bind! $name (new-state $refused)) $refused)))))

; A language is given by its value, by its name in the program, which holds
; the value, or, to load it, by its preset or its path.
(= (lang-internal:language $language)
   (case $language
     ((Datalog Datalog)
      (CHR CHR)
      (MeTTaIL MeTTaIL)
      ($other
        (if (== (get-metatype $other) Expression) $other
          (if (== (get-type $other) String) $other
            (lang-dialect:resolve-state $other)))))))

; The same language with its texts read as terms of one sort. A name alone does
; not show its sort.
(= (lang:at $language $sort)
   (case (lang-internal:language $language)
     (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $old))
        (LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort)))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $old) $mil))
        (LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil)))
      ((LangPageV1 $n $name $path $theory $old)
        (LangPageV1 $n $name $path $theory $sort))
      ((MilProgramV1 $meta $spaces $ir $admission)
        (LangMilAtV1 (MilProgramV1 $meta $spaces $ir $admission) $sort))
      ((LangMilAtV1 $mil $old) (LangMilAtV1 $mil $sort))
      ($other $other))))

; What the reader of the program asks for a text in a named language, with the
; number of # in its fence.
(= (lang:read-region $language $text $depth)
   (case $language
     (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
        (quasi:region (LangPageV1 $n $name $path $theory $sort) $depth $text))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil))
        (quasi:region (LangPageV1 $n $name $path $theory $sort) $depth $text))
      ((LangPageV1 $n $name $path $theory $sort)
        (quasi:region (LangPageV1 $n $name $path $theory $sort) $depth $text))
      ((LangDefinitionUnadmittedV1 $what $why)
        (let* (($reason (quasi:reason $why))
               ($message (str:concat "its language was not loaded: " $reason)))
          (LangTextRefusedV1 $message)))
      ($other LangNoNotationV1))))

; TEXT as a term, with a new variable for each hole, and TERM as a text
(= (lang:parse $language $text)
   (case (lang-internal:language $language)
     (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
        (quasi:term-of (LangPageV1 $n $name $path $theory $sort) $text))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil))
        (quasi:term-of (LangPageV1 $n $name $path $theory $sort) $text))
      ((LangPageV1 $n $name $path $theory $sort)
        (quasi:term-of (LangPageV1 $n $name $path $theory $sort) $text))
      ($other LangNoNotationV1))))

(= (lang:repr $language $term)
   (case (lang-internal:language $language)
     (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
        (quasi:text-of (LangPageV1 $n $name $path $theory $sort) $term))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil))
        (quasi:text-of (LangPageV1 $n $name $path $theory $sort) $term))
      ((LangPageV1 $n $name $path $theory $sort)
        (quasi:text-of (LangPageV1 $n $name $path $theory $sort) $term))
      ($other LangNoNotationV1))))

; Any data, such as an answer or its evidence, with its terms as texts
(= (lang:show $language $data)
   (case (lang-internal:language $language)
     (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
        (quasi:show (LangPageV1 $n $name $path $theory $sort) $data))
      ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil))
        (quasi:show (LangPageV1 $n $name $path $theory $sort) $data))
      ((LangPageV1 $n $name $path $theory $sort)
        (quasi:show (LangPageV1 $n $name $path $theory $sort) $data))
      ($other LangNoNotationV1))))

(= (lang:def $module)
   (case (module:close-package $module)
     (((ModuleClosureV1 $root $members)
        (lang-internal:package (ModuleClosureV1 $root $members)))
      ($other (LangDefinitionUnadmittedV1 $module $other)))))

(= (lang-internal:package $package)
   (case ((module:package-export $package "syntax")
          (module:package-export $package "core")
          (module:package-export $package "parserPlan")
          (module:package-export $package "compiler")
          (module:package-export $package "execution"))
     ((((ModuleExportV1 $syntax-origin $source)
        (ModuleExportV1 $core-origin $core)
        (ModuleExportV1 $plan-origin $plan-data)
        (ModuleExportV1 $compiler-origin $compiler-data)
        (ModuleExportV1 $execution-origin $execution))
       (case ((lang-internal:field $execution "profile")
              (lang-internal:field $execution "language")
              (lang-internal:field $execution "observation"))
         ((("scoped-snapshot-closure-v1" "petta" "declared-output-fact-set")
            (lang-internal:define-plan $package $source $core $plan-data $compiler-origin $compiler-data $execution))
          (("prepared-port-v1" "petta" $observation)
            (lang-internal:define-plan $package $source $core $plan-data $compiler-origin $compiler-data $execution))
          ($other (LangDefinitionUnadmittedV1 $package (ExecutionProfile $other))))))
      ($other (LangDefinitionUnadmittedV1 $package (RequiredExports $other))))))

(= (lang-internal:define-plan $package $source $core $plan-data $compiler-origin $compiler-data $execution)
   (case (module:portable-field $compiler-data "kind")
     (((ModuleValueFoundV1 "metta-v1")
        (lang-internal:define-metta $package $plan-data $compiler-origin $compiler-data $execution))
      ($native (lang-internal:define-native $package $source $core $plan-data $compiler-origin $compiler-data $execution)))))

; A metta-v1 compiler is MeTTa shipped beside the package. One compiler space
; receives the package's own generated definitions, then the named libraries;
; it also runs the package's machine.
(= (lang-internal:define-metta $package $plan-data $compiler-origin $compiler-data $execution)
   (let* (($productions (lang-internal:field $plan-data "productions"))
          ($classes (lang-internal:field $plan-data "classes"))
          ($start (lang-internal:field $plan-data "start"))
          ($selection (lang-internal:field $plan-data "selection"))
          ($parser (langdef:load-source-plan $productions $classes $start $selection)))
     (case $parser
       (((NativeHandle $parser-kind $parser-id)
          (case (lang-internal:metta-compiler $compiler-origin $compiler-data)
            (((LangMettaCompilerV1 $space)
               (LangDefinitionV1 (LangMettaV1 (LangComponentsV1 $package $parser (LangMettaCompilerV1 $space)
                 $compiler-data $execution))))
             ($other (LangDefinitionUnadmittedV1 $package $other)))))
        ($other (LangDefinitionUnadmittedV1 $package $other))))))

(= (lang-internal:metta-compiler $origin $compiler-data)
   (let $space (new-space)
     (let $_init (lang-dialect:init-compiler-space $space)
       (case (lang-internal:metta-definitions $space $compiler-data)
         ((LangMettaDefinitionsV1
            (lang-internal:metta-libraries $space $origin
              (str:split-whitespace (lang-internal:field $compiler-data "libraries"))))
          ($other (CompilerDefinitions $other)))))))

(= (lang-internal:metta-definitions $space $compiler-data)
   (case (module:portable-field $compiler-data "definitions")
     (((ModuleValueFoundV1 $text)
        (case (module:install-definitions $space $text)
          (((Error $call $reason) (Error $call $reason))
           ($installed LangMettaDefinitionsV1))))
      ($absent LangMettaDefinitionsV1))))

(= (lang-internal:metta-libraries $space $origin $libraries)
   (if (== (get-metatype $libraries) Expression)
     (if (== $libraries ())
       (LangMettaCompilerV1 $space)
       (let ($library $rest) (decons-atom $libraries)
         (case (fs:try-canonical-from-file $origin $library)
           (((FS:CanonicalPath $path)
              (case (module:install-definitions $space (fs:read-text $path))
                (((Error $call $reason) (CompilerLibrary $library (Error $call $reason)))
                 ($installed (lang-internal:metta-libraries $space $origin $rest)))))
            ($other (CompilerLibrary $library $other))))))
     (LangMettaCompilerV1 $space)))

; One call of a metta-v1 compiler's named entry function. It answers exactly
; one (LangReplyV1 value) or (LangSourceErrorV1 message); any other answer,
; including an entry the libraries do not define, is a protocol error.
(= (lang-internal:metta-call (LangMettaCompilerV1 $space) $compiler-data $operation $arguments)
   (let* (($op-name (lang-internal:field $compiler-data $operation))
          ($op-sym (str:string->symbol $op-name))
          ($call (cons-atom $op-sym $arguments)))
     (case (collapse (evalc $call $space))
       ((((LangReplyV1 $value)) (LangReplyV1 $value))
        (((LangSourceErrorV1 $message)) (LangSourceErrorV1 $message))
        ($other (LangProtocolErrorV1 MettaCompiler $operation $other))))))

(= (lang-internal:define-native $package $source $core $plan-data $compiler-origin $compiler-data $execution)
   (let* (($productions (lang-internal:field $plan-data "productions"))
          ($classes (lang-internal:field $plan-data "classes"))
          ($start (lang-internal:field $plan-data "start"))
          ($selection (lang-internal:field $plan-data "selection"))
          ($uri (lang-internal:field $compiler-data "resource"))
          ($resolved (fs:try-canonical-from-file $compiler-origin $uri)))
     (lang-internal:define $package $source $core $productions $classes $start $selection
       $compiler-data $execution $resolved)))

(= (lang-internal:define $module $source $core $productions $classes $start $selection $compiler-data $execution $resolved)
   (case $resolved
     (((FS:CanonicalPath $path)
        (let $parser (langdef:load-source-plan $productions $classes $start $selection)
          (case $parser
            (((NativeHandle $parser-kind $parser-id)
               (let $compiler (langdef:load-source-compiler $path)
                 (case $compiler
                   (((NativeHandle $compiler-kind $compiler-id)
                      (lang-internal:bind $module $parser $compiler $compiler-data $execution))
                    ($other (LangDefinitionUnadmittedV1 $module $other))))))
             ($other (LangDefinitionUnadmittedV1 $module $other))))))
      ($other (LangDefinitionUnadmittedV1 $module (CompilerResource $other))))))

(= (lang-internal:bind $package $parser $compiler $compiler-data $execution)
   (let $bound (langdef:bind-language $package $parser $compiler $compiler-data $execution)
     (case $bound
       (((NativeHandle $kind $id) (LangDefinitionV1 $bound))
        ($other (LangDefinitionUnadmittedV1 $package $other))))))

(= (lang-internal:components $language)
   (case $language
     (((LangDefinitionV1 (LangMettaV1 $components)) $components)
      ((LangDefinitionV1 $bound) (langdef:language-components $bound))
      ($other (LangDefinitionUnadmittedV1 $other BoundLanguageExpectedV1)))))

(= (lang:module $language)
   (case (lang-internal:components $language)
     (((LangComponentsV1 (ModuleClosureV1 $module $members) $p $c $d $e) $module)
      ($other (LangDefinitionUnadmittedV1 $language $other)))))

; Editor consumers receive original byte spans, including fence depth.
; The consumer associates a region with its enclosing lang:run expression;
; a dynamic language is resolved at run time, not guessed by the lexer.
(= (lang:regions $host-source) (langdef:source-regions $host-source))
(= (lang:region-profile $language)
   (case (lang-internal:components $language)
     (((LangComponentsV1 $package $p $c $d $e) (module:package-export $package "syntax"))
      ($other $other))))
(= (lang:region-text $language $source)
   (let $components (lang-internal:components $language)
     (lang-internal:region-text $components $source)))
(= (lang-internal:region-text (LangComponentsV1 $package $parser $compiler $compiler-data $execution) $source)
   (case (module:package-export $package "regions")
     (((ModuleExportV1 $origin $preferences)
        (case (lang-internal:field $preferences "preferredRawFenceDepth")
          (((Integer $depth) (langdef:source-region-text $source $depth))
           ($other (langdef:source-region-text $source 1)))))
      ($other (langdef:source-region-text $source 1)))))

; Incomplete REPL submissions stay buffered; Ctrl+C discards them.
; Commands such as :cancel are recognized only at a fresh prompt.
; The document reader validates a complete submission before execution.
(= (lang:repl) (lang-internal:repl-loop))
(= (lang:repl $language)
   (let $val (lang-internal:language $language)
     (if (lang-internal:is-mil-value? $val)
       (lang-internal:lang-repl-loop $val None)
       (case (lang-internal:components $val)
         (((LangComponentsV1 $package $parser $compiler $compiler-data $execution)
            (lang-internal:portable-repl-loop $val))
          ($other $other))))))
(= (lang:repl $language $initial)
   (let $val (lang-internal:language $language)
     (if (lang-internal:is-mil-value? $val)
       (let $session (lang:explore $val $initial)
         (case $session
           (((LangExplorerV1 $l $st $cur $hist)
              (lang-internal:lang-repl-loop $l (Some $session)))
            ($other $other))))
       (case (lang-internal:components $val)
         (((LangComponentsV1 $package $parser $compiler $compiler-data $execution)
            (let $_ (println! (lang:eval $val $initial))
              (lang-internal:portable-repl-loop $val)))
          ($other $other))))))

(= (lang-internal:repl-print $values)
   (if (== (size-atom $values) 0) ()
     (let ($value $rest) (decons-atom $values)
       (let $_ (println! $value) (lang-internal:repl-print $rest)))))

(= (lang-internal:repl-results $results)
   (case $results
     (((Error $call $reason) (println! (SourceSubmissionRejectedV1 $reason)))
      ($values (lang-internal:repl-print $values)))))

(= (lang-internal:repl-loop)
   (case (langdef:read-submission)
     (((SourceSubmissionV1 $source $end)
        (let $_ (case (module:run-source &self $source)
                  (((Error $call $reason) (println! (SourceSubmissionRejectedV1 $reason)))
                   ($values (lang-internal:repl-print $values))))
          (lang-internal:repl-loop)))
      (SourceCancelledV1 (lang-internal:repl-loop))
      (SourceEOFV1 ())
      ((SourceInputIncompleteV1 $source) (println! (SourceInputIncompleteV1 $source)))
      ($other (let $_ (println! $other) (lang-internal:repl-loop))))))

; Source is last, so a multiline guest body closes the invocation.
; Evaluation returns the declared output fact sets without publication.
; A compiled plan retains a checked program of this language. Each invocation
; still captures its own input, and owns its cursor and publication.
(= (lang:compile $language)
   (lang-internal:mil-compile-single $language))
(= (lang:compile $language $source)
   (let $resolved (lang-internal:language $language)
     (if (or (== $resolved MeTTaIL) (lang-internal:is-mil-compile-target? $resolved))
       (lang-internal:mil-compile-pair $resolved $source)
       (lang-dialect:compile-native $language $source))))
(= (lang:compile $language $source $profile)
   (let $resolved (lang-internal:language $language)
     (if (or (== $resolved MeTTaIL) (lang-internal:is-mil-value? $resolved))
       (let $_ (lang-internal:ensure-mil) (mil:compile $source $profile))
       (LangRunUnadmittedV1 (LangDefinitionUnadmittedV1 $language BoundLanguageExpectedV1) $source))))

(= (lang-internal:compile-request $request)
   (case (__cetta_lib_module_program_request_v1 $request)
     (((LangCompileRequestV1 $language $source) (lang-internal:compile-static $language $source))
      ($other $other))))

(= (lang-internal:compile-static $language $source)
   (case (lang-internal:components $language)
     (((LangComponentsV1 $module $parser $compiler $compiler-data $execution)
       (if (and (== (langdef:execution-language) (lang-internal:field $execution "language"))
                (== (langdef:execution-profile) (lang-internal:field $execution "hostProfile")))
         (let $text (case $source
                 (((SourceFile $path) (SourceTextV1 (SourceFile $path) (fs:read-text $path)))
                  ((SourceTextV1 $origin $bytes) (SourceTextV1 $origin $bytes))
                  ($inline (SourceTextV1 SourceInlineV1 $inline))))
           (lang-internal:compile-units (LangReadV1
             (LangInvocationV1 $language (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
             $text LangCompileOnlyV1 LangNoInputV1 4000000 65536 4096 NoSourceForestV1)))
         (LangRunUnadmittedV1 (ExecutionLanguageMismatchV1 $language) $source)))
      ($other (LangRunUnadmittedV1 $other $source)))))

(= (lang-internal:compile-units $state)
   (case (lang-internal:unit $state)
     (((LangStepV1 $next) (lang-internal:compile-units $next))
      ($terminal $terminal))))

(= (lang:eval $language $source)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (lang-internal:mil-eval $language $source 1000)
     (lang:eval $language &self $source)))
(= (lang:eval $language $arg2 $arg3)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (if (lang-dialect:is-space? $arg2)
       (let $why (UnsupportedExplicitInputSpace lang:eval $arg2)
         (MilUnadmittedV1 $why))
       (if (langdef:natural-budget? $arg3)
         (lang-internal:mil-eval $language $arg2 $arg3)
         (if (langdef:natural-budget? $arg2)
           (lang-internal:mil-eval $language $arg3 $arg2)
           (LangArgumentErrorV1 NaturalWorkAllowance $arg3))))
     (lang:eval $language $arg2 1000 $arg3)))
(= (lang:eval $language $input $budget $source)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (if (langdef:natural-budget? $budget)
       (if (lang-dialect:is-space? $input)
         (let $why (UnsupportedExplicitInputSpace lang:eval $input)
           (MilUnadmittedV1 $why))
         (LangArgumentErrorV1 SpaceInput $input))
       (LangArgumentErrorV1 NaturalWorkAllowance $budget))
     (lang-internal:invoke $language $input LangIsolatedV1 $budget $source)))

; Publication is explicit. A single output Space also supplies the inputs.
(= (lang:run $language $source)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (lang-internal:mil-run $language &self 1000 $source)
     (lang:run $language &self $source)))
(= (lang:run $language $output $source)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (if (lang-dialect:is-space? $output)
       (lang-internal:mil-run $language $output 1000 $source)
       (if (langdef:natural-budget? $output)
         (lang-internal:mil-run $language &self $output $source)
         (LangArgumentErrorV1 SpaceOutput $output)))
     (lang:run $language $output $output $source)))
(= (lang:run $language $arg2 $arg3 $arg4)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (if (lang-dialect:is-space? $arg2)
       (if (langdef:natural-budget? $arg3)
         (lang-internal:mil-run $language $arg2 $arg3 $arg4)
         (if (lang-dialect:is-space? $arg3)
           (let $why (UnsupportedExplicitInputSpace lang:run $arg2)
             (MilUnadmittedV1 $why))
           (LangArgumentErrorV1 SpaceOutput $arg3)))
       (LangArgumentErrorV1 SpaceInput $arg2))
     (lang:run $language $arg2 $arg3 1000 $arg4)))
(= (lang:run $language $input $output $budget $source)
   (if (lang-internal:is-mil-value? (lang-internal:language $language))
     (if (langdef:natural-budget? $budget)
       (if (lang-dialect:is-space? $input)
         (if (lang-dialect:is-space? $output)
           (let $why (UnsupportedExplicitInputSpace lang:run $input)
             (MilUnadmittedV1 $why))
           (LangArgumentErrorV1 SpaceOutput $output))
         (LangArgumentErrorV1 SpaceInput $input))
       (LangArgumentErrorV1 NaturalWorkAllowance $budget))
     (lang-internal:invoke $language $input (LangPublishV1 $output) $budget $source)))

; Admission precedes host-specific effects and input capture.
(= (lang-internal:invoke $language $input $sink $budget $source)
   (if (langdef:natural-budget? $budget)
     (case (lang-internal:components $language)
       (((LangComponentsV1 $module $parser $compiler $compiler-data $execution)
          (if (and (== (langdef:execution-language) (lang-internal:field $execution "language"))
                   (== (langdef:execution-profile) (lang-internal:field $execution "hostProfile")))
            (lang-internal:admitted-invoke
              (LangInvocationV1 $language (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
              $input $sink $budget $source)
            (LangRunUnadmittedV1 (ExecutionLanguageMismatchV1 $language) $source)))
        ($other (LangRunUnadmittedV1 $other $source))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang-internal:admitted-invoke $components $input $sink $budget $source)
   (if (lang-dialect:is-space? $input)
     (case $sink
       ((LangIsolatedV1 (lang-internal:captured-invoke $components $input $sink $budget $source))
        ((LangPublishV1 $output)
          (if (lang-dialect:is-space? $output)
            (lang-internal:captured-invoke $components $input $sink $budget $source)
            (LangArgumentErrorV1 SpaceOutput $output)))
        ($other (LangArgumentErrorV1 OutputPolicy $other))))
     (LangArgumentErrorV1 SpaceInput $input)))

(= (lang-internal:captured-invoke $components $input $sink $budget $source)
   (let $occurrences (lang-internal:capture-for $components $input)
     (case $source
       (((LangProgramV1 $plan)
          (lang-internal:open-program $components $plan $sink $occurrences $budget))
        ((SourceFile $path)
          (let $text (fs:read-text $path)
            (lang-internal:begin-read $components (SourceTextV1 (SourceFile $path) $text) $sink $occurrences $budget)))
        ((SourceTextV1 $origin $text)
          (lang-internal:begin-read $components (SourceTextV1 $origin $text) $sink $occurrences $budget))
        ($text (lang-internal:begin-read $components (SourceTextV1 SourceInlineV1 $text) $sink $occurrences $budget))))))

(= (lang-internal:json-field $object $key)
   (case (json:get-first $object $key)
     (((JsonFoundV1 $occurrence $value) $value)
      ($other (LangProtocolErrorV1 JsonField $key $other)))))
(= (lang-internal:json-array $value)
   (case $value (((JsonArray $items) $items) ($other (LangProtocolErrorV1 Array $other)))))
(= (lang-internal:reply $text)
   (case (json:parse $text)
     (((JsonObject $members)
        (let $object (JsonObject $members)
          (case (json:stringify (lang-internal:json-field $object "ok"))
            (("true" (LangReplyV1 (lang-internal:json-field $object "value")))
             ("false" (LangSourceErrorV1 (lang-internal:json-field $object "message")))
             ($other (LangProtocolErrorV1 Reply $other))))))
      ($other (LangProtocolErrorV1 Reply $other)))))

(= (lang-internal:read
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text)
     $sink
     $occurrences
     $work
     $results
     $depth)
   (if
     (or (> $work 4294967295) (or (> $results 4294967295) (> $depth 4294967295)))
     (LangSourceReadV1 (SourceTextV1 $origin $text) (SourceAllowanceUnrealizedV1 $work $results $depth))
     (let*
       (($source (SourceTextV1 $origin $text))
        ($language (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution)))
        ($parsed (langdef:parse-source-plan $parser $text $work $results SourceGLLV1 $depth)))
       (case $parsed
         (((SourceParseV1 0 $accepted $values $forest)
             (case (langdef:source-plan-evidence $forest)
               (((SourceParserEvidenceV1 $forest-wire $identity-wire)
                  (LangStepV1 (LangVerifyV1 $language $source $sink $occurrences $values $forest $forest-wire $identity-wire 1)))
                ($other (lang-internal:diagnostic $source $other)))))
          ((SourceParseV1 2 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $occurrences (* $work 2) $results $depth $forest)))
          ((SourceParseV1 3 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $occurrences $work $results (* $depth 2) $forest)))
          ((SourceParseV1 4 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $occurrences $work (* $results 2) $depth $forest)))
          ($other (LangSourceReadV1 $source $other)))))))

; The package's checker verifies completeness independently of recognition.
; The same boundary handles empty, singleton and ambiguous catalogues.
(= (lang-internal:verify
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $occurrences $values $forest $forest-wire $identity-wire $rounds)
   (case $compiler
     (((LangMettaCompilerV1 $space)
        (lang-internal:read-selected
          (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
          (SourceTextV1 $origin $text) $sink $occurrences $values $forest))
      ($native
        (lang-internal:verify-native
          (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
          (SourceTextV1 $origin $text) $sink $occurrences $values $forest $forest-wire $identity-wire $rounds)))))

(= (lang-internal:verify-native
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $occurrences $values $forest $forest-wire $identity-wire $rounds)
   (let* (($language (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution)))
          ($source (SourceTextV1 $origin $text))
          ($operation (lang-internal:field $compiler-data "verify"))
          ($request-data (LCons $text (LCons (repr $values) (LCons $forest-wire
            (LCons $identity-wire (LCons (repr $rounds) LNil))))))
          ($reply (lang-internal:reply (langdef:source-compiler-call $compiler $operation $request-data))))
     (case $reply
       (((LangReplyV1 $result)
          (case (lang-internal:json-field $result "status")
            (("verified" (lang-internal:read-selected $language $source $sink $occurrences $values $forest))
             ("pending" (LangStepV1 (LangVerifyV1 $language $source $sink $occurrences $values $forest $forest-wire $identity-wire (* $rounds 2))))
             ($other (LangProtocolErrorV1 SourceVerification $other)))))
        ($other (lang-internal:diagnostic $source $other))))))

(= (lang-internal:read-selected
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $occurrences $values $forest)
   (case (lang-internal:selected-request $execution $values)
     (((SourceSelectedV1 $packet)
        (case $compiler
          (((LangMettaCompilerV1 $space)
             (lang-internal:read-metta
               (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
               (SourceTextV1 $origin $text) $sink $occurrences $packet))
           ($native
             (let* (($source (SourceTextV1 $origin $text))
                    ($separator (lang-internal:field $compiler-data "namespaceSeparator"))
                    ($operation (lang-internal:field $compiler-data "read"))
                    ($request-data (LCons $text (LCons (repr $packet) (LCons $separator LNil))))
                    ($reply (lang-internal:reply (langdef:source-compiler-call $compiler $operation $request-data))))
               (case $reply
                 (((LangReplyV1 $read)
                    (if (== $sink LangCompileOnlyV1)
                      (LangStaticNativeV1 $source $forest $read)
                      (lang-internal:prepare
                        (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
                        $source $sink $occurrences $forest $read)))
                  ($other (lang-internal:diagnostic $source $other)))))))))
      ($other (LangSourceReadV1 (SourceTextV1 $origin $text) (SelectedCatalogueV1 $other))))))

; A metta-v1 compiler reads, prepares and observes through its entry
; functions, which answer (LangReplyV1 value) or (LangSourceErrorV1 message).
(= (lang-internal:read-metta
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser (LangMettaCompilerV1 $space) $compiler-data $execution))
     $source $sink $occurrences $packet)
   (let $compiler (LangMettaCompilerV1 $space)
     (case (lang-internal:metta-call $compiler $compiler-data "read" ($packet))
       (((LangReplyV1 $program)
          (case (lang-internal:metta-call $compiler $compiler-data "inputs" ($program))
            (((LangReplyV1 $names)
               (if (== $sink LangCompileOnlyV1)
                 (LangStaticMettaV1 $source $space $program $names)
                 (lang-internal:prepare-metta $owner $source $space $compiler-data $program $names $occurrences $sink)))
             ($other (lang-internal:diagnostic $source $other)))))
        ($other (lang-internal:diagnostic $source $other))))))

(= (lang-internal:prepare-metta $owner $source $space $compiler-data $program $names $occurrences $sink)
   (case (lang-internal:select-inputs $occurrences $names)
     (((SourceInputFieldsV1 $facts)
        (case (lang-internal:metta-call (LangMettaCompilerV1 $space) $compiler-data "prepare" ($program $facts))
          (((LangReplyV1 (MettaPreparedV1 $run $dictionary))
             (LangStepV1 (LangPortExecutionV1 $owner $source $space $program $dictionary $run $sink $occurrences)))
           ($other (lang-internal:diagnostic $source $other)))))
      ($other (lang-internal:diagnostic $source $other)))))

(= (lang-internal:open-program
     (LangInvocationV1 $owner $components) $plan $sink $occurrences $budget)
   (case (__cetta_lib_module_program_data_v1 $owner $plan)
     (((LangStaticNativeV1 $source $forest $read)
        (lang-internal:start-units (LangPrepareNativeV1 (LangInvocationV1 $owner $components)
          $source $sink $occurrences $forest $read) $budget))
      ((LangStaticMettaV1 $source $space $program $names)
        (case $components (((LangComponentsV1 $module $parser $compiler $data $execution)
          (lang-internal:start-units (LangPrepareMettaV1 $owner $source $space $data $program $names $occurrences $sink) $budget)))))
      ((LangRecompileSourceV1 $source)
        (lang-internal:begin-read (LangInvocationV1 $owner $components) $source $sink $occurrences $budget))
      ($other $other))))

; A package port reads the whole selected catalogue and applies its own
; ambiguity policy; the snapshot profile reads exactly one selected packet.
(= (lang-internal:selected-request $execution $values)
   (case (lang-internal:field $execution "profile")
     (("prepared-port-v1"
        (if (== (get-metatype $values) Expression)
          (if (== (car-atom $values) SourceValuesV1)
            (if (> (size-atom $values) 1) (SourceSelectedV1 $values) $values)
            $values)
          $values))
      ($profile
        (case $values
          (((SourceValuesV1 $packet) (SourceSelectedV1 $packet))
           ($other $other)))))))

; A package port captures occurrences: each selected occurrence keeps its
; capture coordinate, so publication can remove exactly that occurrence.
; A package that posts initial data in order receives the selected
; occurrences in capture order, which is the Space's logical occurrence
; order; CHR posts them first and then its source query, in source order.
; A Space that promises no order still yields one deterministic capture.
(= (lang-internal:capture-for
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution)) $input)
   (case (lang-internal:field $execution "profile")
     (("prepared-port-v1"
        (case (langdef:capture-occurrences $input)
          (((SourceOccurrenceViewV1 $view) (SourceOccurrenceViewV1 $view))
           ($other (LangSourceErrorV1 (InputCaptureV1 $other))))))
      ($other (lang-internal:capture-inputs $input)))))

; A native pin captures the whole logical input view without decoding it.
; Unsupported Space realizations preserve the existing copied-snapshot path.
(= (lang-internal:capture-inputs $input)
   (case (langdef:capture-input-view $input)
     (((SourceInputViewV1 $view) (SourceInputViewV1 $view))
      (SourceInputCopyV1
        (SourceInputOccurrencesV1 (lang-internal:freeze-inputs (collapse (get-atoms $input)))))
      ($other (LangSourceErrorV1 (InputCaptureV1 $other))))))

(= (lang-internal:select-inputs $captured $names)
   (case $captured
     (((SourceInputOccurrencesV1 $occurrences)
        (lang-internal:input-occurrences $occurrences (str:set $names)))
      ((SourceInputViewV1 $view)
        (case (langdef:input-view-occurrences $view $names)
          (((Error $call $reason) (LangSourceErrorV1 (InputCaptureV1 $reason)))
           ($occurrences (lang-internal:input-occurrences (lang-internal:freeze-inputs $occurrences) (str:set $names))))))
      ((SourceOccurrenceViewV1 $view)
        (case (langdef:occurrence-select $view $names)
          (((SourceOccurrencesV1 $records) (SourceInputFieldsV1 $records))
           ((Error $call $reason) (LangSourceErrorV1 (InputCaptureV1 $reason)))
           ($other (LangSourceErrorV1 (InputCaptureV1 $other))))))
      ($other (LangSourceErrorV1 (InputCaptureV1 $other))))))

; Freeze only the primitive occurrence input port, before placing a snapshot in a
; resumable cursor. Logical variables never become variables of that cursor.
; Unsupported fields are retained as errors keyed by their relation; unrelated
; occurrences are ignored once the package declares its input heads.
(= (lang-internal:freeze-values $values)
   (if (== (get-metatype $values) Expression)
     (if (== $values ())
       (SourceInputFieldsV1 "")
       (let ($head $tail) (decons-atom $values)
         (if (or (langdef:host-value? "string" $head) (langdef:host-value? "number" $head))
           (let $text (if (langdef:host-value? "string" $head)
                         (str:concat "\"" (str:concat (str:escape metta $head) "\""))
                         (str:number->string $head))
             (case (lang-internal:freeze-values $tail)
               (((SourceInputFieldsV1 $rest) (SourceInputFieldsV1 (str:concat " " (str:concat $text $rest))))
                ($other $other))))
           (SourceInputFieldsErrorV1 (get-metatype $head)))))
     (SourceInputFieldsErrorV1 ImproperOccurrence)))

(= (lang-internal:freeze-occurrence $occurrence)
   (case (get-metatype $occurrence)
     ((Expression
        (if (== $occurrence ()) SourceUnrelatedOccurrenceV1
          (let ($head $tail) (decons-atom $occurrence)
            (if (== (get-metatype $head) Symbol)
              (let $name (str:symbol->string $head)
                (case (lang-internal:freeze-values $tail)
                  (((SourceInputFieldsV1 $text)
                     (SourceCapturedInputV1 $name (str:concat "(" (str:concat $name (str:concat $text ")\n")))))
                   ($other (SourceCapturedInputErrorV1 $name $other)))))
              SourceUnrelatedOccurrenceV1))))
      (Symbol
        (let $name (str:symbol->string $occurrence)
          (SourceCapturedInputV1 $name (str:concat $name "\n"))))
      ($other SourceUnrelatedOccurrenceV1))))

(= (lang-internal:freeze-inputs $occurrences)
   (if (== (get-metatype $occurrences) Expression)
     (if (== $occurrences ()) ()
       (let* ((($head $tail) (decons-atom $occurrences))
              ($frozen (lang-internal:freeze-occurrence $head))
              ($rest (lang-internal:freeze-inputs $tail)))
         (cons-atom $frozen $rest)))
     ()))

(= (lang-internal:input-occurrence $occurrence $heads)
   (case $occurrence
     (((SourceCapturedInputV1 $name $text)
        (SourceInputFieldsV1 (if (str:is-set-member $heads $name) $text "")))
      ((SourceCapturedInputErrorV1 $name $why)
        (if (str:is-set-member $heads $name)
          (LangSourceErrorV1 (NonPrimitiveInputV1 $name $why)) (SourceInputFieldsV1 "")))
      ($other (SourceInputFieldsV1 "")))))

(= (lang-internal:input-occurrences $occurrences $heads)
   (if (== (get-metatype $occurrences) Expression)
     (if (== $occurrences ())
       (SourceInputFieldsV1 "")
       (let ($head $tail) (decons-atom $occurrences)
         (case (lang-internal:input-occurrence $head $heads)
           (((SourceInputFieldsV1 $first)
              (case (lang-internal:input-occurrences $tail $heads)
                (((SourceInputFieldsV1 $rest) (SourceInputFieldsV1 (str:concat $first $rest)))
                 ($other $other))))
            ($other $other)))))
     (SourceInputFieldsV1 "")))

; The checked program wire also selects optional native implementations of
; the declared observation. The capture is retained through publication.
(= (lang-internal:prepare $invocation $source $sink $capture $forest $read)
   (case (lang-internal:select-native-execution $invocation $capture $read)
     (((SourceExecutionStartedV1 $run)
        (LangStepV1 (LangNativeExecutionV1 $run $sink $capture)))
      (SourceExecutionDeclinedV1
        (lang-internal:prepare-text $invocation $source $sink $capture $forest $read))
      ($failure (lang-internal:diagnostic $source $failure)))))

(= (lang-internal:select-native-execution
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     $capture $read)
   (case $capture
     (((SourceInputViewV1 $view)
        (langdef:start-source-execution $compiler (lang-internal:json-field $read "program") $view
          (lang-internal:field $compiler-data "namespaceSeparator")
          (lang-internal:field $execution "observation")))
      ($other SourceExecutionDeclinedV1))))

(= (lang-internal:prepare-text
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     $source
     $sink
     $occurrences
     $forest
     $read)
   (let*
     (($separator (lang-internal:field $compiler-data "namespaceSeparator"))
      ($wire (lang-internal:json-field $read "program"))
      ($input-names (lang-internal:json-array (lang-internal:json-field $read "inputs")))
      ($operation (lang-internal:field $compiler-data "prepare")))
     (case (lang-internal:select-inputs $occurrences $input-names)
       (((SourceInputFieldsV1 $facts)
           (let $response
             (let $request-data
               (LCons $wire (LCons $facts (LCons $separator (LCons "lang:compiled" LNil))))
               (langdef:source-compiler-call $compiler $operation $request-data))
             (case (lang-internal:reply $response)
               (((LangReplyV1 $prepared)
                   (case (lang-internal:json-field $prepared "status")
                     (("unadmitted"
                        (LangRunUnadmittedV1 $owner
                          (SourceObligationV1 $source (lang-internal:json-field $prepared "reason"))))
                      ($status
                        (case (lang-internal:field $execution "profile")
                          (("prepared-port-v1"
                             (lang-internal:start-port $owner $source $sink $wire $prepared $occurrences))
                           ($profile
                             (lang-internal:start $owner $source $sink $forest $wire $prepared))))))))
                ($other (lang-internal:diagnostic $source $other))))))
        ($other (lang-internal:diagnostic $source $other))))))

; The package port: begin, one bounded unit of guest work, and outcome.
; The capture travels with the run to the publication boundary.
(= (lang-internal:start-port $language $source $sink $wire $prepared $capture)
   (let* (($code (lang-internal:json-field $prepared "definitions"))
          ($dictionary (lang-internal:json-field $prepared "dictionary"))
          ($program (new-space)))
     (case (module:install-definitions $program $code)
       (((Error $call $reason) (LangRuntimeErrorV1 Install (Error $call $reason)))
        ($installed
          (if $installed
            (case (collapse (evalc (lang:compiled:begin) $program))
              ((($state) (LangStepV1 (LangPortExecutionV1 $language $source $program $wire $dictionary $state $sink $capture)))
               ($other (LangRuntimeErrorV1 Begin $other))))
            (LangRuntimeErrorV1 Install)))))))

(= (lang-internal:start $language $source $sink $forest $wire $prepared)
   (let* (($code (lang-internal:json-field $prepared "definitions"))
          ($dictionary (lang-internal:json-field $prepared "dictionary"))
          ($program (new-space)))
     (case (module:install-definitions $program $code)
       (((Error $call $reason) (LangRuntimeErrorV1 Install (Error $call $reason)))
        ($installed
          (if $installed
            (case (collapse (evalc (lang:compiled:begin) $program))
              ((($machine) (LangStepV1 (LangExecutionV1 $language $source $forest $program $wire $dictionary $machine $sink)))
               ($other (LangRuntimeErrorV1 Begin $other))))
            (LangRuntimeErrorV1 Install)))))))

; A pending value owns a shared cursor: aliases resume its latest state.
; An already completed cursor returns its result without republishing it.
; Execution keeps the bound language handle; its component data is read at
; preparation and observation boundaries, rather than copied at every tick.
(= (lang:resume $pending $budget)
   (if (langdef:natural-budget? $budget)
     (case $pending
       (((LangPendingV1 $cursor) (lang-internal:work $cursor $budget))
        ((MilPendingV1 $cursor $partial $stats)
          (lang-internal:mil-resume $cursor $partial $stats $budget))
        ($other (LangArgumentErrorV1 Continuation $other))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang-internal:set-cursor $cursor $next)
   (langdef:replace-source-cursor $cursor (LangCursorStateV1 $next)))

(= (lang-internal:work $cursor $budget)
   (let $stored (langdef:source-cursor-state $cursor)
     (case $stored
       (((LangCursorStateV1 $state)
           (case $state
             (((LangFailedV1 $retained-state $failure) $failure)
              ((LangDoneV1 $outputs) (LangCompleteV1 $outputs))
              ((LangPublicationV1 $output () $outputs)
                (let $_ (lang-internal:set-cursor $cursor (LangDoneV1 $outputs))
                  (LangCompleteV1 $outputs)))
              ((LangAdditionsV1 $output $mode () $outputs)
                (let $_ (lang-internal:set-cursor $cursor (LangDoneV1 $outputs))
                  (LangCompleteV1 $outputs)))
              ((LangNativeExecutionV1 $run $sink $capture)
                (if (== $budget 0)
                  (LangPendingV1 $cursor)
                  (lang-internal:work-native $cursor $state $run $sink $capture $budget)))
              ($other
                (if (== $budget 0)
                  (LangPendingV1 $cursor)
                  (case (lang-internal:unit $state)
                    (((LangStepV1 $next)
                        (let $_ (lang-internal:set-cursor $cursor $next)
                          (lang-internal:work $cursor (- $budget 1))))
                     ($failure
                        (let $_ (lang-internal:set-cursor $cursor (LangFailedV1 $state $failure))
                          $failure)))))))))
        ($other (LangArgumentErrorV1 ContinuationCursor $other))))))

(= (lang-internal:work-native $cursor $state $run $sink $capture $budget)
   (case (langdef:advance-source-execution $run $budget)
     (((SourceExecutionPendingV1 $used) (LangPendingV1 $cursor))
      ((SourceExecutionDoneV1 $used $reply)
        (lang-internal:finish-native $cursor $state (- $budget $used)
          (lang-internal:port-result (json:parse $reply) $sink $capture)))
      ($failure (lang-internal:finish-native $cursor $state 0 $failure)))))

(= (lang-internal:finish-native $cursor $state $allowance $transition)
   (case $transition
     (((LangStepV1 $next)
        (let $_ (lang-internal:set-cursor $cursor $next)
          (lang-internal:work $cursor $allowance)))
      ($failure
        (let $_ (lang-internal:set-cursor $cursor (LangFailedV1 $state $failure))
          $failure)))))

(= (lang-internal:unit $state)
   (case $state
     (((LangPrepareNativeV1 $language $source $sink $occurrences $forest $read)
         (lang-internal:prepare $language $source $sink $occurrences $forest $read))
      ((LangPrepareMettaV1 $owner $source $space $data $program $names $occurrences $sink)
         (lang-internal:prepare-metta $owner $source $space $data $program $names $occurrences $sink))
      ((LangReadV1 $language $source $sink $occurrences $work $results $depth $forest)
         (lang-internal:read $language $source $sink $occurrences $work $results $depth))
      ((LangVerifyV1 $language $source $sink $occurrences $values $forest $forest-wire $identity-wire $rounds)
         (lang-internal:verify $language $source $sink $occurrences $values $forest $forest-wire $identity-wire $rounds))
      ((LangExecutionV1 $language $source $forest $program $wire $dictionary $machine $sink)
         (let $answers (collapse (evalc (gslt:snapshot:advance $machine 1 100) $program))
           (case $answers
             ((($next)
                 (lang-internal:after-tick
                   $language $source $forest $program $wire $dictionary $next $sink))
              ($other (LangRuntimeErrorV1 Step $other))))))
      ((LangPublicationV1 $output $pending $outputs)
         (if (and (== (get-metatype $pending) Expression) (not (== $pending ())))
           (let ($head $tail) (decons-atom $pending)
             (lang-internal:publish-unit $output $head $tail $outputs))
           (LangRuntimeErrorV1 State (LangPublicationV1 $output $pending $outputs))))
      ((LangPortExecutionV1 $language $source $program $wire $dictionary $machine $sink $capture)
         (lang-internal:port-unit $language $source $program $wire $dictionary $machine $sink $capture))
      ((LangTransformV1 $output $capture $mode $consume $additions $outputs)
         (lang-internal:transform-unit $output $capture $mode $consume $additions $outputs))
      ((LangAdditionsV1 $output $mode $pending $outputs)
         (if (and (== (get-metatype $pending) Expression) (not (== $pending ())))
           (let ($head $tail) (decons-atom $pending)
             (lang-internal:addition-unit $output $mode $head $tail $outputs))
           (LangRuntimeErrorV1 State (LangAdditionsV1 $output $mode $pending $outputs))))
      ($other (LangRuntimeErrorV1 State $other)))))

; One port unit either advances a pending run once or observes its outcome.
(= (lang-internal:port-unit $language $source $program $wire $dictionary $machine $sink $capture)
   (case (collapse (evalc (lang:compiled:outcome $machine) $program))
     (((LangPortPendingV1)
        (case (collapse (evalc (lang:compiled:advance $machine) $program))
          ((($next) (LangStepV1 (LangPortExecutionV1 $language $source $program $wire $dictionary $next $sink $capture)))
           ($other (LangRuntimeErrorV1 Step $other)))))
      (((LangPortDoneV1 $data))
        (lang-internal:port-observe (lang-internal:components $language) $wire $dictionary $data $sink $capture))
      ($other (LangRuntimeErrorV1 Outcome $other)))))

; Observation decodes guest data; a failed or faulted run publishes nothing.
(= (lang-internal:port-observe
     (LangComponentsV1 $module $parser $compiler $compiler-data $execution) $wire $dictionary $data $sink $capture)
   (case $compiler
     (((LangMettaCompilerV1 $space)
        (case (lang-internal:metta-call $compiler $compiler-data "observe" ($dictionary $data))
          (((LangReplyV1 MettaFailedV1) LangGuestFailureV1)
           ((LangReplyV1 (MettaFaultV1 $reason)) (LangGuestFaultV1 $reason))
           ((LangReplyV1 (MettaCompleteV1 $values $consume $additions))
             (lang-internal:port-finish-metta $sink $capture $values $consume $additions))
           ($other $other))))
      ($native
        (lang-internal:port-observe-native
          (LangComponentsV1 $module $parser $compiler $compiler-data $execution) $wire $dictionary $data $sink $capture)))))

(= (lang-internal:port-finish-metta LangIsolatedV1 $capture $values $consume $additions)
   (LangStepV1 (LangDoneV1 $values)))
(= (lang-internal:port-finish-metta (LangPublishV1 $output) $capture $values $consume $additions)
   (LangStepV1 (LangTransformV1 $output $capture LangMultisetV1 $consume $additions $values)))

(= (lang-internal:port-observe-native
     (LangComponentsV1 $module $parser $compiler $compiler-data $execution) $wire $dictionary $data $sink $capture)
   (let* (($separator (lang-internal:field $compiler-data "namespaceSeparator"))
          ($operation (lang-internal:field $compiler-data "observe"))
          ($request-data (LCons $wire (LCons $dictionary (LCons (repr $data) (LCons $separator LNil)))))
          ($reply (lang-internal:reply (langdef:source-compiler-call $compiler $operation $request-data))))
     (case $reply
       (((LangReplyV1 $observed) (lang-internal:port-result $observed $sink $capture))
        ($other $other)))))

(= (lang-internal:port-result $observed $sink $capture)
   (case (lang-internal:json-field $observed "status")
     (("complete"
        (case (lang-internal:host-atoms (lang-internal:json-array (lang-internal:json-field $observed "values")))
          (((LangValuesV1 $values) (lang-internal:port-finish $sink $capture $observed $values))
           ($other $other))))
      ("failed" LangGuestFailureV1)
      ("fault" (LangGuestFaultV1 (lang-internal:json-field $observed "reason")))
      ($other (LangProtocolErrorV1 Status $other)))))

(= (lang-internal:port-finish LangIsolatedV1 $capture $observed $values)
   (LangStepV1 (LangDoneV1 $values)))
(= (lang-internal:port-finish (LangPublishV1 $output) $capture $observed $values)
   (let $publication (lang-internal:json-field $observed "publication")
     (case ((lang-internal:json-field $publication "kind")
            (lang-internal:json-field $publication "mode")
            (lang-internal:host-atoms (lang-internal:json-array (lang-internal:json-field $publication "additions"))))
       ((("transform" "multiset" (LangValuesV1 $additions))
          (LangStepV1 (LangTransformV1 $output $capture LangMultisetV1
            (lang-internal:json-array (lang-internal:json-field $publication "consume")) $additions $values)))
        (("transform" "insert-absent" (LangValuesV1 $additions))
          (LangStepV1 (LangTransformV1 $output $capture LangInsertAbsentV1
            (lang-internal:json-array (lang-internal:json-field $publication "consume")) $additions $values)))
        ($other (LangProtocolErrorV1 Publication $other))))))

; The contraction is one unit: it removes exactly the consumed captured
; occurrences from the unchanged captured Space, or refuses with no effect.
; Another output Space leaves the input untouched and receives the store.
(= (lang-internal:transform-unit $output $capture $mode $consume $additions $outputs)
   (case $capture
     (((SourceOccurrenceViewV1 $view)
        (case (langdef:occurrence-contract $view $output $consume)
          (((SourceOccurrencesContractedV1 $count) (LangStepV1 (LangAdditionsV1 $output $mode $additions $outputs)))
           (SourceOccurrenceDistinctV1 (LangStepV1 (LangAdditionsV1 $output $mode $outputs $outputs)))
           ((SourceOccurrenceRefusedV1 $reason) (LangPublicationRefusedV1 $reason))
           ($other (LangPublicationRefusedV1 $other)))))
      ((SourceInputViewV1 $view)
        (if (== $consume ())
          (LangStepV1 (LangAdditionsV1 $output $mode $additions $outputs))
          (LangPublicationRefusedV1 (OccurrenceCaptureV1 $capture))))
      ($other (LangPublicationRefusedV1 (OccurrenceCaptureV1 $other))))))

; Each addition is one unit. A multiset addition adds one more occurrence,
; keeping equal occurrences already present; insert-absent adds a value only
; when no equal occurrence is present.
(= (lang-internal:addition-unit $destination LangMultisetV1 $head $tail $outputs)
   (case (add-atom $destination $head)
     (((Error $call $reason) (LangPublicationErrorV1 $destination $head $tail $outputs (Error $call $reason)))
      ($added (LangStepV1 (LangAdditionsV1 $destination LangMultisetV1 $tail $outputs))))))
(= (lang-internal:addition-unit $destination LangInsertAbsentV1 $head $tail $outputs)
   (case (add-atom-nodup $destination $head)
     ((() (LangStepV1 (LangAdditionsV1 $destination LangInsertAbsentV1 $tail $outputs)))
      ($refusal (LangPublicationErrorV1 $destination $head $tail $outputs $refusal)))))

; Structural host atoms keep symbol, integer, string and expression kinds.
(= (lang-internal:host-atom $record)
   (case $record
     (((JsonObject ((JsonPair "symbol" $name)))
        (if (langdef:host-value? "string" $name)
          (LangValueV1 (str:string->symbol $name)) (LangProtocolErrorV1 Symbol $record)))
      ((JsonObject ((JsonPair "integer" $digits))) (lang-internal:number "number" $digits))
      ((JsonObject ((JsonPair "string" $text)))
        (if (langdef:host-value? "string" $text) (LangValueV1 $text) (LangProtocolErrorV1 String $record)))
      ((JsonObject ((JsonPair "expression" (JsonArray $items))))
        (case (lang-internal:host-atoms $items)
          (((LangValuesV1 $values) (LangValueV1 $values))
           ($other $other))))
      ($other (LangProtocolErrorV1 HostAtom $other)))))

(= (lang-internal:host-atoms $items)
   (if (== (get-metatype $items) Expression)
     (if (== $items ())
       (LangValuesV1 ())
       (let ($head $tail) (decons-atom $items)
         (case ((lang-internal:host-atom $head) (lang-internal:host-atoms $tail))
           ((((LangValueV1 $value) (LangValuesV1 $rest))
              (let $joined (cons-atom $value $rest) (LangValuesV1 $joined)))
            ($other (LangProtocolErrorV1 HostAtoms $other))))))
     (LangProtocolErrorV1 HostAtoms $items)))

(= (lang-internal:after-tick $language $source $forest $program $wire $dictionary $machine $sink)
   (case $machine
     (((SnapshotClosure $status $round $plan $standard $request $metadata $relation $static $facts $keys $history $runner)
        (case $status
          ((SnapshotComplete (lang-internal:observe (lang-internal:components $language) $wire $dictionary $facts $sink))
           (SnapshotPending (LangStepV1 (LangExecutionV1 $language $source $forest $program $wire $dictionary $machine $sink)))
           ($other (LangRuntimeErrorV1 Status $other)))))
      ($other (LangRuntimeErrorV1 State $machine)))))

(= (lang-internal:observe
     (LangComponentsV1 $module $parser $compiler $compiler-data $execution)
     $wire
     $dictionary
     $facts
     $sink)
   (let* (($separator (lang-internal:field $compiler-data "namespaceSeparator"))
          ($fact-text (repr $facts))
          ($operation (lang-internal:field $compiler-data "observe"))
          ($response
            (let $request-data
              (LCons $wire (LCons $dictionary (LCons $fact-text (LCons $separator LNil))))
              (langdef:source-compiler-call $compiler $operation $request-data))))
     (case (lang-internal:reply $response)
       (((LangReplyV1 $observed)
           (case (lang-internal:outputs
                   (lang-internal:json-array (lang-internal:json-field $observed "facts")))
             (((LangOutputsV1 $outputs) (lang-internal:finish $sink $outputs))
              ($other $other))))
        ($other $other)))))

(= (lang-internal:value $record)
   (let* (($kind (lang-internal:json-field $record "kind"))
          ($text (lang-internal:json-field $record "value")))
     (case $kind
       (("string" (if (langdef:host-value? "string" $text) (LangValueV1 $text) (LangProtocolErrorV1 Scalar $record)))
        ("number" (lang-internal:number $kind $text))
        ("unsigned" (lang-internal:number $kind $text))
        ($other (LangProtocolErrorV1 ScalarKind $other))))))

(= (lang-internal:number $kind $text)
   (let $value (str:string->number $text)
     (if (langdef:host-value? $kind $value) (LangValueV1 $value) (LangProtocolErrorV1 Scalar $text))))

(= (lang-internal:values $values)
   (if (== (get-metatype $values) Expression)
     (if (== $values ())
       (LangValuesV1 ())
       (let ($head $tail) (decons-atom $values)
         (case ((lang-internal:value $head) (lang-internal:values $tail))
           ((((LangValueV1 $value) (LangValuesV1 $rest))
              (let $joined (cons-atom $value $rest) (LangValuesV1 $joined)))
            ($other (LangProtocolErrorV1 Values $other))))))
     (LangProtocolErrorV1 Values $values)))

(= (lang-internal:output $record)
   (let $name (lang-internal:json-field $record "relation")
     (if (langdef:host-value? "string" $name)
       (case (lang-internal:values (lang-internal:json-array (lang-internal:json-field $record "values")))
         (((LangValuesV1 $values)
            (let* (($sym (str:string->symbol $name))
                   ($atom (cons-atom $sym $values)))
              (LangValueV1 $atom)))
          ($other $other)))
       (LangProtocolErrorV1 Relation $record))))

(= (lang-internal:outputs $outputs)
   (if (== (get-metatype $outputs) Expression)
     (if (== $outputs ())
       (LangOutputsV1 ())
       (let ($head $tail) (decons-atom $outputs)
         (case ((lang-internal:output $head) (lang-internal:outputs $tail))
           ((((LangValueV1 $value) (LangOutputsV1 $rest))
              (let $joined (cons-atom $value $rest) (LangOutputsV1 $joined)))
            ($other (LangProtocolErrorV1 Outputs $other))))))
     (LangProtocolErrorV1 Outputs $outputs)))

(= (lang-internal:finish LangIsolatedV1 $outputs)
   (LangStepV1 (LangDoneV1 $outputs)))
(= (lang-internal:finish (LangPublishV1 $output) $outputs)
   (LangStepV1 (LangPublicationV1 $output $outputs $outputs)))

; Each unit below commits at most one fact and retains the remaining list.
; Existing duplicate occurrences are unaffected by insert-if-absent.
(= (lang-internal:publish-unit $destination $head $tail $outputs)
   (case (add-atom-nodup $destination $head)
     ((() (LangStepV1 (LangPublicationV1 $destination $tail $outputs)))
      ($refusal (LangPublicationErrorV1 $destination $head $tail $outputs $refusal)))))

(= (lang-internal:begin-read $language $source $sink $occurrences $budget)
   (lang-internal:start-units
     (LangReadV1 $language $source $sink $occurrences 4000000 65536 4096 NoSourceForestV1) $budget))
(= (lang-internal:start-units $state $budget)
   (let $cursor (langdef:source-cursor (LangCursorStateV1 $state))
     (lang-internal:work $cursor $budget)))

(= (lang-internal:diagnostic $source $error)
   (case $error
     (((LangSourceErrorV1 $message) (LangSourceErrorV1 (SourceDiagnosticV1 $source $message)))
      ($other $other))))

; ---- Unified MeTTa-IL bridge for .module pages and compiled programs ---------

(= (lang-internal:ensure-mil)
   (if (get-state &lang-internal-mil-loaded)
     True
     (case (lang-dialect:try-import-mil)
       (((Error $call $reason) False)
        ($ok (let $_ (change-state! &lang-internal-mil-loaded True) True))))))

(= (lang-internal:is-mil-value? $val)
   (case $val
     (((MilProgramV1 $meta $spaces $ir $admission) True)
      ((LangMilAtV1 $mil $sort) True)
      ((LangDefinitionV1 (LangMilV1 $page $mil)) True)
      ((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort)) True)
      ((LangPageV1 $n $name $path $theory $sort) True)
      ((MilErrorV1 $reason) True)
      ($other False))))

(= (lang-internal:is-mil-compile-target? $val)
   (if (lang-internal:is-mil-value? $val)
     True
     (case $val
       (((ModuleSource $path $theory $library) True)
        ($other False)))))

(= (lang-internal:page-library-of $n)
   (let $hits (collapse (match &lang-internal-pages (lang-internal:page-library $n $lib) $lib))
     (if (== $hits ()) LNil (car-atom $hits))))

(= (lang-internal:page->mil (LangPageV1 $n $name $path $theory $sort))
   (let $cached (collapse (match &lang-internal-pages (lang-internal:page-mil $n $prog) $prog))
     (if (== $cached ())
       (let* (($_ (lang-internal:ensure-mil))
              ($lib (lang-internal:page-library-of $n))
              ($loaded (mil:load-module $path $theory $lib)))
         (case $loaded
           (((MilProgramV1 $meta $spaces $ir $admission)
              (let $_2 (add-atom &lang-internal-pages (lang-internal:page-mil $n (MilProgramV1 $meta $spaces $ir $admission)))
                (MilProgramV1 $meta $spaces $ir $admission)))
            ($other $other))))
       (car-atom $cached))))

(= (lang-internal:resolve-mil $language)
   (let $val (lang-internal:language $language)
     (case $val
       (((MilProgramV1 $meta $spaces $ir $admission)
          (LangMilResolvedV1 (MilProgramV1 $meta $spaces $ir $admission) any))
        ((LangMilAtV1 (MilProgramV1 $meta $spaces $ir $admission) $sort)
          (LangMilResolvedV1 (MilProgramV1 $meta $spaces $ir $admission) $sort))
        ((LangDefinitionV1 (LangMilV1 (LangPageV1 $n $name $path $theory $sort) $mil))
          (LangMilResolvedV1 $mil $sort))
        ((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
          (case (lang-internal:page->mil (LangPageV1 $n $name $path $theory $sort))
            (((MilProgramV1 $meta $spaces $ir $admission)
               (LangMilResolvedV1 (MilProgramV1 $meta $spaces $ir $admission) $sort))
             ($other (LangMilFaultV1 $other)))))
        ((LangPageV1 $n $name $path $theory $sort)
          (case (lang-internal:page->mil (LangPageV1 $n $name $path $theory $sort))
            (((MilProgramV1 $meta $spaces $ir $admission)
               (LangMilResolvedV1 (MilProgramV1 $meta $spaces $ir $admission) $sort))
             ($other (LangMilFaultV1 $other)))))
        ((LangDefinitionUnadmittedV1 $what $why)
          (LangMilFaultV1 (LangDefinitionUnadmittedV1 $what $why)))
        ((MilErrorV1 $reason) (LangMilFaultV1 (MilErrorV1 $reason)))
        ($other (LangNotMilV1 $val))))))

(= (lang-internal:mil-compile-single $language)
   (let $val (lang-internal:language $language)
     (case $val
       (((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
          (lang-internal:page->mil (LangPageV1 $n $name $path $theory $sort)))
        ((LangPageV1 $n $name $path $theory $sort)
          (lang-internal:page->mil (LangPageV1 $n $name $path $theory $sort)))
        ((LangDefinitionV1 (LangMilV1 $page $mil)) $mil)
        ((MilProgramV1 $meta $spaces $ir $admission)
          (let $_ (lang-internal:ensure-mil)
            (mil:compile (MilProgramV1 $meta $spaces $ir $admission) default)))
        ((LangMilAtV1 $mil $sort)
          (let $_ (lang-internal:ensure-mil) (mil:compile $mil default)))
        ((ModuleSource $path $theory $library)
          (let $_ (lang-internal:ensure-mil)
            (mil:compile (ModuleSource $path $theory $library) default)))
        ((LangDefinitionUnadmittedV1 $what $why) (LangDefinitionUnadmittedV1 $what $why))
        ((MilErrorV1 $reason) (MilErrorV1 $reason))
        ($other (LangDefinitionUnadmittedV1 $other BoundLanguageExpectedV1))))))

(= (lang-internal:mil-compile-pair $resolved $source)
   (if (== $resolved MeTTaIL)
     (let $_ (lang-internal:ensure-mil) (mil:compile $source default))
     (case $resolved
       (((ModuleSource $path $theory $library)
          (let $_ (lang-internal:ensure-mil)
            (mil:compile (ModuleSource $path $theory $library) $source)))
        ($target
          (if (or (== $source default) (== $source ()))
            (lang-internal:mil-compile-single $target)
            (case $source
              (((MilProgramV1 $meta $spaces $ir $admission)
                 (let $_ (lang-internal:ensure-mil)
                   (mil:compile (MilProgramV1 $meta $spaces $ir $admission) default)))
               ((ModuleSource $path $theory $library)
                 (let $_ (lang-internal:ensure-mil)
                   (mil:compile (ModuleSource $path $theory $library) default)))
               ($other
                 (if (== (get-metatype $other) Expression)
                   (let $_ (lang-internal:ensure-mil) (mil:compile $other default))
                   (case (lang-internal:resolve-mil $target)
                     (((LangMilResolvedV1 $prog $sort)
                        (let $_ (lang-internal:ensure-mil) (mil:compile $prog $other)))
                      ((LangMilFaultV1 $fault) $fault)
                      ($other2 (LangRunUnadmittedV1 $other2 $source))))))))))))))

; Defense-in-depth completion guard: never report completion or publish
; partial answers when search stats indicate (finished false) or (cycle true).
(= (lang-internal:stats-entry-incomplete? $entry)
   (if (== (get-metatype $entry) Expression)
     (if (== (size-atom $entry) 2)
       (let* (($k (car-atom $entry))
              ($tail (cdr-atom $entry))
              ($v (car-atom $tail)))
         (if (== $k finished)
           (or (== $v False) (== $v false))
           (if (== $k cycle)
             (or (== $v True) (== $v true))
             False)))
       False)
     False))

(= (lang-internal:stats-list-incomplete? $items)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) False
       (let ($head $tail) (decons-atom $items)
         (if (lang-internal:stats-entry-incomplete? $head)
           True
           (lang-internal:stats-list-incomplete? $tail))))
     False))

(= (lang-internal:stats-incomplete? $stats)
   (if (== (get-metatype $stats) Expression)
     (if (== $stats ()) False
       (let ($head $tail) (decons-atom $stats)
         (if (== $head stats)
           (lang-internal:stats-list-incomplete? $tail)
           (lang-internal:stats-list-incomplete? $stats))))
     False))

(= (lang-internal:guard-completion $result $retry)
   (case $result
     (((MilPendingV1 $cursor $partial $stats)
        (MilPendingV1 $cursor $partial $stats))
      ((MilCompleteV1 $answers $stats)
        (if (lang-internal:stats-incomplete? $stats)
          (MilPendingV1 $retry $answers $stats)
          (MilCompleteV1 $answers $stats)))
      ((MilProofV1 (MilCompleteV1 $answers $stats) $proof)
        (if (lang-internal:stats-incomplete? $stats)
          (MilPendingV1 $retry $answers $stats)
          (MilProofV1 (MilCompleteV1 $answers $stats) $proof)))
      ((MilProofV1 (MilPendingV1 $cursor $partial $stats) $proof)
        (MilPendingV1 $cursor $partial $stats))
      ($other $other))))

(= (lang-internal:answers-count $answers)
   (if (== (get-metatype $answers) Expression) (size-atom $answers) 0))

; Bounded-existential query modes (once, first, (at-most k)) are complete once
; enough answers are collected, even when exhaustive saturation stopped early
; with (finished false). Exhaustive modes (all, bag, set, proof) still require
; (finished true) and (cycle false).
(= (lang-internal:query-mode-complete? $mode $answers $stats)
   (if (not (lang-internal:stats-incomplete? $stats))
     True
     (if (or (== $mode once) (== $mode first))
       (>= (lang-internal:answers-count $answers) 1)
       (if (if (== (get-metatype $mode) Expression)
             (== (size-atom $mode) 2)
             False)
         (let* (($mh (car-atom $mode))
                ($mt (cdr-atom $mode))
                ($k (car-atom $mt)))
           (if (== $mh at-most)
             (if (langdef:natural-budget? $k)
               (>= (lang-internal:answers-count $answers) $k)
               False)
             False))
         False))))

(= (lang-internal:wrap-query-cursor $mode $cursor)
   (case $cursor
     (((LangMilQueryCursorV1 $m $inner) (LangMilQueryCursorV1 $m $inner))
      ($other (LangMilQueryCursorV1 $mode $other)))))

(= (lang-internal:guard-query-completion $mode $result $retry)
   (case $result
     (((MilPendingV1 $cursor $partial $stats)
        (let $wrapped (lang-internal:wrap-query-cursor $mode $cursor)
          (MilPendingV1 $wrapped $partial $stats)))
      ((MilCompleteV1 $answers $stats)
        (if (lang-internal:query-mode-complete? $mode $answers $stats)
          (MilCompleteV1 $answers $stats)
          (let $wrapped (lang-internal:wrap-query-cursor $mode $retry)
            (MilPendingV1 $wrapped $answers $stats))))
      ((MilProofV1 (MilCompleteV1 $answers $stats) $proof)
        (if (lang-internal:stats-incomplete? $stats)
          (let $wrapped (lang-internal:wrap-query-cursor $mode $retry)
            (MilPendingV1 $wrapped $answers $stats))
          (MilProofV1 (MilCompleteV1 $answers $stats) $proof)))
      ((MilProofV1 (MilPendingV1 $cursor $partial $stats) $proof)
        (let $wrapped (lang-internal:wrap-query-cursor $mode $cursor)
          (MilPendingV1 $wrapped $partial $stats)))
      ($other $other))))

; Shared mutable alias cell so any alias of a pending cursor always observes
; and advances its latest state (and returns cached completion on budget=0).
(= (lang-internal:alias-seq $cell)
   (let $hits (collapse (match $cell (AliasSeq $n) $n))
     (if (== $hits ()) 0 (car-atom $hits))))

(= (lang-internal:alias-get $cell)
   (let $seq (lang-internal:alias-seq $cell)
     (if (== $seq 0)
       None
       (let $hits (collapse (match $cell (AliasEntry $seq $val) $val))
         (if (== $hits ()) None (let $h (car-atom $hits) (Some $h)))))))

(= (lang-internal:alias-set $cell $val)
   (let* (($old (lang-internal:alias-seq $cell))
          ($next (+ $old 1))
          ($_1 (if (== $old 0) () (let $old-tag (AliasSeq $old) (remove-atom $cell $old-tag))))
          ($next-tag (AliasSeq $next))
          ($_2 (add-atom $cell $next-tag))
          ($entry (AliasEntry $next $val))
          ($_3 (add-atom $cell $entry)))
     $val))

(= (lang-internal:alias-new $inner $partial $stats)
   (let* (($cell (new-space))
          ($state (AliasPending $inner $partial $stats))
          ($_ (lang-internal:alias-set $cell $state)))
     (LangMilAliasCursorV1 $cell)))

(= (lang-internal:alias-wrap $result)
   (case $result
     (((MilPendingV1 (LangMilAliasCursorV1 $cell) $partial $stats)
        (let $cur (LangMilAliasCursorV1 $cell)
          (MilPendingV1 $cur $partial $stats)))
      ((MilPendingV1 $cursor $partial $stats)
        (let $alias (lang-internal:alias-new $cursor $partial $stats)
          (MilPendingV1 $alias $partial $stats)))
      ($other $other))))

(= (lang-internal:mil-eval $language $expr $budget)
   (case (lang-internal:resolve-mil $language)
     (((LangMilResolvedV1 $prog $sort)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:eval $prog $expr $budget))
               ($retry (LangMilRetryV1 eval $prog $expr))
               ($guarded (lang-internal:guard-completion $res $retry)))
          (lang-internal:alias-wrap $guarded)))
      ((LangMilFaultV1 $fault) $fault)
      ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:eval $val))))))

(= (lang-internal:mil-publish-list $output $items)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) ()
       (let ($head $tail) (decons-atom $items)
         (let $_ (add-atom-nodup $output $head)
           (lang-internal:mil-publish-list $output $tail))))
     ()))

(= (lang-internal:next-run-id)
   (let $cur (collapse (match &lang-internal-run-seq (RunSeq $n) $n))
     (let $n (if (== $cur ()) 0 (car-atom $cur))
       (let* (($next (+ $n 1))
              ($_1 (if (== $cur ()) () (remove-atom &lang-internal-run-seq (RunSeq $n))))
              ($_2 (add-atom &lang-internal-run-seq (RunSeq $next))))
         $next))))

(= (lang-internal:mil-run $language $output $budget $expr)
   (let $result (lang-internal:mil-eval $language $expr $budget)
     (case $result
       (((MilCompleteV1 $answers $stats)
          (if (lang-internal:stats-incomplete? $stats)
            (let* (($rid (lang-internal:next-run-id))
                   ($retry (LangMilRetryV1 eval $language $expr))
                   ($rcur (LangMilRunCursorV1 $rid $retry $output))
                   ($alias (lang-internal:alias-new $rcur $answers $stats)))
              (MilPendingV1 $alias $answers $stats))
            (let $_ (lang-internal:mil-publish-list $output $answers)
              (MilCompleteV1 $answers $stats))))
        ((MilPendingV1 $cursor $partial $stats)
          (let* (($rid (lang-internal:next-run-id))
                 ($rcur (LangMilRunCursorV1 $rid $cursor $output))
                 ($alias (lang-internal:alias-new $rcur $partial $stats)))
            (MilPendingV1 $alias $partial $stats)))
        ($other $other)))))

(= (lang-internal:mil-resume $cursor $partial $stats $budget)
   (case $cursor
     (((LangMilAliasCursorV1 $cell)
        (case (lang-internal:alias-get $cell)
          (((Some (AliasDone $done)) $done)
           ((Some (AliasPending $inner $cur-partial $cur-stats))
             (if (== $budget 0)
               (let $cur (LangMilAliasCursorV1 $cell)
                 (MilPendingV1 $cur $cur-partial $cur-stats))
               (let $res (lang-internal:mil-resume-step $inner $cur-partial $cur-stats $budget)
                 (case $res
                   (((MilPendingV1 $next-inner $next-partial $next-stats)
                      (let* (($st (AliasPending $next-inner $next-partial $next-stats))
                             ($_ (lang-internal:alias-set $cell $st))
                             ($cur (LangMilAliasCursorV1 $cell)))
                        (MilPendingV1 $cur $next-partial $next-stats)))
                    ($terminal
                      (let* (($st (AliasDone $terminal))
                             ($_ (lang-internal:alias-set $cell $st)))
                        $terminal)))))))
           ($missing (LangArgumentErrorV1 ContinuationCursor $cursor)))))
      ($direct (lang-internal:mil-resume-step $direct $partial $stats $budget)))))

(= (lang-internal:mil-resume-step $cursor $partial $stats $budget)
   (case $cursor
     (((LangMilAliasCursorV1 $cell)
        (lang-internal:mil-resume (LangMilAliasCursorV1 $cell) $partial $stats $budget))
      ((LangMilRunCursorV1 $run-id $inner $output)
        (let $cached (collapse (match &lang-internal-run-done (RunDone $run-id $done) $done))
          (if (not (== $cached ()))
            (car-atom $cached)
            (let $res (lang-internal:mil-resume $inner $partial $stats $budget)
              (case $res
                (((MilCompleteV1 $answers $s2)
                   (if (lang-internal:stats-incomplete? $s2)
                     (let $rcur (LangMilRunCursorV1 $run-id $inner $output)
                       (MilPendingV1 $rcur $answers $s2))
                     (let* (($_1 (lang-internal:mil-publish-list $output $answers))
                            ($done-val (MilCompleteV1 $answers $s2))
                            ($_2 (add-atom &lang-internal-run-done (RunDone $run-id $done-val))))
                       $done-val)))
                 ((MilPendingV1 $c2 $p2 $s2)
                   (let $rcur (LangMilRunCursorV1 $run-id $c2 $output)
                     (MilPendingV1 $rcur $p2 $s2)))
                 ($other
                   (let $_ (add-atom &lang-internal-run-done (RunDone $run-id $other))
                     $other))))))))
      ((LangMilQueryCursorV1 $mode $inner)
        (case $inner
          (((LangMilRetryV1 query $prog $m $goal)
             (let* (($_ (lang-internal:ensure-mil))
                    ($res (mil:query $prog $m $budget $goal))
                    ($retry (LangMilRetryV1 query $prog $m $goal)))
               (lang-internal:guard-query-completion $m $res $retry)))
           ($raw
             (let* (($_ (lang-internal:ensure-mil))
                    ($pending (MilPendingV1 $raw $partial $stats))
                    ($res (mil:resume $pending $budget)))
               (lang-internal:guard-query-completion $mode $res $raw))))))
      ((LangMilRetryV1 eval $prog $expr)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:eval $prog $expr $budget))
               ($retry (LangMilRetryV1 eval $prog $expr)))
          (lang-internal:guard-completion $res $retry)))
      ((LangMilRetryV1 query $prog $mode $goal)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:query $prog $mode $budget $goal))
               ($retry (LangMilRetryV1 query $prog $mode $goal)))
          (lang-internal:guard-query-completion $mode $res $retry)))
      ((LangMilRetryV1 infer $prog $judgment $inputs)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:infer $prog $budget $judgment $inputs))
               ($retry (LangMilRetryV1 infer $prog $judgment $inputs)))
          (lang-internal:guard-completion $res $retry)))
      ((LangMilRetryV1 check $prog $claim)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:check $prog $budget $claim))
               ($retry (LangMilRetryV1 check $prog $claim)))
          (lang-internal:guard-completion $res $retry)))
      ((LangMilRetryV1 prove $prog $goal)
        (let* (($_ (lang-internal:ensure-mil))
               ($res (mil:prove $prog $budget $goal))
               ($retry (LangMilRetryV1 prove $prog $goal)))
          (lang-internal:guard-completion $res $retry)))
      ((MilCursorV1 $cell query)
        (let* (($_ (lang-internal:ensure-mil))
               ($raw (MilCursorV1 $cell query))
               ($pending (MilPendingV1 $raw $partial $stats)))
          (mil:resume $pending $budget)))
      ($native-cursor
        (let* (($_ (lang-internal:ensure-mil))
               ($pending (MilPendingV1 $native-cursor $partial $stats))
               ($res (mil:resume $pending $budget)))
          (lang-internal:guard-completion $res $native-cursor))))))

(= (lang-internal:sort->stage $sort)
   (case $sort
     ((any any)
      (($single) (lang-internal:sort->stage $single))
      ($other $other))))

(= (lang-internal:first-stage-in-ir $ir)
   (if (== (get-metatype $ir) Expression)
     (if (== $ir ()) default
       (let ($head $tail) (decons-atom $ir)
         (case $head
           (((mil:stage $sname $sbody) $sname)
            ($other (lang-internal:first-stage-in-ir $tail))))))
     default))

(= (lang-internal:default-stage $prog $sort)
   (let $explicit (lang-internal:sort->stage $sort)
     (if (== $explicit any)
       (case $prog
         (((MilProgramV1 $meta $spaces $ir $admission) (lang-internal:first-stage-in-ir $ir))
          ($other default)))
       $explicit)))

; Ergonomic execution, query, inference, checking, proving, revision and
; admission inspection across .module pages and compiled MeTTa-IL programs.
(= (lang:step $language $term)
   (case (lang-internal:resolve-mil $language)
     (((LangMilResolvedV1 $prog $sort)
        (let* (($_ (lang-internal:ensure-mil))
               ($stage (lang-internal:default-stage $prog $sort)))
          (mil:step $prog $stage $term)))
      ((LangMilFaultV1 $fault) $fault)
      ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:step $val))))))
(= (lang:step $language $stage $term)
   (case (lang-internal:resolve-mil $language)
     (((LangMilResolvedV1 $prog $sort)
        (let $_ (lang-internal:ensure-mil) (mil:step $prog $stage $term)))
      ((LangMilFaultV1 $fault) $fault)
      ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:step $val))))))

(= (lang:query $language $goal)
   (lang:query $language all 1000 $goal))
(= (lang:query $language $mode-or-budget $goal)
   (if (langdef:natural-budget? $mode-or-budget)
     (lang:query $language all $mode-or-budget $goal)
     (lang:query $language $mode-or-budget 1000 $goal)))
(= (lang:query $language $mode $budget $goal)
   (if (langdef:natural-budget? $budget)
     (case (lang-internal:resolve-mil $language)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($_ (lang-internal:ensure-mil))
                 ($res (mil:query $prog $mode $budget $goal))
                 ($retry (LangMilRetryV1 query $prog $mode $goal))
                 ($guarded (lang-internal:guard-query-completion $mode $res $retry)))
            (lang-internal:alias-wrap $guarded)))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:query $val)))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang:infer $language $judgment $inputs)
   (lang:infer $language 1000 $judgment $inputs))
(= (lang:infer $language $budget $judgment $inputs)
   (if (langdef:natural-budget? $budget)
     (case (lang-internal:resolve-mil $language)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($_ (lang-internal:ensure-mil))
                 ($res (mil:infer $prog $budget $judgment $inputs))
                 ($retry (LangMilRetryV1 infer $prog $judgment $inputs))
                 ($guarded (lang-internal:guard-completion $res $retry)))
            (lang-internal:alias-wrap $guarded)))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:infer $val)))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang:check $language $claim)
   (lang:check $language 1000 $claim))
(= (lang:check $language $budget $claim)
   (if (langdef:natural-budget? $budget)
     (case (lang-internal:resolve-mil $language)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($_ (lang-internal:ensure-mil))
                 ($res (mil:check $prog $budget $claim))
                 ($retry (LangMilRetryV1 check $prog $claim))
                 ($guarded (lang-internal:guard-completion $res $retry)))
            (lang-internal:alias-wrap $guarded)))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:check $val)))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang:prove $language $goal)
   (lang:prove $language 1000 $goal))
(= (lang:prove $language $budget $goal)
   (if (langdef:natural-budget? $budget)
     (case (lang-internal:resolve-mil $language)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($_ (lang-internal:ensure-mil))
                 ($res (mil:prove $prog $budget $goal))
                 ($retry (LangMilRetryV1 prove $prog $goal))
                 ($guarded (lang-internal:guard-completion $res $retry)))
            (lang-internal:alias-wrap $guarded)))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $val) (MilUnadmittedV1 (UnsupportedLanguage lang:prove $val)))))
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

; Pure revision: never mutates a lang:use-bound state atom or cached page.
(= (lang-internal:unquote-delta $delta)
   (lang-internal:unquote-atom $delta))

(= (lang:revise $language $raw-delta)
   (let* (($val (lang-internal:language $language))
          ($delta (lang-internal:unquote-delta $raw-delta)))
     (case $val
       (((MilProgramV1 $meta $spaces $ir $admission)
          (let $_ (lang-internal:ensure-mil)
            (mil:revise (MilProgramV1 $meta $spaces $ir $admission) $delta)))
        ((LangMilAtV1 (MilProgramV1 $meta $spaces $ir $admission) $sort)
          (let* (($_ (lang-internal:ensure-mil))
                 ($next (mil:revise (MilProgramV1 $meta $spaces $ir $admission) $delta)))
            (case $next
              (((MilProgramV1 $m $sp $i $a) (LangMilAtV1 (MilProgramV1 $m $sp $i $a) $sort))
               ($other $other)))))
        ((LangDefinitionV1 (LangMilV1 $page $mil))
          (let* (($_ (lang-internal:ensure-mil))
                 ($next (mil:revise $mil $delta)))
            (case $next
              (((MilProgramV1 $m $sp $i $a) (LangDefinitionV1 (LangMilV1 $page (MilProgramV1 $m $sp $i $a))))
               ($other $other)))))
        ((LangDefinitionV1 (LangPageV1 $n $name $path $theory $sort))
          (let $page (LangPageV1 $n $name $path $theory $sort)
            (case (lang-internal:page->mil $page)
              (((MilProgramV1 $m0 $sp0 $i0 $a0)
                 (let $next (mil:revise (MilProgramV1 $m0 $sp0 $i0 $a0) $delta)
                   (case $next
                     (((MilProgramV1 $m $sp $i $a) (LangDefinitionV1 (LangMilV1 $page (MilProgramV1 $m $sp $i $a))))
                      ($other $other)))))
               ($fault $fault)))))
        ((LangPageV1 $n $name $path $theory $sort)
          (let $page (LangPageV1 $n $name $path $theory $sort)
            (case (lang-internal:page->mil $page)
              (((MilProgramV1 $m0 $sp0 $i0 $a0)
                 (let $next (mil:revise (MilProgramV1 $m0 $sp0 $i0 $a0) $delta)
                   (case $next
                     (((MilProgramV1 $m $sp $i $a) (LangDefinitionV1 (LangMilV1 $page (MilProgramV1 $m $sp $i $a))))
                      ($other $other)))))
               ($fault $fault)))))
        ((LangDefinitionUnadmittedV1 $what $why) (LangDefinitionUnadmittedV1 $what $why))
        ((MilErrorV1 $reason) (MilErrorV1 $reason))
        ($other (MilUnadmittedV1 (UnsupportedLanguage lang:revise $other)))))))

(= (lang-internal:native-admit-report (LangComponentsV1 $package $parser $compiler $compiler-data $execution))
   (let* (($profile (lang-internal:field $execution "profile"))
          ($exec-lang (lang-internal:field $execution "language"))
          ($host-profile (lang-internal:field $execution "hostProfile"))
          ($observation (lang-internal:field $execution "observation"))
          ($compiler-kind (case (module:portable-field $compiler-data "kind")
                            (((ModuleValueFoundV1 $kind) $kind)
                             ($other "native")))))
     (LangNativeAdmitReportV1
       (Profile $profile)
       (Language $exec-lang)
       (HostProfile $host-profile)
       (Observation $observation)
       (Compiler $compiler-kind))))

(= (lang:admit-report $language)
   (case (lang-internal:resolve-mil $language)
     (((LangMilResolvedV1 $prog $sort)
        (let $_ (lang-internal:ensure-mil) (mil:admit-report $prog)))
      ((LangMilFaultV1 $fault) (MilAdmitReportV1 Unadmitted ($fault)))
      ((LangNotMilV1 $val)
        (case (lang-internal:components $val)
          (((LangComponentsV1 $package $parser $compiler $compiler-data $execution)
             (lang-internal:native-admit-report
               (LangComponentsV1 $package $parser $compiler $compiler-data $execution)))
           ($other (MilAdmitReportV1 Unadmitted ($other)))))))))

; ---- Interactive step-explorer & capture-avoiding HO substitution -----------

(= (lang-internal:number-items $items $idx)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) ()
       (let* ((($head $tail) (decons-atom $items))
              ($pair ($idx $head))
              ($next-idx (+ $idx 1))
              ($rest (lang-internal:number-items $tail $next-idx)))
         (cons-atom $pair $rest)))
     ()))

(= (lang-internal:nth-item $items $idx $cur $total)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) (LangStepOutOfRangeV1 $idx $total)
       (let ($head $tail) (decons-atom $items)
         (if (== $cur $idx) $head
           (lang-internal:nth-item $tail $idx (+ $cur 1) $total))))
     (LangStepOutOfRangeV1 $idx $total)))

(= (lang-internal:steps-from $step-result)
   (case $step-result
     (((MilStepV1 $stage $succs) (lang-internal:number-items $succs 0))
      ($other $other))))

(= (lang-internal:apply-from $step-result $idx)
   (if (langdef:natural-budget? $idx)
     (case $step-result
       (((MilStepV1 $stage $succs)
          (let $count (if (== (get-metatype $succs) Expression) (size-atom $succs) 0)
            (lang-internal:nth-item $succs $idx 0 $count)))
        ($other $other)))
     (LangStepOutOfRangeV1 $idx 0)))

(= (lang-internal:show-one-step $language $succ)
   (case (lang:show $language $succ)
     ((LangNoNotationV1 (repr $succ))
      ($rendered $rendered))))

(= (lang-internal:show-numbered-steps $language $numbered)
   (if (== (get-metatype $numbered) Expression)
     (if (== $numbered ()) ()
       (let* ((($entry $tail) (decons-atom $numbered))
              ($rest (lang-internal:show-numbered-steps $language $tail)))
         (case $entry
           ((($idx $succ)
              (let* (($shown (lang-internal:show-one-step $language $succ))
                     ($pair ($idx $shown)))
                (cons-atom $pair $rest)))
            ($other (cons-atom $other $rest))))))
     $numbered))

(= (lang:steps $language $term)
   (lang-internal:steps-from (lang:step $language $term)))
(= (lang:steps $language $stage $term)
   (lang-internal:steps-from (lang:step $language $stage $term)))

(= (lang:apply $language $term $idx)
   (lang-internal:apply-from (lang:step $language $term) $idx))
(= (lang:apply $language $stage $term $idx)
   (lang-internal:apply-from (lang:step $language $stage $term) $idx))

(= (lang:show-steps $language $term)
   (case (lang:step $language $term)
     (((MilStepV1 $stage $succs)
        (lang-internal:show-numbered-steps $language (lang-internal:number-items $succs 0)))
      ($other $other))))
(= (lang:show-steps $language $stage $term)
   (case (lang:step $language $stage $term)
     (((MilStepV1 $st $succs)
        (lang-internal:show-numbered-steps $language (lang-internal:number-items $succs 0)))
      ($other $other))))

(= (lang:subst $language $body $var $val)
   (case (lang-internal:language $language)
     (((LangDefinitionUnadmittedV1 $what $why) (LangDefinitionUnadmittedV1 $what $why))
      ((MilErrorV1 $reason) (MilErrorV1 $reason))
      ($ok (let $_ (lang-internal:ensure-mil) (mil:ho:subst $body $var $val))))))

(= (lang:alpha-eq $language $a $b)
   (case (lang-internal:language $language)
     (((LangDefinitionUnadmittedV1 $what $why) (LangDefinitionUnadmittedV1 $what $why))
      ((MilErrorV1 $reason) (MilErrorV1 $reason))
      ($ok (let $_ (lang-internal:ensure-mil) (mil:ho:alpha-eq $a $b))))))

; ---- Pure Functional Language Explorer & .module REPL -----------------------

(= (lang-internal:unquote-atom $x)
   (if (== (get-metatype $x) Expression)
     (if (== (size-atom $x) 2)
       (if (== (car-atom $x) quote)
         (let $tail (cdr-atom $x) (car-atom $tail))
         $x)
       $x)
     $x))

(= (lang-internal:reverse-list-acc $items $acc)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) $acc
       (let* ((($head $tail) (decons-atom $items))
              ($acc2 (cons-atom $head $acc)))
         (lang-internal:reverse-list-acc $tail $acc2)))
     $acc))

(= (lang-internal:reverse-list $items)
   (lang-internal:reverse-list-acc $items ()))

(= (lang-internal:snoc-list $items $item)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) ($item)
       (let* ((($head $tail) (decons-atom $items))
              ($rest (lang-internal:snoc-list $tail $item)))
         (cons-atom $head $rest)))
     ($item)))

(= (lang-internal:explore-parse-lang $val $stage)
   (if (== $stage any)
     $val
     (if (langdef:host-value? "string" $stage)
       (lang:at $val ($stage))
       (lang:at $val $stage))))

(= (lang-internal:explore-input $val $stage $term-or-text)
   (if (langdef:host-value? "string" $term-or-text)
     (let $parsed (lang:parse (lang-internal:explore-parse-lang $val $stage) $term-or-text)
       (case $parsed
         ((LangNoNotationV1 $term-or-text)
          ($other $other))))
     $term-or-text))

(= (lang-internal:explore-render $lang $stage $term)
   (let $target (lang-internal:explore-parse-lang $lang $stage)
     (let $as-text (lang:repr $target $term)
       (if (langdef:host-value? "string" $as-text)
         $as-text
         (case (lang:show $target $term)
           ((LangNoNotationV1 (repr $term))
            ($shown $shown)))))))

(= (lang-internal:explore-render-list $lang $stage $items)
   (if (== (get-metatype $items) Expression)
     (if (== $items ()) ()
       (let* ((($head $tail) (decons-atom $items))
              ($rendered (lang-internal:explore-render $lang $stage $head))
              ($rest (lang-internal:explore-render-list $lang $stage $tail)))
         (cons-atom $rendered $rest)))
     ()))

(= (lang:explore $language $term-or-text)
   (let $val (lang-internal:language $language)
     (case (lang-internal:resolve-mil $val)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($stage (lang-internal:default-stage $prog $sort))
                 ($term (lang-internal:explore-input $val $sort $term-or-text)))
            (case $term
              (((LangTextRefusedV1 $msg) (LangTextRefusedV1 $msg))
               ($ok (LangExplorerV1 $val $stage $ok ()))))))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $other) (MilUnadmittedV1 (UnsupportedLanguage lang:explore $other)))))))

(= (lang:explore $language $stage $term-or-text)
   (let $val (lang-internal:language $language)
     (case (lang-internal:resolve-mil $val)
       (((LangMilResolvedV1 $prog $sort)
          (let* (($eff-stage (lang-internal:sort->stage $stage))
                 ($term (lang-internal:explore-input $val $stage $term-or-text)))
            (case $term
              (((LangTextRefusedV1 $msg) (LangTextRefusedV1 $msg))
               ($ok (LangExplorerV1 $val $eff-stage $ok ()))))))
        ((LangMilFaultV1 $fault) $fault)
        ((LangNotMilV1 $other) (MilUnadmittedV1 (UnsupportedLanguage lang:explore $other)))))))

(= (lang-internal:explore-cmd-eval (LangExplorerV1 $lang $stage $current $history) $raw-cmd)
   (let* (($session (LangExplorerV1 $lang $stage $current $history))
          ($cmd (lang-internal:unquote-atom $raw-cmd)))
     (if (== $cmd show)
       (let $rendered (lang-internal:explore-render $lang $stage $current)
         (LangExploreResultV1 $rendered $session))
       (if (== $cmd term)
         (LangExploreResultV1 $current $session)
         (if (== $cmd steps)
           (let $shown (lang:show-steps $lang $stage $current)
             (LangExploreResultV1 $shown $session))
           (if (== $cmd back)
             (if (== $history ())
               (LangExploreResultV1 (LangExploreAtRootV1) $session)
               (let ($prev $rest) (decons-atom $history)
                 (LangExploreResultV1 $prev (LangExplorerV1 $lang $stage $prev $rest))))
             (if (== $cmd history)
               (let* (($visited (lang-internal:snoc-list (lang-internal:reverse-list $history) $current))
                      ($rendered (lang-internal:explore-render-list $lang $stage $visited)))
                 (LangExploreResultV1 $rendered $session))
               (if (== $cmd admit)
                 (let $report (lang:admit-report $lang)
                   (LangExploreResultV1 $report $session))
                 (if (and (== (get-metatype $cmd) Expression) (not (== $cmd ())))
                   (let ($head $args) (decons-atom $cmd)
                     (if (and (== $head apply) (== (size-atom $args) 1))
                       (let* (($idx (car-atom $args))
                              ($applied (lang:apply $lang $stage $current $idx)))
                         (case $applied
                           (((LangStepOutOfRangeV1 $i $cnt)
                              (LangExploreResultV1 (LangStepOutOfRangeV1 $i $cnt) $session))
                            ((MilUnadmittedV1 $r)
                              (LangExploreResultV1 (MilUnadmittedV1 $r) $session))
                            ((MilErrorV1 $r)
                              (LangExploreResultV1 (MilErrorV1 $r) $session))
                            ((LangDefinitionUnadmittedV1 $w $y)
                              (LangExploreResultV1 (LangDefinitionUnadmittedV1 $w $y) $session))
                            ($next-term
                              (let $hist2 (cons-atom $current $history)
                                (LangExploreResultV1 $next-term
                                  (LangExplorerV1 $lang $stage $next-term $hist2)))))))
                       (if (and (== $head subst) (== (size-atom $args) 2))
                         (let* (($var (car-atom $args))
                                ($args-tail (cdr-atom $args))
                                ($val (car-atom $args-tail))
                                ($next (lang:subst $lang $current $var $val)))
                           (case $next
                             (((LangDefinitionUnadmittedV1 $w $y)
                                (LangExploreResultV1 (LangDefinitionUnadmittedV1 $w $y) $session))
                              ((MilErrorV1 $r)
                                (LangExploreResultV1 (MilErrorV1 $r) $session))
                              ($ok
                                (let $hist2 (cons-atom $current $history)
                                  (LangExploreResultV1 $ok
                                    (LangExplorerV1 $lang $stage $ok $hist2)))))))
                         (if (and (== $head revise) (== (size-atom $args) 1))
                           (let* (($delta (car-atom $args))
                                  ($next-lang (lang:revise $lang $delta)))
                             (case $next-lang
                               (((MilErrorV1 $r) (LangExploreResultV1 (MilErrorV1 $r) $session))
                                ((MilUnadmittedV1 $r) (LangExploreResultV1 (MilUnadmittedV1 $r) $session))
                                ((LangDefinitionUnadmittedV1 $w $y)
                                  (LangExploreResultV1 (LangDefinitionUnadmittedV1 $w $y) $session))
                                ($ok-lang
                                  (let $report (lang:admit-report $ok-lang)
                                    (LangExploreResultV1 $report
                                      (LangExplorerV1 $ok-lang $stage $current $history)))))))
                           (if (== $head query)
                             (if (== (size-atom $args) 1)
                               (let* (($g (car-atom $args))
                                      ($res (lang:query $lang $g)))
                                 (LangExploreResultV1 $res $session))
                               (if (== (size-atom $args) 2)
                                 (let* (($a1 (car-atom $args))
                                        ($r1 (cdr-atom $args))
                                        ($a2 (car-atom $r1))
                                        ($res (lang:query $lang $a1 $a2)))
                                   (LangExploreResultV1 $res $session))
                                 (if (== (size-atom $args) 3)
                                   (let* (($m (car-atom $args))
                                          ($r1 (cdr-atom $args))
                                          ($b (car-atom $r1))
                                          ($r2 (cdr-atom $r1))
                                          ($g (car-atom $r2))
                                          ($res (lang:query $lang $m $b $g)))
                                     (LangExploreResultV1 $res $session))
                                   (LangExploreResultV1 (LangExploreUnknownCmdV1 $cmd) $session))))
                             (if (== $head prove)
                               (if (== (size-atom $args) 1)
                                 (let* (($g (car-atom $args))
                                        ($res (lang:prove $lang $g)))
                                   (LangExploreResultV1 $res $session))
                                 (if (== (size-atom $args) 2)
                                   (let* (($b (car-atom $args))
                                          ($r1 (cdr-atom $args))
                                          ($g (car-atom $r1))
                                          ($res (lang:prove $lang $b $g)))
                                     (LangExploreResultV1 $res $session))
                                   (LangExploreResultV1 (LangExploreUnknownCmdV1 $cmd) $session)))
                               (LangExploreResultV1 (LangExploreUnknownCmdV1 $cmd) $session)))))))
                   (LangExploreResultV1 (LangExploreUnknownCmdV1 $cmd) $session))))))))))

(= (lang:explore-cmd $session $cmd)
   (case $session
     (((LangExplorerV1 $lang $stage $current $history)
        (lang-internal:explore-cmd-eval (LangExplorerV1 $lang $stage $current $history) $cmd))
      ($other (LangExploreResultV1 (LangArgumentErrorV1 LangExplorerV1 $other) $other)))))

(= (lang-internal:explore-script-run $session $cmds $acc)
   (if (== (get-metatype $cmds) Expression)
     (if (== $cmds ())
       (let $rev (lang-internal:reverse-list $acc)
         (LangExploreScriptV1 $rev $session))
       (let* ((($head $tail) (decons-atom $cmds))
              ($step (lang:explore-cmd $session $head)))
         (case $step
           (((LangExploreResultV1 $out $next-session)
              (let $acc2 (cons-atom $out $acc)
                (lang-internal:explore-script-run $next-session $tail $acc2)))
            ($other
              (let* (($acc2 (cons-atom $other $acc))
                     ($rev (lang-internal:reverse-list $acc2)))
                (LangExploreScriptV1 $rev $session)))))))
     (let $rev (lang-internal:reverse-list $acc)
       (LangExploreScriptV1 $rev $session))))

(= (lang:explore-script $session $raw-cmds)
   (let $cmds (lang-internal:unquote-atom $raw-cmds)
     (lang-internal:explore-script-run $session $cmds ())))

(= (lang-internal:lang-repl-handle $lang $maybe-session $source)
   (case (lang-dialect:try-parse $source)
     (((Error $call $reason)
        (let $_ (println! (SourceSubmissionRejectedV1 $reason))
          (lang-internal:lang-repl-loop $lang $maybe-session)))
      (quit $maybe-session)
      ($cmd
        (case $maybe-session
          ((None
             (let $s (lang:explore $lang $cmd)
               (case $s
                 (((LangExplorerV1 $l $st $cur $hist)
                    (let $_ (println! (lang-internal:explore-render $l $st $cur))
                      (lang-internal:lang-repl-loop $l (Some $s))))
                  ($err
                    (let $_ (println! $err)
                      (lang-internal:lang-repl-loop $lang None)))))))
           ((Some $session)
             (if (if (== (get-metatype $cmd) Expression)
                   (if (== (size-atom $cmd) 2) (== (car-atom $cmd) set) False)
                   False)
               (let* (($cmd-tail (cdr-atom $cmd))
                      ($target-arg (car-atom $cmd-tail))
                      ($s (lang:explore $lang $target-arg)))
                 (case $s
                   (((LangExplorerV1 $l $st $cur $hist)
                      (let $_ (println! (lang-internal:explore-render $l $st $cur))
                        (lang-internal:lang-repl-loop $l (Some $s))))
                    ($err
                      (let $_ (println! $err)
                        (lang-internal:lang-repl-loop $lang (Some $session)))))))
               (case (lang:explore-cmd $session $cmd)
                 (((LangExploreResultV1 $out $next)
                    (let $_ (println! $out)
                      (lang-internal:lang-repl-loop $lang (Some $next))))
                  ($other
                    (let $_ (println! $other)
                      (lang-internal:lang-repl-loop $lang (Some $session))))))))))))))

(= (lang-internal:lang-repl-loop $lang $maybe-session)
   (case (langdef:read-submission)
     (((SourceSubmissionV1 $source $end)
        (lang-internal:lang-repl-handle $lang $maybe-session $source))
      (SourceCancelledV1 (lang-internal:lang-repl-loop $lang $maybe-session))
      (SourceEOFV1
        (case $maybe-session
          (((Some $session) $session)
           (None ()))))
      ((SourceInputIncompleteV1 $source) (println! (SourceInputIncompleteV1 $source)))
      ($other (let $_ (println! $other) (lang-internal:lang-repl-loop $lang $maybe-session))))))

(= (lang-internal:portable-repl-loop $lang)
   (case (langdef:read-submission)
     (((SourceSubmissionV1 $source $end)
        (let $_ (println! (lang:eval $lang $source))
          (lang-internal:portable-repl-loop $lang)))
      (SourceCancelledV1 (lang-internal:portable-repl-loop $lang))
      (SourceEOFV1 ())
      ((SourceInputIncompleteV1 $source) (println! (SourceInputIncompleteV1 $source)))
      ($other (let $_ (println! $other) (lang-internal:portable-repl-loop $lang))))))
