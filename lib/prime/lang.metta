; The Prime spelling of lib/lang.metta, maintained separately from
; the HE source, which follows HE's function rule.
(scope:profile lexical-fresh per-call reference)

; First-class language packages. Source syntax, compiled parser plans,
; operational cores and execution/observation ports remain distinct exports.
!(import! &self lib_module)
!(import! &self langdef)
!(import! &self system)
!(import! &self fs)
!(import! &self str)
!(import! &self json)

(: LangComponentsV1 (-> Atom Atom Atom Atom Atom Atom))
; A fault keeps its error payload as data: an Error argument of an
; undeclared constructor would replace the whole fault.
(: CompilerLibrary (-> Atom Atom Atom))
(: LangRuntimeErrorV1 (-> Atom Atom))
(: LangRuntimeErrorV1 (-> Atom Atom Atom))
(: LangPublicationErrorV1 (-> Atom Atom Atom Atom Atom Atom))
(: LangDefinitionV1 (-> Atom Atom))
(: LangDefinitionUnadmittedV1 (-> Atom Atom Atom))
(: SourceSubmissionRejectedV1 (-> Atom Atom))
(: lang:def (-> %Undefined% %Undefined%))
(: lang:module (-> %Undefined% %Undefined%))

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
          (lang:load (str:concat $root "/langdef/lang/Datalog.module"))){$root})
      (CHR
        (let $root (system:runtime-root)
          (lang:load (str:concat $root "/langdef/lang/CHR.module"))){$root})
      ($path
        (if (== (get-metatype $path) Grounded)
          (let $module (module:read-file ModulePortableV1 $path $path)
            (lang:def $module)){$module}
          (LangDefinitionUnadmittedV1 $path UnknownPreset))))))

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
          ($other (LangDefinitionUnadmittedV1 $package (ExecutionProfile $other))))){$observation $other})
      ($other (LangDefinitionUnadmittedV1 $package (RequiredExports $other))))){$other})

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
             ($other (LangDefinitionUnadmittedV1 $package $other)))){$space $other})
        ($other (LangDefinitionUnadmittedV1 $package $other)))){$other}))

(= (lang-internal:metta-compiler $origin $compiler-data)
   (let $space (new-space)
     (let* (($_ (import! $space str)) ($_ (import! $space json)))
       (case (lang-internal:metta-definitions $space $compiler-data)
         ((LangMettaDefinitionsV1
            (lang-internal:metta-libraries $space $origin
              (str:split-whitespace (lang-internal:field $compiler-data "libraries"))))
          ($other (CompilerDefinitions $other))))){$_}))
(= (lang-internal:metta-definitions $space $compiler-data)
   (case (module:portable-field $compiler-data "definitions")
     (((ModuleValueFoundV1 $text)
        (case (module:install-definitions $space $text)
          (((Error $call $reason) (Error $call $reason))
           ($installed LangMettaDefinitionsV1))){$call $reason $installed})
      ($absent LangMettaDefinitionsV1))))
(= (lang-internal:metta-libraries $space $origin $libraries)
   (case $libraries
     ((() (LangMettaCompilerV1 $space))
      ((cons $library $rest)
        (case (fs:try-canonical-from-file $origin $library)
          (((FS:CanonicalPath $path)
             (case (module:install-definitions $space (fs:read-text $path))
               (((Error $call $reason) (CompilerLibrary $library (Error $call $reason)))
                ($installed (lang-internal:metta-libraries $space $origin $rest)))){$call $reason $installed})
           ($other (CompilerLibrary $library $other)))){$path $other}))))

; One call of a metta-v1 compiler's named entry function. It answers exactly
; one (LangReplyV1 value) or (LangSourceErrorV1 message); any other answer,
; including an entry the libraries do not define, is a protocol error.
(= (lang-internal:metta-call (LangMettaCompilerV1 $space) $compiler-data $operation $arguments)
   (let $call (cons-atom (str:string->symbol (lang-internal:field $compiler-data $operation)) $arguments)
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
                    ($other (LangDefinitionUnadmittedV1 $module $other)))){$compiler-kind $compiler-id $other}){$compiler})
             ($other (LangDefinitionUnadmittedV1 $module $other)))){$parser-kind $parser-id $other}){$parser})
      ($other (LangDefinitionUnadmittedV1 $module (CompilerResource $other))))){$other})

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
           ($other (langdef:source-region-text $source 1)))){$depth $other})
      ($other (langdef:source-region-text $source 1)))){$other})

; Incomplete REPL submissions stay buffered; Ctrl+C discards them.
; Commands such as :cancel are recognized only at a fresh prompt.
; The document reader validates a complete submission before execution.
(= (lang:repl) (lang-internal:repl-loop))
(: lang-internal:repl-print (-> Expression %Undefined%))
(= (lang-internal:repl-print $values)
   (if (== (size-atom $values) 0) ()
     (let ($value $rest) (decons-atom $values)
       (let $_ (println! $value) (lang-internal:repl-print $rest)){$_}){$value $rest}))
; The results come unevaluated, so a rejected submission reaches the
; Error branch instead of replacing the call.
(: lang-internal:repl-results (-> Proc %Undefined%))
(= (lang-internal:repl-results $results)
   (case $results
     (((Error $call $reason) (println! (SourceSubmissionRejectedV1 $reason)))
      ($values (lang-internal:repl-print $values)))))
(= (lang-internal:repl-loop)
   (case (langdef:read-submission)
     (((SourceSubmissionV1 $source $end)
        (let $_ (lang-internal:repl-results (module:run-source &self $source))
          (lang-internal:repl-loop)){$_})
      (SourceCancelledV1 (lang-internal:repl-loop))
      (SourceEOFV1 ())
      ((SourceInputIncompleteV1 $source) (println! (SourceInputIncompleteV1 $source)))
      ($other (let $_ (println! $other) (lang-internal:repl-loop)){$_}))){$source})

; Source is last, so a multiline guest body closes the invocation.
; Evaluation returns the declared output fact sets without publication.
(= (lang:eval $language $source)
   (lang:eval $language &self $source))
(= (lang:eval $language $input $source)
   (lang:eval $language $input 1000 $source))
(= (lang:eval $language $input $budget $source)
   (lang-internal:invoke $language $input LangIsolatedV1 $budget $source))

; Publication is explicit. A single output Space also supplies the inputs.
(= (lang:run $language $source)
   (lang:run $language &self $source))
(= (lang:run $language $output $source)
   (lang:run $language $output $output $source))
(= (lang:run $language $input $output $source)
   (lang:run $language $input $output 1000 $source))
(= (lang:run $language $input $output $budget $source)
   (lang-internal:invoke $language $input (LangPublishV1 $output) $budget $source))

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
        ($other (LangRunUnadmittedV1 $other $source)))){$module $parser $compiler $compiler-data $execution $other}
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))
(= (lang-internal:admitted-invoke $components $input $sink $budget $source)
   (if (is-space $input)
     (case $sink
       ((LangIsolatedV1 (lang-internal:captured-invoke $components $input $sink $budget $source))
        ((LangPublishV1 $output)
          (if (is-space $output)
            (lang-internal:captured-invoke $components $input $sink $budget $source)
            (LangArgumentErrorV1 SpaceOutput $output)))
        ($other (LangArgumentErrorV1 OutputPolicy $other)))){$output $other}
     (LangArgumentErrorV1 SpaceInput $input)))
(= (lang-internal:captured-invoke $components $input $sink $budget $source)
   (let $rows (lang-internal:capture-for $components $input)
     (case $source
       (((SourceFile $path)
          (let $text (fs:read-text $path)
            (lang-internal:begin-read $components (SourceTextV1 (SourceFile $path) $text) $sink $rows $budget)){$text})
        ((SourceTextV1 $origin $text)
          (lang-internal:begin-read $components (SourceTextV1 $origin $text) $sink $rows $budget))
        ($text (lang-internal:begin-read $components (SourceTextV1 SourceInlineV1 $text) $sink $rows $budget)))){$text}))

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
             ($other (LangProtocolErrorV1 Reply $other)))){$other}){$object})
      ($other (LangProtocolErrorV1 Reply $other)))){$other})

(= (lang-internal:read
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text)
     $sink
     $rows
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
       (case
         $parsed
         (((SourceParseV1 0 $accepted $values $forest)
             (case (langdef:source-plan-evidence $forest)
               (((SourceParserEvidenceV1 $forest-wire $identity-wire)
                  (LangStepV1 (LangVerifyV1 $language $source $sink $rows $values $forest $forest-wire $identity-wire 1)))
                ($other (lang-internal:diagnostic $source $other)))){$forest-wire $identity-wire $other})
           ((SourceParseV1 2 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $rows (* $work 2) $results $depth $forest)))
           ((SourceParseV1 3 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $rows $work $results (* $depth 2) $forest)))
           ((SourceParseV1 4 $accepted $values $forest)
             (LangStepV1
               (LangReadV1 $language $source $sink $rows $work (* $results 2) $depth $forest)))
           ($other (LangSourceReadV1 $source $other)))){$accepted $values $forest $other}){$source $language $parsed}))

; The package's checker verifies completeness independently of recognition.
; The same boundary handles empty, singleton and ambiguous catalogues.
(= (lang-internal:verify
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $rows $values $forest $forest-wire $identity-wire $rounds)
   (case $compiler
     (((LangMettaCompilerV1 $space)
        (lang-internal:read-selected
          (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
          (SourceTextV1 $origin $text) $sink $rows $values $forest))
      ($native
        (lang-internal:verify-native
          (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
          (SourceTextV1 $origin $text) $sink $rows $values $forest $forest-wire $identity-wire $rounds)))))
(= (lang-internal:verify-native
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $rows $values $forest $forest-wire $identity-wire $rounds)
   (let* (($language (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution)))
          ($source (SourceTextV1 $origin $text))
          ($operation (lang-internal:field $compiler-data "verify"))
          ($request-data (LCons $text (LCons (repr $values) (LCons $forest-wire
            (LCons $identity-wire (LCons (repr $rounds) LNil))))))
          ($reply (lang-internal:reply (langdef:source-compiler-call $compiler $operation $request-data))))
     (case $reply
       (((LangReplyV1 $result)
          (case (lang-internal:json-field $result "status")
            (("verified" (lang-internal:read-selected $language $source $sink $rows $values $forest))
             ("pending" (LangStepV1 (LangVerifyV1 $language $source $sink $rows $values $forest $forest-wire $identity-wire (* $rounds 2))))
             ($other (LangProtocolErrorV1 SourceVerification $other)))){$other})
        ($other (lang-internal:diagnostic $source $other)))){$other}))

(= (lang-internal:read-selected
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     (SourceTextV1 $origin $text) $sink $rows $values $forest)
   (case (lang-internal:selected-request $execution $values)
     (((SourceSelectedV1 $packet)
        (case $compiler
          (((LangMettaCompilerV1 $space)
             (lang-internal:read-metta
               (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
               (SourceTextV1 $origin $text) $sink $rows $packet))
           ($native
        (let* (($source (SourceTextV1 $origin $text))
               ($separator (lang-internal:field $compiler-data "namespaceSeparator"))
               ($operation (lang-internal:field $compiler-data "read"))
               ($request-data (LCons $text (LCons (repr $packet) (LCons $separator LNil))))
               ($reply (lang-internal:reply (langdef:source-compiler-call $compiler $operation $request-data))))
          (case $reply
            (((LangReplyV1 $read)
               (lang-internal:prepare
                 (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
                 $source $sink $rows $forest $read))
             ($other (lang-internal:diagnostic $source $other)))){$read $other}){$source $separator $operation $request-data $reply}))){$space $native})
      ($other (LangSourceReadV1 (SourceTextV1 $origin $text) (SelectedCatalogueV1 $other))))){$other})

; A metta-v1 compiler reads, prepares and observes through its entry
; functions, which answer (LangReplyV1 value) or (LangSourceErrorV1 message).
(= (lang-internal:read-metta
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser (LangMettaCompilerV1 $space) $compiler-data $execution))
     $source $sink $rows $packet)
   (let $compiler (LangMettaCompilerV1 $space)
   (case (lang-internal:metta-call $compiler $compiler-data "read" ($packet))
     (((LangReplyV1 $program)
        (case (lang-internal:metta-call $compiler $compiler-data "inputs" ($program))
          (((LangReplyV1 $names)
             (case (lang-internal:select-inputs $rows $names)
               (((SourceInputFieldsV1 $facts)
                  (case (lang-internal:metta-call $compiler $compiler-data "prepare" ($program $facts))
                    (((LangReplyV1 (MettaPreparedV1 $run $dictionary))
                       (LangStepV1 (LangPortExecutionV1 $owner $source $space $program $dictionary $run $sink $rows)))
                     ($other (lang-internal:diagnostic $source $other)))){$run $dictionary $other})
                ($other (lang-internal:diagnostic $source $other)))){$facts $other})
           ($other (lang-internal:diagnostic $source $other)))){$names $other})
      ($other (lang-internal:diagnostic $source $other)))){$other}))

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
           ($other $other))){$packet $other}))))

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
           ($other (LangSourceErrorV1 (InputCaptureV1 $other))))){$view $other})
      ($other (lang-internal:capture-inputs $input)))){$other})

; A native pin captures the whole logical input view without decoding it.
; Unsupported Space realizations preserve the existing copied-snapshot path.
(= (lang-internal:capture-inputs $input)
   (case (langdef:capture-input-view $input)
     (((SourceInputViewV1 $view) (SourceInputViewV1 $view))
      (SourceInputCopyV1
        (SourceInputRowsV1 (lang-internal:freeze-inputs (collapse (get-atoms $input)))))
      ($other (LangSourceErrorV1 (InputCaptureV1 $other))))))
(= (lang-internal:select-inputs $captured $names)
   (case $captured
     (((SourceInputRowsV1 $rows)
        (lang-internal:input-rows $rows (str:set $names)))
      ((SourceInputViewV1 $view)
        (case (langdef:input-view-occurrences $view $names)
          (((Error $call $reason) (LangSourceErrorV1 (InputCaptureV1 $reason)))
           ($rows (lang-internal:input-rows (lang-internal:freeze-inputs $rows) (str:set $names))))){$call $reason $rows})
      ((SourceOccurrenceViewV1 $view)
        (case (langdef:occurrence-select $view $names)
          (((SourceOccurrencesV1 $records) (SourceInputFieldsV1 $records))
           ((Error $call $reason) (LangSourceErrorV1 (InputCaptureV1 $reason)))
           ($other (LangSourceErrorV1 (InputCaptureV1 $other))))){$records $call $reason $other})
      ($other (LangSourceErrorV1 (InputCaptureV1 $other))))){$rows $view $other})

; Freeze only the primitive row input port, before placing a snapshot in a
; resumable cursor. Logical variables never become variables of that cursor.
; Unsupported fields are retained as errors keyed by their relation; unrelated
; rows are ignored once the package declares its input heads.
(= (lang-internal:freeze-values $values)
   (case $values
     ((() (SourceInputFieldsV1 ""))
      ((cons $head $tail)
        (if (or (langdef:host-value? "string" $head) (langdef:host-value? "number" $head))
          (let $text (if (langdef:host-value? "string" $head)
                        (str:concat "\"" (str:concat (str:escape metta $head) "\""))
                        (str:number->string $head))
            (case (lang-internal:freeze-values $tail)
              (((SourceInputFieldsV1 $rest) (SourceInputFieldsV1 (str:concat " " (str:concat $text $rest))))
               ($other $other))){$rest $other}){$text}
          (SourceInputFieldsErrorV1 (get-metatype $head))))
      ($other (SourceInputFieldsErrorV1 ImproperRow)))){$other})
(= (lang-internal:freeze-row $row)
   (case (get-metatype $row)
     ((Expression
        (if (== $row ()) SourceUnrelatedRowV1
          (let ($head $tail) (decons-atom $row)
            (if (== (get-metatype $head) Symbol)
              (let $name (str:symbol->string $head)
                (case (lang-internal:freeze-values $tail)
                  (((SourceInputFieldsV1 $text)
                     (SourceCapturedInputV1 $name (str:concat "(" (str:concat $name (str:concat $text ")\n")))))
                   ($other (SourceCapturedInputErrorV1 $name $other)))){$text $other}){$name}
              SourceUnrelatedRowV1)){$head $tail}))
      (Symbol
        (let $name (str:symbol->string $row)
          (SourceCapturedInputV1 $name (str:concat $name "\n"))){$name})
      ($other SourceUnrelatedRowV1))){$other})
(= (lang-internal:freeze-inputs $rows)
   (case $rows
     ((() ())
      ((cons $head $tail)
        (cons-atom (lang-internal:freeze-row $head) (lang-internal:freeze-inputs $tail))))))
(= (lang-internal:input-row $row $heads)
   (case $row
     (((SourceCapturedInputV1 $name $text)
        (SourceInputFieldsV1 (if (str:is-set-member $heads $name) $text "")))
      ((SourceCapturedInputErrorV1 $name $why)
        (if (str:is-set-member $heads $name)
          (LangSourceErrorV1 (NonPrimitiveInputV1 $name $why)) (SourceInputFieldsV1 "")))
      ($other (SourceInputFieldsV1 "")))){$name})
(= (lang-internal:input-rows $rows $heads)
   (case $rows
     ((() (SourceInputFieldsV1 ""))
      ((cons $head $tail)
        (case (lang-internal:input-row $head $heads)
          (((SourceInputFieldsV1 $first)
             (case (lang-internal:input-rows $tail $heads)
               (((SourceInputFieldsV1 $rest) (SourceInputFieldsV1 (str:concat $first $rest)))
                ($other $other))){$rest $other})
           ($other $other))){$first $other}))))

(= (lang-internal:prepare
     (LangInvocationV1 $owner (LangComponentsV1 $module $parser $compiler $compiler-data $execution))
     $source
     $sink
     $rows
     $forest
     $read)
   (let*
     (($separator (lang-internal:field $compiler-data "namespaceSeparator"))
       ($wire (lang-internal:json-field $read "program"))
       ($input-names (lang-internal:json-array (lang-internal:json-field $read "inputs")))
       ($operation (lang-internal:field $compiler-data "prepare")))
     (case
       (lang-internal:select-inputs $rows $input-names)
       (((SourceInputFieldsV1 $facts)
           (let
             $response
             (let
               $request-data
               (LCons $wire (LCons $facts (LCons $separator (LCons "lang:compiled" LNil))))
               (langdef:source-compiler-call $compiler $operation $request-data)){$request-data}
             (case
               (lang-internal:reply $response)
               (((LangReplyV1 $prepared)
                   (case (lang-internal:json-field $prepared "status")
                     (("unadmitted"
                        (LangRunUnadmittedV1 $owner
                          (SourceObligationV1 $source (lang-internal:json-field $prepared "reason"))))
                      ($status
                        (case (lang-internal:field $execution "profile")
                          (("prepared-port-v1"
                             (lang-internal:start-port $owner $source $sink $wire $prepared $rows))
                           ($profile
                             (lang-internal:start
                               $owner
                               $source
                               $sink
                               $forest
                               $wire
                               $prepared)))){$profile}))){$status})
                 ($other (lang-internal:diagnostic $source $other)))){$prepared $other}){$response})
         ($other (lang-internal:diagnostic $source $other)))){$other}))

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
             ($other (LangRuntimeErrorV1 Begin $other)))){$state $other}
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
             ($other (LangRuntimeErrorV1 Begin $other)))){$machine $other}
          (LangRuntimeErrorV1 Install)))))))

; A pending value owns a shared cursor: aliases resume its latest state.
; An already completed cursor returns its result without republishing it.
; Execution keeps the bound language handle; its component data is read at
; preparation and observation boundaries, rather than copied at every tick.
(= (lang:resume $pending $budget)
   (if (langdef:natural-budget? $budget)
     (case $pending
       (((LangPendingV1 $cursor) (lang-internal:work $cursor $budget))
        ($other (LangArgumentErrorV1 Continuation $other)))){$cursor $other}
     (LangArgumentErrorV1 NaturalWorkAllowance $budget)))

(= (lang-internal:set-cursor $cursor $next)
   (langdef:replace-source-cursor $cursor (LangCursorStateV1 $next)))

(= (lang-internal:work $cursor $budget)
   (let
     $stored
     (langdef:source-cursor-state $cursor)
     (case
       $stored
       (((LangCursorStateV1 $state)
           (case
             $state
             (((LangFailedV1 $retained-state $failure) $failure)
               ((LangDoneV1 $outputs) (LangCompleteV1 $outputs))
               ((LangPublicationV1 $output () $outputs)
                 (let
                   $_
                   (lang-internal:set-cursor $cursor (LangDoneV1 $outputs))
                   (LangCompleteV1 $outputs)){$_})
               ((LangAdditionsV1 $output $mode () $outputs)
                 (let
                   $_
                   (lang-internal:set-cursor $cursor (LangDoneV1 $outputs))
                   (LangCompleteV1 $outputs)){$_})
               ($other
                 (if
                   (== $budget 0)
                   (LangPendingV1 $cursor)
                   (case
                     (lang-internal:unit $state)
                     (((LangStepV1 $next)
                         (let
                           $_
                           (lang-internal:set-cursor $cursor $next)
                           (lang-internal:work $cursor (- $budget 1))){$_})
                       ($failure
                         (let
                           $_
                           (lang-internal:set-cursor $cursor (LangFailedV1 $state $failure))
                           $failure){$_}))){$next $failure})))){$retained-state $failure $outputs $output $mode $other})
         ($other (LangArgumentErrorV1 ContinuationCursor $other)))){$other}))

(= (lang-internal:unit $state)
   (case
     $state
     (((LangReadV1 $language $source $sink $rows $work $results $depth $forest)
         (lang-internal:read $language $source $sink $rows $work $results $depth))
       ((LangVerifyV1 $language $source $sink $rows $values $forest $forest-wire $identity-wire $rounds)
         (lang-internal:verify $language $source $sink $rows $values $forest $forest-wire $identity-wire $rounds))
       ((LangExecutionV1 $language $source $forest $program $wire $dictionary $machine $sink)
         (let
           $answers
           (collapse (evalc (gslt:snapshot:advance $machine 1 100) $program))
           (case
             $answers
             ((($next)
                 (lang-internal:after-tick
                   $language
                   $source
                   $forest
                   $program
                   $wire
                   $dictionary
                   $next
                   $sink))
               ($other (LangRuntimeErrorV1 Step $other)))){$next $other}){$answers})
       ((LangPublicationV1 $output (cons $head $tail) $outputs)
         (lang-internal:publish-unit $output $head $tail $outputs))
       ((LangPortExecutionV1 $language $source $program $wire $dictionary $machine $sink $capture)
         (lang-internal:port-unit $language $source $program $wire $dictionary $machine $sink $capture))
       ((LangTransformV1 $output $capture $mode $consume $additions $outputs)
         (lang-internal:transform-unit $output $capture $mode $consume $additions $outputs))
       ((LangAdditionsV1 $output $mode (cons $head $tail) $outputs)
         (lang-internal:addition-unit $output $mode $head $tail $outputs))
       ($other (LangRuntimeErrorV1 State $other)))){$language $source $sink $rows $forest $program $wire $dictionary $machine $output $head $tail $outputs $capture $mode $other})

; One port unit either advances a pending run once or observes its outcome.
(= (lang-internal:port-unit $language $source $program $wire $dictionary $machine $sink $capture)
   (case (collapse (evalc (lang:compiled:outcome $machine) $program))
     (((LangPortPendingV1)
        (case (collapse (evalc (lang:compiled:advance $machine) $program))
          ((($next) (LangStepV1 (LangPortExecutionV1 $language $source $program $wire $dictionary $next $sink $capture)))
           ($other (LangRuntimeErrorV1 Step $other)))){$next $other})
      (((LangPortDoneV1 $data))
        (lang-internal:port-observe (lang-internal:components $language) $wire $dictionary $data $sink $capture))
      ($other (LangRuntimeErrorV1 Outcome $other)))){$other})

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
           ($other $other))){$reason $values $consume $additions $other})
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
           ($other $other))){$values $other})
      ("failed" LangGuestFailureV1)
      ("fault" (LangGuestFaultV1 (lang-internal:json-field $observed "reason")))
      ($other (LangProtocolErrorV1 Status $other)))){$other})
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
        ($other (LangProtocolErrorV1 Publication $other)))){$additions}))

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
           ($other (LangPublicationRefusedV1 $other)))){$count $reason $other})
      ($other (LangPublicationRefusedV1 (OccurrenceCaptureV1 $other))))){$other})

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
           ($other $other))){$values $other})
      ($other (LangProtocolErrorV1 HostAtom $other)))){$other})
(= (lang-internal:host-atoms $items)
   (case $items
     ((() (LangValuesV1 ()))
      ((cons $head $tail)
        (case ((lang-internal:host-atom $head) (lang-internal:host-atoms $tail))
          ((((LangValueV1 $value) (LangValuesV1 $rest)) (LangValuesV1 (cons-atom $value $rest)))
           ($other (LangProtocolErrorV1 HostAtoms $other)))){$value $rest $other})
      ($other (LangProtocolErrorV1 HostAtoms $other)))){$other})
(= (lang-internal:after-tick $language $source $forest $program $wire $dictionary $machine $sink)
   (case $machine
     (((SnapshotClosure $status $round $plan $standard $request $metadata $relation $static $facts $keys $history $runner)
        (case $status
          ((SnapshotComplete (lang-internal:observe (lang-internal:components $language) $wire $dictionary $facts $sink))
           (SnapshotPending (LangStepV1 (LangExecutionV1 $language $source $forest $program $wire $dictionary $machine $sink)))
           ($other (LangRuntimeErrorV1 Status $other)))){$other})
      ($other (LangRuntimeErrorV1 State $machine)))){$other})

(= (lang-internal:observe
     (LangComponentsV1 $module $parser $compiler $compiler-data $execution)
     $wire
     $dictionary
     $facts
     $sink)
   (let*
     (($separator (lang-internal:field $compiler-data "namespaceSeparator"))
       ($fact-text (repr $facts))
       ($operation (lang-internal:field $compiler-data "observe"))
       ($response
         (let
           $request-data
           (LCons $wire (LCons $dictionary (LCons $fact-text (LCons $separator LNil))))
           (langdef:source-compiler-call $compiler $operation $request-data)){$request-data}))
     (case
       (lang-internal:reply $response)
       (((LangReplyV1 $observed)
           (case
             (lang-internal:outputs
               (lang-internal:json-array (lang-internal:json-field $observed "facts")))
             (((LangOutputsV1 $outputs) (lang-internal:finish $sink $outputs))
               ($other $other))){$outputs $other})
         ($other $other))){$other}))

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
   (case $values
     ((() (LangValuesV1 ()))
      ((cons $head $tail)
        (case ((lang-internal:value $head) (lang-internal:values $tail))
          ((((LangValueV1 $value) (LangValuesV1 $rest)) (LangValuesV1 (cons-atom $value $rest)))
           ($other (LangProtocolErrorV1 Values $other)))){$value $rest $other})
      ($other (LangProtocolErrorV1 Values $other)))){$other})
(= (lang-internal:output $record)
   (let $name (lang-internal:json-field $record "relation")
     (if (langdef:host-value? "string" $name)
       (case (lang-internal:values (lang-internal:json-array (lang-internal:json-field $record "values")))
         (((LangValuesV1 $values) (LangValueV1 (cons-atom (str:string->symbol $name) $values)))
          ($other $other))){$values $other}
       (LangProtocolErrorV1 Relation $record))))
(= (lang-internal:outputs $outputs)
   (case $outputs
     ((() (LangOutputsV1 ()))
      ((cons $head $tail)
        (case ((lang-internal:output $head) (lang-internal:outputs $tail))
          ((((LangValueV1 $value) (LangOutputsV1 $rest)) (LangOutputsV1 (cons-atom $value $rest)))
           ($other (LangProtocolErrorV1 Outputs $other)))){$value $rest $other})
      ($other (LangProtocolErrorV1 Outputs $other)))){$other})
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

(= (lang-internal:begin-read $language $source $sink $rows $budget)
 (let $cursor (langdef:source-cursor (LangCursorStateV1
       (LangReadV1 $language $source $sink $rows 4000000 65536 4096 NoSourceForestV1)))
   (lang-internal:work $cursor $budget)))

(= (lang-internal:diagnostic $source $error)
   (case $error
     (((LangSourceErrorV1 $message) (LangSourceErrorV1 (SourceDiagnosticV1 $source $message)))
      ($other $other))))
