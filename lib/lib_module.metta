!(import! &self langdef)

; A named package in a space is data. Positions belong to each ordered
; declaration field; the space's physical enumeration does not order it.
(: __cetta_lib_module_populate_v1 (-> Atom Atom Atom))
(: __cetta_lib_module_from_space_v1 (-> Atom Atom Atom))
(: module:populate (-> %Undefined% %Undefined% Atom))
(: module:from-space (-> %Undefined% Atom Atom))
(: module:declarations (-> Atom Atom))
(: __cetta_lib_module_declarations_v1 (-> Atom Atom))
(= (module:declarations $presentation)
   (function (chain (eval (__cetta_lib_module_declarations_v1 $presentation)) $result (return $result))))
(= (module:populate $space $module)
   (function (chain (eval (__cetta_lib_module_populate_v1 $space $module)) $result (return $result))))
(= (module:from-space $space $name)
   (function (chain (eval (__cetta_lib_module_from_space_v1 $space $name)) $result (return $result))))

; Resolve file dependencies against captured bytes and retain their origins.
; Export indirection is explicit: {dependency: URI, export: NAME}.
(: __cetta_lib_module_close_package_v1 (-> Atom Atom))
(: __cetta_lib_module_package_export_v1 (-> Atom Atom Atom))
(: module:close-package (-> Atom Atom))
(: module:close-package (-> %Undefined% Atom Atom))
(: __cetta_lib_module_link_space_v1 (-> Atom Atom Atom))
(= (module:close-package $space $name)
   (function (chain (eval (__cetta_lib_module_link_space_v1 $space $name)) $closed (return $closed))))
(: module:package-export (-> Atom String Atom))
(= (module:close-package $module)
   (function (chain (eval (__cetta_lib_module_close_package_v1 $module))
     $result (return $result))))
(= (module:package-export $package $name)
   (function (chain (eval (__cetta_lib_module_package_export_v1 $package $name))
     $result (return $result))))

; Compile a declaration block together, retaining forward and mutual calls.
; This boundary accepts definitions only; it never executes source directives.
(: __cetta_lib_module_install_definitions_v1 (-> SpaceType String Atom))
(: module:install-definitions (-> %Undefined% %Undefined% Atom))
(= (module:install-definitions $space $source)
   (function (chain (eval (__cetta_lib_module_install_definitions_v1 $space $source))
     $result (return $result))))

; Explicit host-source execution for interactive clients. Guest-language
; source enters its own parser and is never passed to this operation.
(: __cetta_lib_module_run_source_v1 (-> SpaceType String Atom))
(: module:run-source (-> %Undefined% %Undefined% Atom))
(= (module:run-source $space $source)
   (function (chain (eval (__cetta_lib_module_run_source_v1 $space $source))
     $result (return $result))))

(: module:assemble (-> Atom Atom Atom Atom Atom Atom Atom))
(: __cetta_lib_module_assemble_v1 (-> Atom Atom Atom Atom Atom Atom Atom))
(: module:inspect (-> Atom Atom))
(: module:try-interpret (-> Atom Atom Atom Atom))
(: __cetta_lib_module_interpret_v1 (-> Atom Atom Atom Atom))
(: module:core (-> Atom Atom Atom))
(: __cetta_lib_module_core_v1 (-> Atom Atom Atom))
(: module:rewrite-rules (-> Atom Atom Atom))
(: __cetta_lib_module_rewrite_rules_v1 (-> Atom Atom Atom))
(: module:attach-layer (-> Atom Atom Atom Atom Atom Atom))
(: __cetta_lib_module_attach_layer_v1 (-> Atom Atom Atom Atom Atom Atom))
(: module:join-layers (-> Atom Atom Atom))
(: __cetta_lib_module_join_layers_v1 (-> Atom Atom Atom))
(: module:join-layers-over (-> Atom Atom Atom Atom))
(: __cetta_lib_module_join_layers_over_v1 (-> Atom Atom Atom Atom))
(: module:base-core (-> Atom Atom))
(: __cetta_lib_module_base_core_v1 (-> Atom Atom))
(: module:layer-fields (-> Atom Atom Atom))
(: __cetta_lib_module_layer_fields_v1 (-> Atom Atom Atom))
(: module:language (-> Atom Atom Atom Atom Atom))
(: __cetta_lib_module_language_v1 (-> Atom Atom Atom Atom Atom))
(: module:language-core (-> Atom Atom))
(: __cetta_lib_module_language_core_v1 (-> Atom Atom))
(: module:language-syntax (-> Atom Atom))
(: __cetta_lib_module_language_syntax_v1 (-> Atom Atom))

(= (module:assemble $module $theory $arguments $catalog $policy $instance)
   (function
     (chain (eval (__cetta_lib_module_assemble_v1 $module $theory $arguments $catalog $policy $instance))
       $presentation (return $presentation))))

(: module:document-from-ast (-> Atom Atom Atom))
(: module:finish-read (-> Atom Atom Atom))

(= (module:document-from-ast $source $ast)
   (function
     (chain (eval (__cetta_lib_module_document_v1 $source $ast))
       $value (return $value))))

(= (module:finish-read $source $result)
   (function
     (chain (eval (__cetta_lib_module_finish_v1 $source $result))
       $value (return $value))))

(= (module:read-text $reader $source $text)
   (case $reader
     ((ModulePortableV1 (__cetta_lib_module_read_portable_v1 $source text $text))
      ($other (let $result (langdef:parser-parse-text $other $text)
        (module:finish-read $source $result))))))

(= (module:read-file $reader $source $path)
   (case $reader
     ((ModulePortableV1 (__cetta_lib_module_read_portable_v1 $source file $path))
      ($other (let $result (langdef:parser-parse-file $other $path)
        (module:finish-read $source $result))))))

(= (module:inspect $value) $value)

; Serialization is explicit; ordinary inspection performs no text work.
(: module:write-text (-> Atom Atom Atom))
(: __cetta_lib_module_write_portable_v1 (-> Atom Atom))
(= (module:write-text ModulePortableV1 $value)
   (function
     (chain (eval (__cetta_lib_module_write_portable_v1 $value)) $text (return $text))))

(= (module:try-interpret $required $supplied $method)
   (function
     (chain (eval (__cetta_lib_module_interpret_v1 $required $supplied $method))
       $result (return $result))))

(= (module:core $presentation $name)
   (function
     (chain (eval (__cetta_lib_module_core_v1 $presentation $name))
       $value (return $value))))

; Export core rules with their declaration origins. A consumer selects its
; own search strategy, knowledge base and evidence interpretation.
(= (module:rewrite-rules $presentation $name)
   (function
     (chain (eval (__cetta_lib_module_rewrite_rules_v1 $presentation $name))
       $value (return $value))))

; A raw declaration layer is authored by its own law-free LanguageDef.
; Attachment admits the field terms once and leaves the base core unchanged.
; Layer keys are portable origins, not parser-cache or handle identities.
(= (module:attach-layer $base $key $schema $category $fields)
   (function
     (chain (eval (__cetta_lib_module_attach_layer_v1 $base $key $schema $category $fields))
       $value (return $value))))

(= (module:join-layers $left $right)
   (function
     (chain (eval (__cetta_lib_module_join_layers_v1 $left $right))
       $value (return $value))))

; Raw fields refer to their own schema, so they can accompany an explicitly
; assembled target core unchanged. This does not assemble or license that core.
(= (module:join-layers-over $target $left $right)
   (function
     (chain (eval (__cetta_lib_module_join_layers_over_v1 $target $left $right))
       $value (return $value))))

; Observation only: these operations neither admit terms nor compile parsers.
(= (module:base-core $value)
   (function
     (chain (eval (__cetta_lib_module_base_core_v1 $value)) $core (return $core))))

(= (module:layer-fields $value $key)
   (function
     (chain (eval (__cetta_lib_module_layer_fields_v1 $value $key)) $fields (return $fields))))

(= (module:language $presentation $name $start $policy)
   (function
     (chain (eval (__cetta_lib_module_language_v1 $presentation $name $start $policy))
       $value (return $value))))

(= (module:language-core $language)
   (function
     (chain (eval (__cetta_lib_module_language_core_v1 $language)) $value (return $value))))

(= (module:language-syntax $language)
   (function
     (chain (eval (__cetta_lib_module_language_syntax_v1 $language)) $value (return $value))))
; Read-only observations of portable module export data.
(: __cetta_lib_module_portable_export_v1 (-> Atom Atom Atom))
(: __cetta_lib_module_portable_field_v1 (-> Atom Atom Atom))
(: module:portable-export (-> Atom String Atom))
(: module:portable-field (-> Atom String Atom))
(= (module:portable-export $module $name)
   (function (chain (eval (__cetta_lib_module_portable_export_v1 $module $name))
     $value (return $value))))
(= (module:portable-field $record $name)
   (function (chain (eval (__cetta_lib_module_portable_field_v1 $record $name))
     $value (return $value))))
