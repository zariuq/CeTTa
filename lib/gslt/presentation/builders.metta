; The finite module builder language has a separate checked reader. Its
; products, substitutions, joins and replacements are declaration builders.
; Once assembled, their terms and laws take the portable declaration path.
; Try this grammar only on a syntactic miss, never on a failed formation
; judgment of the selected theory.
(= (builder:read $path $selector $library $miss)
   (let* (($reader (langdef:load-baked-parser "module-core-reader"))
          ($module (module:read-file $reader $path $path))
          ($result (case $module
            (((ModuleValueV1 $ns $n $imports $defs $entries $others $sites)
              (case (builder:imports $reader $library $path $imports LNil)
                (((Ok $seen) (builder:select $path $module $selector (builder:catalog $seen)))
                 ($issue $issue))))
             ($other $miss))))
          ($_ (langdef:close-parser $reader)))
     $result))

; Catalogs are keyed by import spelling. Remember the resolved path as
; well, so two relative imports cannot silently select different origins.
(= (builder:location (ModuleImportAsV1 $location $_)) $location)
(= (builder:location (ModuleImportFromV1 $_ $location)) $location)
(= (builder:catalog LNil) LNil)
(= (builder:catalog (LCons (Source $name $path $module) $rest))
   (LCons (ModuleCatalogEntryV1 $name $module) (builder:catalog $rest)))
(= (builder:lookup $key LNil) none)
(= (builder:lookup $key (LCons (Source $name $path $_) $rest))
   (if (== $name $key) (some $path) (builder:lookup $key $rest)))
(= (builder:resolve $library $owner $name)
   (case (gslt:import-path $library $owner $name)
     ((none (gslt:import-path $library $owner (str:concat $name ".module")))
      ($resolved $resolved))))
(= (builder:imports $reader $library $owner LNil $seen) (Ok $seen))
(= (builder:imports $reader $library $owner (LCons $item $rest) $seen)
   (let $name (builder:location $item)
     (case (builder:resolve $library $owner $name)
       ((none (gslt:bad "an import of a module file that is not available" $name))
        ((some $path)
         (case (builder:include $reader $library $name $path $seen)
           (((Ok $next) (builder:imports $reader $library $owner $rest $next))
            ($bad $bad))))))))
(= (builder:dependency $reader $library $path)
   (module:read-file $reader $path $path))
(= (builder:include $reader $library $name $path $seen)
   (case (builder:lookup $name $seen)
     (((some $known) (if (== $path $known) (Ok $seen)
                         (gslt:bad "two different modules have the same catalog key" $name)))
      (none
       (let $value (builder:dependency $reader $library $path)
         (case $value
           (((ModuleValueV1 $_ $_1 $imports $_2 $_3 $_4 $_5)
             (builder:imports $reader $library $path $imports (LCons (Source $name $path $value) $seen)))
            ((Pending $why) (Pending $why))
            ($other (gslt:bad "an imported module has no declaration reading" $name)))))))))

(= (builder:arguments LNil) LNil)
(= (builder:arguments (LCons (eapply $path $args) $rest))
   (LCons (ModuleApplyV1 (gslt:path-text $path) (builder:arguments $args)) (builder:arguments $rest)))
(= (builder:entry $selector $defs $entries)
   (if (gslt:same $selector "")
       (case $entries
         (((LCons $single LNil) (Ok $single))
          (LNil (case $defs
            (((LCons (ModuleTheoryV1 $label $_ $_1) LNil) (Ok (ModuleApplyV1 $label LNil)))
             ($many (gslt:bad "a module with several theories and no entry: name the theory to read" $defs)))))
          ($many (gslt:bad "the module has multiple entries" $many))))
       (case (gslt:entry-of (gmodule LNil "" LNil noentry) $selector)
         (((gentry $path $args) (Ok (ModuleApplyV1 (gslt:path-text $path) (builder:arguments $args))))
          ($bad $bad)))))

; The assembler takes a theory name. Bind the entire entry expression to
; one name outside the identifier alphabet. This also handles a default
; that is itself a composition or a nested application.
(= (builder:select $path (ModuleValueV1 $ns $n $imports $defs $entries $others $sites) $selector $catalog)
   (case (builder:entry $selector $defs $entries)
     (((Ok $body)
       (let* (($entry (ModuleTheoryV1 ":entry" LNil $body))
              ($source (ModuleValueV1 $ns $n $imports (LCons $entry $defs) $entries $others $sites))
              ($name (case $body (((ModuleApplyV1 $label $_) $label) ($compound $n))))
              ($result (module:assemble $source ":entry" LNil $catalog OriginViewV1 $path)))
         (case $result
           (((ModulePresentationV1 $_1 $_2 $_3 $_4 $_5) (builder:core $path (module:core $result $name)))
            ($issue (builder:issue $path $issue))))))
      ($bad $bad))))
(= (builder:core $path $package)
   (case $package
     (((GSLTLanguageDefWireV1 $name $types $terms $equations $rewrites)
       (portable:blocks $name $types $terms $equations $rewrites))
      ((LanguageDefV2 $name $types $terms $equations $rewrites)
       (portable:blocks $name $types $terms $equations $rewrites))
      ($issue (builder:issue $path $issue)))))
(= (builder:issue $path $issue)
   (case $issue
     (((ModuleRefusedV1 $code $site $reason)
       (if (or (== $code incomplete) (str:starts-with (repr $code) "unresolved-"))
           (gslt:no-reading $path)
           (gslt:bad $reason ($path $code $site))))
      ($other (gslt:no-reading $path)))))
