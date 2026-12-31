; A closure of imports is read and resolved by the usual file reader.
; Start the second compilation from the authored declaration value.
!(import! &self "declarations.metta")
!(import! &self fs)
!(import! &self system)
!(import! &self str)

(= (linked:show $kind $path $key)
   (system:write stdout (format-args "{} {} {}\n" ($kind $path $key))))

(= (linked:compare $library $path $selection $key $expect)
   (let* (($program (gslt:read-projection $path $selection $library $selection))
          ($reference (observed:from-value $path $selection $library)))
     (linked:check $library $selection $path $key $expect $program $reference)))

(= (linked:check $library $selection $path $key $expect $program $reference)
   (case $program
       (((Declared $n $k $text)
         (if (and (not (== $expect declined)) (observed:compare $path $selection $library $program $reference))
             (linked:show shared $path $key)
             (linked:show mismatch $path $key)))
        ($_extra (case $reference
                   (((Compiled $_n $_k $_text) (linked:show (if (== $expect shared) lost general) $path $key))
                    ((gslt:invalid "an import of a module file that is not available" $_name)
                     (linked:show (if (== $expect shared) lost unresolved) $path $key))
                    ($_ (linked:show (if (== $expect shared) lost declined) $path $key))))))))

(= (linked:select (linked:source $parser $library $text $prepared) $path $entry)
   (let* (($result (case $prepared
             (((observed:ready $_ $_2 $_3 (catalog $root $files $dirs))
               (gslt:project-module-text $parser $text (gslt:catalog $entry $root $files $dirs)))
              ($_4 none))))
          ($program (case $result (((gslt:module-read declared $p) $p) ($_5 none)))))
     (linked:check $library $entry $path $entry any $program (observed:select $prepared $entry))))

(= (linked:theories $source $path LNil) done)
(= (linked:theories $source $path (LCons $decl $more))
   (let* (($plain (if (== (gslt:label $decl) "MClosed") True (== (gslt:items (gslt:child $decl 1)) LNil)))
          ($name (gslt:token (gslt:child $decl 0)))
          ($_ (if $plain (linked:select $source $path $name) parameterized)))
     (linked:theories $source $path $more)))

(= (linked:selection $library $path $tree $source)
   (case (gslt:module-entries $tree)
     (((Ok $choice $_families)
       (if (== (gslt:label $choice) "MEntry")
           (if (== $source none)
               (if (== (gslt:items (gslt:child $choice 1)) LNil) skipped (linked:compare $library $path "" "" any))
               (linked:select $source $path ""))
           skipped))
      ($_other skipped))))

(= (linked:file $parser $library $path)
   (let $text (fs:read-text $path)
     (linked:tree $parser $library $path $text (gslt:parse-module-text $parser $text))))
(= (linked:tree $parser $library $path $text $result)
   (case $result
     (((gslt:module-read cesta (LangDef:AuthoredParseAccepted $_l $_g $_h ($tree)))
       (if (== (gslt:label $tree) "MFile")
           (let* (($imported (not (== (gslt:items (gslt:child $tree 0)) LNil)))
                  ($source (if $imported (linked:source $parser $library $text
                              (observed:prepare $parser $library $path (gslt:decode-document $tree))) none))
                  ($_checked (if $imported (linked:theories $source $path (gslt:items (gslt:child $tree 2))) skipped)))
             (linked:selection $library $path $tree $source))
           skipped))
      ((gslt:module-read authored $_general) skipped)
      ($_other (linked:show syntax $path "")))))

; Ask for nested selections explicitly, including ones different from
; the page's ordinary entry. A fallback cannot satisfy a positive row.
(= (linked:applications $library)
   (map-atom
     (("examples/oslf/Consensus.module" ("Tests" ("Q.Family" ("Q.Membership"))) "Tests(Q.Family(Q.Membership()))" shared)
      ("examples/oslf/Consensus.module" ("Q.Family" "Q.Membership") "Q.Family(Q.Membership)" shared)
      ("examples/oslf/Quorums.module" ("Family" "Membership") "Family(Membership)" shared)
      ("examples/oslf/Voting.module" ("Voting" ("Four")) "Voting(Four())" shared)
      ("tests/tcalc/modules/gslt/GenericInstance.module" ("Processes" ("Built" "Names")) "Processes(Built(Names))" shared)
      ("tests/oslf/Selectors.module" ("Use" "Stated") "Use(Stated)" shared)
      ("tests/gslt/Interfaces.module" ("ReadFact" "Independent") "ReadFact(Independent)" shared)
      ("tests/gslt/Interfaces.module" ("ReadFact" "Changed") "ReadFact(Changed)" declined)
      ("tests/gslt/Interfaces.module" ("Run" "Protected") "Run(Protected)" shared)
      ("tests/gslt/Interfaces.module" ("Use" "Specialized") "Use(Specialized)" declined)
      ("tests/gslt/Interfaces.module" ("Check" "LawU") "Check(LawU)" declined)
      ("tests/oslf/Selectors.module" ("Use" "Facts") "Use(Facts)" declined)
      ("examples/oslf/Consensus.module" ("Tests" ("Q.Family")) "Tests(Q.Family())" declined)
      ("examples/oslf/Consensus.module" ("Tests" ("Q.Family" "Missing")) "Tests(Q.Family(Missing))" declined)
      ("examples/oslf/Voting.module" ("Voting" "Four" "Four") "Voting(Four,Four)" declined))
     $case (let ($path $entry $label $expected) $case
             (linked:compare $library $path $entry $label $expected))))

(= (linked:run $parser $args $reversed)
   (if (== $args ()) (linked:applications (gslt:reverse $reversed))
       (let ($first $tail) (decons-atom $args)
         (if (== (str:concat $first "") "--library")
             (let ($dir $more) (decons-atom $tail)
               (linked:run $parser $more (LCons (str:concat $dir "") $reversed)))
             (let $library (gslt:reverse $reversed)
               (map-atom $args $arg (linked:file $parser $library (str:concat $arg ""))))))))

!(let* (((gslt:parser $parser) (gslt:module-parser))
        ($_results (linked:run $parser (system:args) LNil))
        ($_close (langdef:close-authored-parser $parser)))
   (system:exit 0))
!(system:exit 2)
