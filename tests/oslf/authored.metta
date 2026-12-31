; Write the declarations of the original theory by the library. Comparing
; two executions of the native file reader would miss its errors.
!(import! &self "native.metta")
!(import! &self "scopes.metta")
!(import! &self "notation.metta")
!(import! &self "../gslt/declarations.metta")

(= (authored:page $parser $path)
   (observed:prepare $parser LNil $path (gslt:parse-document-file $parser $path)))
; The library writes the judgment empty in quotes also where it is
; concluded, as tests/tcalc/quoted_conclusions.tcalc allows.
(= (authored:program $prepared $name)
   (case (observed:declared $prepared $name)
     (((Compiled $_rules $_frames $program) (exam:replace $program "--- (\"empty\" " "--- (empty "))
      ($bad (exam:fail (reading $name $bad))))))
(= (authored:refusal $prepared $name)
   (case (observed:declared $prepared $name)
     (((gslt:invalid $why $_term) $why)
      ($_ (exam:fail (unexpected $name))))))
(= (authored:compare $parser $reader ($source $yes $no))
   (let* (($ready (authored:page $parser $source))
          ($allowed (spelling:names $yes))
          ($refused (spelling:names $no))
          ($programs (map-atom $allowed $name
               (exam:check ($source $name) (exam:run ($reader) ("--declared" $source $name))
                           (authored:program $ready $name))))
          (ok (exam:all $source $programs (size-atom $allowed)))
          ($errors (map-atom $refused $name (authored:refusal $ready $name))))
     (exam:check $source (size-atom $errors) (size-atom $refused))))

(= (authored:folds $bin $base)
   (let* (($lib (LCons (str:concat $base "/module") (LCons (str:concat $base "/examples") LNil)))
          ($page (spelling:fold-page)))
     (exam:all folds (map-atom ("Search" "VectorTree" "Notation") $name
       (let* (($native (exam:run $bin (append ("--transform" (exam:select $page $name)) (spelling:fold-options $base $name))))
              ($terms (spelling:fold-terms $name))
              ((Compiled $_rules $_frames $program) (gslt:compile-inferences $page (using $name $terms) $lib)))
         (exam:check $name $native $program))) 3)))

!(let* ((($program $tmp $projection $lib) (system:args))
        ($bin ((str:concat $program "")))
        ($dir (str:concat $tmp "")) ($reader (str:concat $projection ""))
        ((gslt:parser $parser) (gslt:module-parser))
        (ok (scope:all $bin $dir (authored:page $parser (scope:page))))
        (ok (exam:all declarations (map-atom (spelling:pages) $entry
                (authored:compare $parser $reader $entry)) 10))
        ($_close (langdef:close-authored-parser $parser))
        (ok (if (== $lib none) ok (authored:folds $bin (str:concat $lib ""))))
        ($_ (println! (authored declarations and scoped derivations passed))))
   (system:exit 0))
!(system:exit 2)
