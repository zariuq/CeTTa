; Whether the comparison notices a wrong rule.
;
;   (definition:noticed SETTING MUTATION PROGRAMS)
;
; A mutation is (mutation NAME MODULE OLD NEW): the text OLD, which the file MODULE holds once, replaced by NEW.  The
; definition with that rule is built beside the others and run on the programs, a list of files, one after the other,
; until one differs from the engine.  The answer is (noticed NAME PROGRAM WHAT), (not-noticed NAME AGREEMENT) where every
; program agrees, AGREEMENT telling whether up to order only, or (not-built NAME REPORT).
;
; SETTING is (setting CETTA LANGUAGE BUILD SHARED DEFINITIONS MAIN DIRECTORY): the cetta program, the language, the
; script tools/definition_build.sh, the folder of the modules that definitions share, the folder of the definition, its
; file, and a folder to write in.
!(import! &self "definition.metta")
!(import! &self (library proc))
!(import! &self (library fs))
!(import! &self (library str))

(= (definition:noticed (setting $cetta $language $build $shared $definitions $main $directory) (mutation $name $module $old $new) $programs)
   (let* (($place (str:join "/" ($directory $name)))
          ($made (proc:run ("/bin/sh" "-c" "rm -rf \"$3\" && mkdir -p \"$3/langdef/definitions\" \"$3/at/definitions\" && cp \"$1\"/*.module \"$3/langdef/definitions/\" && cp \"$2\"/*.module \"$3/at/definitions/\"" "sh"
                            $shared $definitions $place) ()))
          ($file (str:join "/" ($place "at/definitions" $module)))
          ($pieces (str:split $old (fs:read-text $file))))
     (if (== (size-atom $pieces) 2)
         (let $written (fs:write $file (str:join $new $pieces))
           (case (proc:run ("/bin/sh" $build (str:join "/" ($place "at/definitions" $main)) (str:join "/" ($place "built")) $cetta) ((timeout-ms 120000)))
             (((proc:result (proc:exited 0) proc:normal $out $err $capture)
               (definition:until-noticed $cetta $language (str:join "/" ($place "built" "run")) $name $programs (agree)))
              ((proc:result $exit $how $out $err $capture) (not-built $name $err))
              ($other (not-built $name $other)))))
         (not-built $name (the text to replace is there (- (size-atom $pieces) 1) times)))))
(= (definition:until-noticed $cetta $language $runner $name $programs $agreement)
   (if (== $programs ()) (not-noticed $name $agreement)
       (let ($program $rest) (decons-atom $programs)
         (case (definition:compare $cetta $language $runner $program 5000)
           (((definition:verdict $p (differ $what $q $e $d) $n $m) (noticed $name $program $what))
            ((definition:verdict $p (no-rule $judgment $q) $n $m) (noticed $name $program (no-rule $judgment)))
            ((definition:verdict $p (agree-up-to-order) $n $m)
             (definition:until-noticed $cetta $language $runner $name $rest (agree-up-to-order)))
            ($other (definition:until-noticed $cetta $language $runner $name $rest $agreement)))))))
