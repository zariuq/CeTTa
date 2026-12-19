; The tests of the language definitions (run.sh): arguments CETTA ROOT WORK PART.
;
; PART programs: each line of WORK/programs is KIND LANGUAGE FILE.
;   same     the definition and the engine show the same for the program, all of its queries; the handle of a space shows
;            as nothing
;   open     the definition says that it leaves the program's meaning open, and claims nothing else
;   differs  a difference that is known, with the reason at the head of the file: the test says when it is gone
; PART heap: the language of Heap.module, which no engine runs, and the faults of writing it is refused for.
; PART generated: programs generated from the forms of PeTTa, none of which may differ.
; PART mutations: rules made wrong, one at a time; each must be noticed.
!(import! &self system)
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self "../../lib/definition.metta")
!(import! &self "../../lib/definition_mutations.metta")
!(import! &self "../../lib/definition_programs.metta")
!(import! &self "../../langdef/definitions/PeTTa.forms.metta")
!(import! &self "refusals.metta")
!(import! &self "petta_mutations.metta")
!(import! &self "he_mutations.metta")

(= (check:said $passed $what) (let $_ (println! ((if $passed pass FAIL) $what)) $passed))
(= (check:lines $path) (check:full (str:split "\n" (fs:read-text $path))))
(= (check:full $lines)
   (if (== $lines ()) ()
       (let ($line $rest) (decons-atom $lines) (let $more (check:full $rest) (if (== $line "") $more (cons-atom $line $more))))))
(= (check:each $function $items)
   (if (== $items ()) ()
       (let ($item $rest) (decons-atom $items) (let $_ ($function $item) (check:each $function $rest)))))

; ── programs ─────────────────────────────────────────────────────────────────────────────────────
(= (check:as $kind (definition:verdict $program $verdict $n $queries))
   (case ($kind $verdict)
     ((("same" (agree)) (check:whole $n $queries))
      (("same" (agree-up-to-order)) (check:whole $n $queries))
      (("same" (unobserved $query $engine $definition)) (check:whole $n $queries))
      (("open" (open $reason $query)) True)
      (("differs" (differ $what $query $engine $definition)) True)
      ($other False))))
; an error may end a program before its last query: then both ended there
(= (check:whole $n $queries) (> $n 0))
(= (check:program $cetta $work $line)
   (let* ((($kind $language $file) (str:split " " $line))
          ($runner (str:join "/" ($work $language "run")))
          ($verdict (definition:compare $cetta $language $runner $file 60000)))
     (check:said (check:as $kind $verdict) ($kind $verdict))))

; ── a language that only its definition knows ────────────────────────────────────────────────────
(= (check:heap $cetta $root $work)
   (let* (($runner (str:join "/" ($work "heap" "run")))
          ($shown (definition:replies $cetta "petta" $runner (str:join "/" ($root "tests/definitions/heap.metta")) 60000))
          ($_ (check:said (== $shown ((3 0) (1 0) (1 0) (0 "uncovered"))) (heap $shown))))
     (check:each (check:fault $cetta $root $work) (heap:faults))))
(= (check:fault $cetta $root $work (fault $name $old $new $word))
   (let $made (definition:noticed
                (setting $cetta "petta" (str:join "/" ($root "tools/definition_build.sh")) (str:join "/" ($root "langdef/definitions"))
                         (str:join "/" ($root "tests/definitions")) "Heap.module" (str:join "/" ($work "faults")))
                (mutation $name "Heap.module" $old $new) ())
     (let $passed (check:refused $made $word) (check:said $passed (if $passed (refused $name) $made)))))
(= (check:refused $made $word)
   (case $made (((not-built $name $report) (> (size-atom (str:split $word (repr $report))) 1)) ($other False))))

; ── generated programs ───────────────────────────────────────────────────────────────────────────
(= (check:generated $cetta $work $seed)
   (if (== $seed 0) ()
       (let* (($file (str:join "/" ($work "generated.metta")))
              ($text (programs:text (petta:forms) $seed 4))
              ($_1 (fs:write $file $text))
              ($verdict (definition:compare $cetta "petta" (str:join "/" ($work "petta" "run")) $file 10000))
              ($_2 (check:said (check:harmless $verdict) (if (check:harmless $verdict) ($seed) ($verdict $text))))
              ($next (- $seed 1)))
         (check:generated $cetta $work $next))))
(= (check:harmless (definition:verdict $program $verdict $n $queries))
   (case $verdict
     (((differ $what $query $e $d) False) ((no-rule $judgment $query) False) ((definition $report) False) ((engine $report) False)
      ((unread $report) False) ($other True))))

; ── wrong rules ──────────────────────────────────────────────────────────────────────────────────
(= (check:mutation $cetta $root $work $language $main $expected $programs $mutation)
   (let $found (definition:noticed
                 (setting $cetta $language (str:join "/" ($root "tools/definition_build.sh")) (str:join "/" ($root "langdef/definitions"))
                          (str:join "/" ($root "langdef/definitions")) $main (str:join "/" ($work "mutations")))
                 $mutation $programs)
     (let $passed (check:is $expected $found) (check:said $passed $found))))
(= (check:is $expected $found)
   (case ($expected $found)
     (((noticed (noticed $name $program $what)) True)
      ((order-only (not-noticed $name (agree-up-to-order))) True)
      ($other False))))

(= (check:part $part $cetta $root $work)
   (case $part
     (("programs" (check:each (check:program $cetta $work) (check:lines (str:join "/" ($work "programs")))))
      ("heap" (check:heap $cetta $root $work))
      ("generated" (let $_ (check:generated $cetta $work 300) (println! (done generated 300 programs))))
      ("mutations"
        (let* (($petta (check:lines (str:join "/" ($work "petta_programs"))))
               ($he (check:lines (str:join "/" ($work "he_programs"))))
               ($order (cons-atom (str:join "/" ($root "tests/definitions/petta/order.metta")) ()))
               ($_1 (check:each (check:mutation $cetta $root $work "petta" "PeTTa.module" noticed $petta) (petta:mutations)))
               ($_2 (check:each (check:mutation $cetta $root $work "petta" "PeTTa.module" order-only $order) (petta:reorderings))))
          (check:each (check:mutation $cetta $root $work "he" "HE.module" noticed $he) (he:mutations)))))))
!(let ($cetta $root $work $part) (system:args) (check:part (repr $part) (repr $cetta) (repr $root) (repr $work)))
