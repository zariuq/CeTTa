; A program run on the definition of its language, and the run compared with the engine's.
;
;   (definition:compare CETTA LANGUAGE RUNNER PROGRAM LIMIT)
;
; CETTA is the cetta program, LANGUAGE the name it knows the language by, RUNNER the definition compiled to a program
; (native/definition_run_v1.c), PROGRAM a file, LIMIT the milliseconds each run may take (left out, 20000).  Both read the same atoms: those that cetta --print-syntax atoms prints.
; The answer is (definition:verdict PROGRAM VERDICT COMPARED QUERIES), COMPARED the number of queries found equal
; before the verdict, QUERIES the number the program asks, and VERDICT one of
;
;   (agree)                      every query has the same bag of answers, the same output, and fails or replies alike
;   (agree-up-to-order)          the same, the answers of some query in another order
;   (differ WHAT QUERY E D)      the first query where they differ: WHAT is answers, output or failure, E what the
;                                engine shows, D what the definition shows
;   (open REASON QUERY)          the definition says that it does not state what the query needs; what both print up to there
;                                is the same
;   (no-rule JUDGMENT QUERY)     no rule of the definition applies
;   (unobserved QUERY E D)       the same, but for a value of the engine that has no observation, such as the handle of a
;                                space; the first query with one
;   (neither-ends)               both runs went on past their time or memory
;   (engine REPORT) (definition REPORT) (unread REPORT)
;                                the one run that ended without its events, or a program that the reader refuses
;
; Nothing here knows a language.  Order of answers, steps and routes are not compared.  The names of variables are no
; observation: the variables of an answer are numbered as they occur in it.
!(import! &self (library proc))
!(import! &self (library json))
!(import! &self (library str))

; ── runs ─────────────────────────────────────────────────────────────────────────────────────────
(= (definition:atoms $cetta $language $program)
   (case (proc:run ($cetta "--lang" $language "--print-syntax" "atoms" $program) ((timeout-ms 60000)))
     (((proc:result (proc:exited 0) proc:normal $out $err $capture) (definition:text $out))
      ((proc:result $exit $how $out $err $capture) (definition:unread ($exit $how $err)))
      ($other (definition:unread $other)))))
(= (definition:run $runner $atoms $limit)
   (definition:read-events (proc:run ($runner "-") ((stdin $atoms) (timeout-ms $limit)))))
; the engine's events go to a file of their own, beside the program's output
(= (definition:engine $cetta $language $program $limit)
   (definition:read-events
     (proc:run ("/bin/sh" "-c"
                "f=$(mktemp) || exit 125; \"$1\" --lang \"$2\" --run-observation \"$f\" \"$3\" > /dev/null 2>&1 < /dev/null; s=$?; cat \"$f\"; rm -f \"$f\"; exit $s"
                "sh" $cetta $language $program)
       ((timeout-ms $limit)))))
(= (definition:read-events $result)
   (case $result
     (((proc:result $exit proc:normal $out $err $capture)
       (let $events (definition:events (str:split "\n" $out))
         (if (definition:finished $events) (definition:observed $events) (definition:unfinished ($exit $err)))))
      ((proc:result $exit $how $out $err $capture) (definition:unfinished ($how $err)))
      ($other (definition:unfinished $other)))))
(= (definition:events $lines)
   (if (== $lines ()) ()
       (let ($line $rest) (decons-atom $lines)
         (if (== $line "") (definition:events $rest)
             (cons-atom (json:parse $line) (definition:events $rest))))))
(= (definition:field $event $key) (json:get $event $key))
(= (definition:finished $events)
   (if (== $events ()) False
       (let ($event $rest) (decons-atom $events)
         (if (== (definition:field $event "event") "final") True (definition:finished $rest)))))

; ── what a run shows ─────────────────────────────────────────────────────────────────────────────
; (shown QUERY STOP ANSWERS OUTPUT EVENT): STOP the end's "stop", ANSWERS in the order given, OUTPUT the bytes
(= (definition:shown $events) (definition:queries $events none () ""))
(= (definition:queries $events $query $answers $output)
   (if (== $events ()) ()
       (let ($event $rest) (decons-atom $events)
         (case (definition:field $event "event")
           (("begin" (definition:queries $rest (definition:field $event "query") () ""))
            ("answer" (let $answer (json:array-items (definition:field $event "value"))
                        (let $answers1 (cons-atom $answer $answers) (definition:queries $rest $query $answers1 $output))))
            ("effect" (definition:queries $rest $query $answers (str:concat $output (definition:field $event "bytes"))))
            ("end" (let* (($given (reverse $answers)) ($stop (definition:field $event "stop"))
                          ($more (definition:queries $rest none () "")))
                     (cons-atom (shown $query $stop $given $output $event) $more)))
            ("load" (let $stop (definition:field $event "stop") ((shown 0 $stop () "" $event))))
            ($other (definition:queries $rest $query $answers $output)))))))
(= (definition:declared $events)
   (if (== $events ()) 0
       (let ($event $rest) (decons-atom $events)
         (if (== (definition:field $event "event") "final") (definition:field $event "queries_declared") (definition:declared $rest)))))

; an answer is a list of tokens, (JsonArray (KIND VALUE)); its variables are numbered as they occur in it
(= (definition:answer $tokens) (repr (definition:tokens $tokens ())))
(= (definition:tokens $tokens $seen)
   (if (== $tokens ()) ()
       (let ($token $rest) (decons-atom $tokens)
         (case (definition:token $token)
           ((("variable" $n)
             (let $place (definition:place $n $seen 0)
               (if (== $place none)
                   (let* (($seen1 (union-atom $seen ($n))) ($m (size-atom $seen)))
                     (cons-atom ("variable" $m) (definition:tokens $rest $seen1)))
                   (cons-atom ("variable" $place) (definition:tokens $rest $seen)))))
            ($plain (cons-atom $plain (definition:tokens $rest $seen))))))))
(= (definition:place $n $seen $i)
   (if (== $seen ()) none
       (let ($m $rest) (decons-atom $seen) (if (== $m $n) $i (definition:place $n $rest (+ $i 1))))))
(= (definition:token (JsonArray ($kind $value))) (if (definition:is-hole $kind) ("no observation" "") ($kind $value)))
; a token that stands for no value: the engine writes the handle of a space so; the definition writes a space by its
; index, which is no observation either.  Such tokens are equal, so that the rest of the answers is compared
(= (definition:is-hole $kind) (or (== $kind "unobserved-grounded") (== $kind "space")))
(= (definition:is-observed $answers)
   (if (== $answers ()) True
       (let ($answer $rest) (decons-atom $answers)
         (if (definition:has-unobserved $answer) False (definition:is-observed $rest)))))
(= (definition:has-unobserved $tokens)
   (if (== $tokens ()) False
       (let ((JsonArray ($kind $value)) $rest) (decons-atom $tokens)
         (if (definition:is-hole $kind) True (definition:has-unobserved $rest)))))
(= (definition:answers $answers)
   (if (== $answers ()) ()
       (let ($answer $rest) (decons-atom $answers) (cons-atom (definition:answer $answer) (definition:answers $rest)))))

; ── one query beside the other ───────────────────────────────────────────────────────────────────
(= (definition:beside (shown $q $stop $answers $output $event) (shown $r $stop1 $answers1 $output1 $event1))
   (case $stop1
     (("uncovered" (if (str:starts-with $output $output1) (open (definition:field $event1 "reason") $r) (differ output $q $output $output1)))
      ("no-rule" (no-rule (definition:field $event1 "judgment") $r))
      ($ended
       (let* (($fails (if (== $stop 0) False True)) ($fails1 (if (== $stop1 0) False True)))
         (if (== $fails $fails1)
             (let* (($a (definition:answers $answers)) ($a1 (definition:answers $answers1)))
               (if (not (== $output $output1)) (differ output $q $output $output1)
                   (if (== (msort $a) (msort $a1))
                       (if (and (definition:is-observed $answers) (definition:is-observed $answers1))
                           (if (== $a $a1) (agree) (agree-up-to-order))
                           (unobserved $q $a $a1))
                       (differ answers $q $a $a1))))
             (differ failure $q ($stop (definition:answers $answers)) ($stop1 (definition:answers $answers1) $event1))))))))

; the queries in order, up to the first that is not equal
(= (definition:all $engine $definition $n $order)
   (if (== $definition ())
       (if (== $engine ()) (verdict $order $n)
           (let ((shown $q $stop $answers $output $event) $rest) (decons-atom $engine)
             (verdict (differ failure $q ($stop (definition:answers $answers)) not-asked) $n)))
       (let ((shown $r $stop1 $answers1 $output1 $event1) $definition-rest) (decons-atom $definition)
         (if (== $engine ())
             (verdict (differ failure $r not-asked ($stop1 (definition:answers $answers1))) $n)
             (let ($first $engine-rest) (decons-atom $engine)
               (case (definition:beside $first (shown $r $stop1 $answers1 $output1 $event1))
                 (((agree) (definition:all $engine-rest $definition-rest (+ $n 1) $order))
                  ((agree-up-to-order) (definition:all $engine-rest $definition-rest (+ $n 1) (definition:weaker $order (agree-up-to-order))))
                  ((unobserved $at $e $d) (definition:all $engine-rest $definition-rest (+ $n 1) (definition:weaker $order (unobserved $at $e $d))))
                  ($other (verdict $other $n)))))))))
(= (definition:weaker (agree) $new) $new)
(= (definition:weaker (agree-up-to-order) $new) $new)
(= (definition:weaker (unobserved $q $e $d) $new) (unobserved $q $e $d))

; what the definition alone shows for a program: for each query the number of its answers and how it stopped
(= (definition:replies $cetta $language $runner $program $limit)
   (let (definition:text $atoms) (definition:atoms $cetta $language $program)
     (let (definition:observed $events) (definition:run $runner $atoms $limit) (definition:counts (definition:shown $events)))))
(= (definition:counts $shown)
   (if (== $shown ()) ()
       (let ((shown $query $stop $answers $output $event) $rest) (decons-atom $shown)
         (let $n (size-atom $answers) (cons-atom ($n $stop) (definition:counts $rest))))))

(= (definition:compare $cetta $language $runner $program) (definition:compare $cetta $language $runner $program 20000))
(= (definition:compare $cetta $language $runner $program $limit)
   (case (definition:atoms $cetta $language $program)
     (((definition:text $atoms)
       (case (definition:run $runner $atoms $limit)
         (((definition:observed $mine)
           (case (definition:engine $cetta $language $program $limit)
             (((definition:observed $theirs)
               (let* (($queries (definition:declared $theirs))
                      ((verdict $verdict $n) (definition:all (definition:shown $theirs) (definition:shown $mine) 0 (agree))))
                 (definition:verdict $program $verdict $n $queries)))
              ((definition:unfinished $report) (definition:verdict $program (engine $report) 0 none)))))
          ((definition:unfinished $report)
           (let $verdict (case (definition:engine $cetta $language $program $limit)
                           (((definition:unfinished $theirs) (neither-ends)) ($ended (definition $report))))
             (definition:verdict $program $verdict 0 none))))))
      ((definition:unread $report) (definition:verdict $program (unread $report) 0 none)))))
