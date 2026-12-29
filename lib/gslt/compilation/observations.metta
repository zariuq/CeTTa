; An observer can enter a premise of any kind. Each command handler
; consumes one request, tests its conditions and continues with another
; request. Give the observer the same choices, guards and result. The
; continuation, including its native binders, remains ordinary data.
;
; Grouping by command and arity is just a smaller list of alternatives.
; The original handler still tests every field. The failure continuation
; advances only on a mismatch of this handler or a failed condition.

; An ordinary exploration shares equal states. An observed search also
; records the route used to get there, so revisiting a vertex can give
; another state indefinitely. It suffices to visit each typed vertex
; once on a path. The path is a continuation that tests a new vertex
; against the preceding ones. Different branches have separate paths.
(= (service:advance $here $next $request)
   (let* (($path (gslt:format "(x. (pass. (@ (require-apart x {} (@apply $visited x pass)))))" $here))
          ($later (gslt:format "(@ ({} {} $k))" $request $path)))
     (gslt:format "(@apply $visited {} (@ (require-apart {} {} {})))" $next $next $here $later)))

(= (service:choice False $labels) (gslt:alternatives $labels))
(= (service:choice True LNil) "stop")
(= (service:choice True (LCons $x LNil)) (gslt:format "(last-rule {})" (repr $x)))
(= (service:choice True (LCons $x (LCons $y $ys)))
   (gslt:format "(next-rule {} {})" (repr $x) (service:choice True (LCons $y $ys))))
(= (service:offer False $query $ways)
   (gslt:format "(take (run (scan $r $p end $s) {})) (make (pick {} $r $p $s {}))" $query $ways $query))
(= (service:offer True $query $ways)
   (gslt:format "(take (run (scan (meter $frames $depth $r) $p end $s) {})) (make (charge $frames idle (candidate {} $depth $r $p $s {})))" $query $ways $query))

; Unobserved entry points export their result through the original
; continuation. Within a search, each handler passes the observer to
; the next request, including requests under an abstraction.
(= (service:public $name $head $n $more)
   (if (gslt:member $head (gslt:tuple-list ("focus" "redex" "convert" "exchange" "walk" "compatible-focus"
                                           "compatible-walk" "inhabitant")))
       (let* (($fields (gslt:entry-fields (- $n 1)))
              ($start (gslt:format "(take ({}{} $k)) (make (run normal ({}{} (v. (@ (done (@apply $k v)))))))"
                         $head $fields $head $fields)))
         (LCons ((str:concat "open." $name) $start) $more))
       $more))
(= (service:ports $timed $table LNil) LNil)
(= (service:ports $timed $table (LCons (Command $name $head $n) $rest))
   (let* (($labels (gslt:str-map-get $table $name))
          ($ways (service:choice $timed $labels))
          ($q (gslt:format "({}{})" $head (gslt:entry-fields $n)))
          ($tail (service:ports $timed $table $rest))
          ($rules (gslt:tuple-list (
            ((str:concat "call." $name)
              (gslt:format "(take (run normal {})) (make (try $which normal direct {}))" $q $q))
            ((str:concat "offer." $name) (service:offer $timed $q $ways))
            ((str:concat "next." $name)
              (gslt:format "(take (run (scan $r $p (chosen $t $more) $s) {})) (make (try $t (scan $r (decision (x. (chosen $t x)) $p) $more $s) direct {}))" $q $q))
            ((str:concat "retry." $name)
              (gslt:format "(take (run (scan $r $p (others $ts) $s) {})) (make (pick $ts $r $p $s {}))" $q $q))
          ))))
     (service:public $name $head $n (gslt:append $rules $tail))))

; Complement conditions in source order. A failure enters the same
; backtracking stack as a failed return equation. Positive guards run
; on the actual arguments of the request. A row is read from the space,
; whereas absence of a command pattern is relative to this trial.
(= (service:guard $prefix $guard)
   (let $whole (image:raw $guard)
     (case $guard
       (((image:node check (image:node = $a $b))
         (Test $whole (gslt:format "(check (/= {} {}))" (image:raw $a) (image:raw $b))))
        ((image:node check (image:node /= $a $b))
         (Test $whole (gslt:format "(tell (= {} {}))" (image:raw $a) (image:raw $b))))
        ((image:node tell (image:node = $a $b))
         (Test $whole (gslt:format "(check (/= {} {}))" (image:raw $a) (image:raw $b))))
        ((image:node absent $p)
         (let $pattern (gslt:format "({} {})" $prefix (image:raw $p))
           (Test (gslt:format "(absent {})" $pattern) (gslt:format "(any {})" $pattern))))
        ((image:node read $p)
         (Test $whole (gslt:format "(absent {})" (image:raw $p))))
        ((image:node fresh $name) (Test $whole ""))))))

(= (service:clause $site $prefix $trial $frame $before $success $failure
       (LCons (image:node make $output) LNil) $tail)
   (LCons (token (gslt:format "(transform {} {}{} (make (run {} {})))"
                 (repr $site) $success $before $frame (image:raw $output))) $tail))
(= (service:clause $site $prefix $trial $frame $before $success $failure
       (LCons $guard (LCons $next $rest)) $tail)
   (let* (((Test $yes $no) (service:guard $trial $guard))
          ($extra (if (== $no "") $tail
                     (let $name (gslt:format "{}guard.{}.{}" $prefix (gslt:length $rest) $site)
                       (LCons (token (gslt:format "(transform {} {}{} {} (make (failed {})))"
                                    (repr $name) $failure $before $no $frame)) $tail)))))
     (service:clause $site $prefix $trial $frame (gslt:format "{} {}" $before $yes)
       $success $failure (LCons $next $rest) $extra)))

(= (service:handlers $stem $mark $prefix LNil) (Handlers LNil LNil LNil))
(= (service:handlers $stem $mark $prefix (LCons $form $more))
   (let* (((Handlers $keys $labels $tail) (service:handlers $stem $mark $prefix $more))
          ($fields (image:fields $form))
          (($name $body) (decons-atom $fields))
          (((image:node take $input) $after) (decons-atom $body))
          ($operator (image:head $input))
          ($head (repr $operator))
          ($args (image:fields $input))
          ($n (size-atom $args))
          ($key (gslt:format "{}.{}" $head $n))
          ($label (image:label $mark $name))
          ($tag (repr $label))
          ($context (gslt:format "${}observer" $stem))
          ($skip (gslt:format "${}skip" $stem))
          ($item (gslt:format "${}input" $stem))
          ($read (image:raw $input))
          ($trial (gslt:format "try {} {} {}" $tag $context $skip))
          ($hit (gslt:format "(take ({} {}))" $trial $read))
          ($jump (gslt:format "try {} {} (jump {})" $tag $context $skip))
          ($failure (gslt:format "{} (check (/= {} normal))" $hit $context))
          ($miss-name (str:concat (str:concat $prefix "miss.") $label))
          ($miss (gslt:format "(transform {} (take ({} {})) (absent ({} {})) (make (@apply {} {})))"
                   (repr $miss-name) $jump $item $jump $read $skip $item))
          ($lines (service:clause $label $prefix $trial $context "" $hit $failure (gslt:tuple-list $after)
                     (LCons (token $miss) $tail))))
     (if (gslt:member $head (gslt:tuple-list ("record-step" "read-step")))
         (Handlers $keys $labels (LCons (token (image:raw $form)) $tail))
         (Handlers (LCons (Command $key $head $n) $keys) (LCons ($key $label) $labels) $lines))))

; If judgments only call judgments, no observed search can reach a
; rewrite. Keep the ordinary higher-order focus rules. A premise
; enters the search with its own continuation and leaves on return.
(= (service:judgments-only LNil) True)
(= (service:judgments-only (LCons (item $_ $_1 $rule) $rest))
   (let (Asks $_2 $calls) (gslt:asked-in $rule)
     (and (not (gslt:member "~>" $calls)) (service:judgments-only $rest))))
(= (service:enter $prefix $clauses)
   (gslt:step-lines $prefix
     (LCons ("premise" "(take (under $p $k)) (make (run normal (under $p (@ (done $k)))))") LNil)
     $clauses))

(= (service:compile $prefix $timed $text)
   (let* (($stem (image:unused $text "service_"))
          ($mark (str:concat $stem "var_"))
          ($prefix2 (str:concat $prefix "task."))
          ($forms (gslt:tuple-list (image:read $text $mark)))
          ((Handlers $keys $labels $handlers) (service:handlers $stem $mark $prefix2 $forms))
          ($rows (service:ports $timed (gslt:str-map-build $labels) (gslt:dedup $keys)))
          ($lines (gslt:step-lines $prefix2 $rows $handlers)))
     (Commands (gslt:length $lines) (image:replace (gslt:inference-text $lines) $mark "$"))))
