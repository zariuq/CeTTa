; Search and replay use the same path rules. A vertex consists of its
; typed value and the remaining number of directed steps (none, one,
; unbounded). Equations move either way without spending a directed step.
; All guards run *between* moves. An internal premise has its own scope
; and may use a vertex excluded on the main path.
;
; Discovery folds the visited values into one constant. Repeated vertices
; therefore share a state even on a cycle. To inspect a proof the receiver
; supplies the other fold and replays only the recorded choices. No vertex
; supplied in a receipt is authoritative.

(= (stage:log silent) "(keep (lam (lam (lam ^0))) reached)")
(= (stage:log trace) "(keep (lam (lam (lam (path ^2 (@apply ^1 (lam (lam ^0))) ^0)))) origin)")
(= (stage:operation "=") "eq")
(= (stage:operation "~>") "step")
(= (stage:operation "~>*") "walk")

; With no structural equations the public focus is already an elementary
; reduction. Otherwise use exchange and redex separately so even the
; intermediate representatives are visible. Inspect the instruction head,
; never the guest's choice of names for its operators and rules.
(= (stage:exchanges LNil $mark) False)
(= (stage:exchanges (LCons $line $rest) $mark)
   (if (case (str:find $line "(take (exchange ") (((TextNotFound $_) True) ($_2 False)))
       (stage:exchanges $rest $mark)
       (case (image:read $line $mark)
         ((($instruction)
           (if (== (image:head $instruction) transform)
               (let* (($body (image:fields $instruction))
                      ($first (index-atom $body 1)))
                 (if (== (image:head $first) take)
                     (let* (($fields (image:fields $first))
                            ($request (index-atom $fields 0)))
                        (if (== (image:head $request) exchange) True (stage:exchanges $rest $mark)))
                     (stage:exchanges $rest $mark)))
               (stage:exchanges $rest $mark)))
          ($other (stage:exchanges $rest $mark))))))
(= (stage:with-laws $source)
   (case (str:find $source "(take (exchange ")
     (((TextNotFound $_) False)
      ($_2 (stage:exchanges (gslt:tuple-list (str:split "\n" $source)) (image:unused $source "edge_var_"))))))

(= (stage:directed $mode $next $entry $across $label)
   (let* (($body "(take (stage.here {} $s $p $end $cuts $log)) (make ({} {} $p (r. (@ (stage.visit {} {} r $end $cuts $log)))))")
          ($same (gslt:format $body $mode $entry "$s" $next "$s"))
          ($other (gslt:format $body $mode $across "(sorts $s $t)" $next "$t")))
     (LCons ($label $same) (LCons ((str:concat $label ".across") $other) LNil))))

(= (stage:edges $has-laws $frames)
   (let* (($root (if $has-laws "redex" "focus"))
          ($entry (if (== $frames compatible) "compatible-focus" $root))
          ($eq (if $has-laws
             (LCons ("exchange" "(take (stage.here $mode $s $p $end $cuts $log)) (make (exchange (e. $s) $p (r. (@ (stage.visit $mode $s r $end $cuts $log)))))") LNil)
             LNil)))
     (gslt:append (stage:directed "walk" "walk" $entry $root "move")
       (gslt:append (stage:directed "step" "eq" $entry $root "once") $eq))))

(= (stage:path-rules $has-laws $rows $frames)
   (let* (($accept (gslt:format "(take (stage.here $mode $s $p (target $s $p) $cuts (keep $add $log)) {}) (check (/= $mode step)) (make (answer $log))" $rows))
          ($each (gslt:format "(take (stage.here $mode $s $p every $cuts $log) {}) (check (/= $mode step)) (make (answer (at $s (@apply $p (lam (lam ^0))))))" $rows))
          ($control (gslt:tuple-list (
            ("enter" "(take (stage.visit $m $s $v $end nil (keep $add $past))) (make (stage.here $m $s $v $end nil (keep $add (@apply $add $s $v $past))))")
            ("filter" "(take (stage.visit $m $s $v $end (avoid $a $p $next) (keep $add $past))) (make (stage.filter $m $s $v $end (avoid $a $p $next) (avoid $a $p $next) (keep $add (@apply $add $s $v $past))))")
            ("pass" "(take (stage.filter $m $s $v $end $cuts (avoid $a $p $next) $log)) (check (/= (vertex $s $v) (vertex $a $p))) (make (stage.filter $m $s $v $end $cuts $next $log))")
            ("admit" "(take (stage.filter $m $s $v $end $cuts nil $log)) (make (stage.here $m $s $v $end $cuts $log))")
            ("accept" $accept)
            ("each" $each)
          ))))
     (gslt:append $control (stage:edges $has-laws $frames))))

(= (stage:paths $source $environment)
   (let* (((Providers $rows $providers) (case $environment
              (((Providers $_ $_2) $environment) ($plain (Providers $plain LNil)))))
          ((Layer $program $frames $given)
           (case $source
             (((CompatibleProgram $text) (Layer $text compatible LNil))
              ((UnderProgram $body $local) (Layer $body declared $local))
              ($ordinary (Layer $ordinary declared LNil)))))
          ($id (image:unused $program "stage."))
          ($commands (stage:path-rules (stage:with-laws $program) $rows $frames))
          ($lines (gslt:step-lines $id (gslt:append $providers (gslt:append $given $commands)) LNil)))
     (gslt:format "{}\n{}\n{}" $program $rows (gslt:inference-text $lines))))

(= (stage:request $from $x $op $target $omit $how)
   (gslt:format "(stage.visit {} {} (e. {}) {} {} {})\n"
      (stage:operation (repr $op)) (repr $from) (repr $x) $target $omit (stage:log $how)))
(= (stage:target $program $rows (prove $type $left $op $right) $omit $how)
   (let* (((Pair $a $b) (gslt:path-sorts $type))
          ($target (gslt:format "(target {} (e. {}))" (repr $b) (repr $right))))
     (str:concat (stage:paths $program $rows) (stage:request $a $left $op $target $omit $how))))
(= (stage:program $program $rows $claim)
   (stage:target $program $rows $claim "nil" silent))
(= (stage:reachable $program $rows $sort $from $profile)
   (stage:enumerate $program $rows $sort $from ~>* $profile))
(= (stage:enumerate $program $rows $sort $from $operation $profile)
   (let* (($request (stage:request $sort $from $operation "every" "nil" silent))
          ($body (str:concat (stage:paths $program $rows) $request)))
     (tcalc:outcomes $body (stage:options $profile "outcomes=answer"))))

; The compatible observation adds one descent at an ordinary constructor,
; binder or collection position. The recursive premises still use the
; interpretation declared by the page.
(= (stage:at-places $lang $program)
   (let* (($prefix (image:unused $program "compatible."))
          ($positions (claim:contexts (gslt:language-terms $lang) LNil))
          ($lines (gslt:step-lines $prefix $positions LNil)))
     (CompatibleProgram (gslt:format "{}\n{}" $program (gslt:inference-text $lines)))))

(= (stage:completion $log)
   (case (gslt:tuple-list $log)
     (((LCons explored (LCons $_ (LCons (work $w) (LCons ($_completion $done) $_1))))
       (if (== $done true) (complete (work $w)) (unfinished (work $w))))
      ($other (unfinished (work 0))))))
(= (stage:vertices LNil) (Vertices LNil (unfinished (work 0))))
(= (stage:vertices (LCons $item $more))
   (if (gslt:map-section explored $item)
       (Vertices LNil (stage:completion $item))
       (let (Vertices $tail $status) (stage:vertices $more)
         (case $item
           (((outcome (answer (at $s $y)))
             (if (gslt:closed-data ($s $y))
                 (Vertices (LCons (point $s $y) $tail) $status)
                 (let ($_ $work) $status (Vertices $tail (unfinished $work)))))
            ($other (Vertices $tail $status)))))))

; A caller asking only for the successor set needs no proof records.
; A witness-producing client selects each distinct endpoint and carries
; the same steps as a direct request would for that endpoint.
(= (stage:successors $program $rows $sort $x $profile)
   (let $trace (stage:enumerate $program $rows $sort $x ~> $profile)
     (stage:vertices (gslt:tuple-list $trace))))
(= (stage:outgoing $frames $program $rows $sort $x $profile)
   (let (Vertices $points $status) (stage:successors $program $rows $sort $x $profile)
     (gslt:list-to-tuple (stage:outputs $program $rows $sort $x $profile $frames $points $status))))
(= (stage:outputs $program $rows $sort $x $profile $frames LNil ($status $work))
   (if (== $frames declared) (LCons (outgoing $status $work) LNil)
       (LCons (compatible-outgoing $status $work) LNil)))
(= (stage:outputs $program $rows $sort $x $profile $frames (LCons (point $t $y) $more) $status)
   (let $types (if (== $sort $t) $sort (sorts $sort $t))
     (case (stage:search $program $rows (prove $types $x ~> $y) $profile)
       (((Found reached $witness $_)
         (let $claim (prove $types $x ~> $y $witness)
           (LCons (edge (if (== $frames declared) $claim (compatible $claim)))
                  (stage:outputs $program $rows $sort $x $profile $frames $more $status))))
        ($pending (stage:outputs $program $rows $sort $x $profile $frames $more (unfinished (work 0))))))))
