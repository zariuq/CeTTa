; The session supplies one immutable list per judgment for this
; observation. A binding is a native abstraction over the rest of the
; entry. Its conclusion and requirements share that same variable.
; No registry entry can publish or extend a table during the search.

; External calls carry projected arguments. Local facts retain
; the declaration telescope, including any earlier sort parameters.
(= (registry:fact-fields $order LNil) "")
(= (registry:fact-fields $order (LCons $position $more))
   (let (some $n) (gslt:index-of $position $order 0)
     (gslt:format " (@apply $arg{} e){}" $n (registry:fact-fields $order $more))))

(= (registry:slots $prefix $p $live $used LNil) (External LNil LNil))
(= (registry:slots $prefix $p $live $used (LCons (JudgmentPorts $j $tel $in $out $mode) $more))
   (let* (((External $labels $rows) (registry:slots $prefix $p $live $used $more))
          ($local (gslt:member $j $live))
          ($address (if $local (gslt:format "{}call_{}" $p $j) $j))
          ((form (LCons (token $key) LNil)) (gslt:premise-call (form (LCons (token $address) LNil))))
          ($call (signature:head $address))
          ($op (if $local (gslt:format "{} (@apply $ctx e)" $call) $call))
          ($args (gslt:generic-arguments 0 (gslt:append $in $out)))
          ($stack (if $local "$ctx" (gslt:format "(e. (\"{}Empty\"))" $p)))
          ($tag (repr $j))
          ($suffix (str:concat "line." $j))
          ($label (str:concat $prefix $suffix))
          ($request (gslt:format "(under (e. ({}{})) $k)" $op $args))
          ($receive (gslt:format "(take (try {} $o $skip {})) (read (registry {} $lines)) (make (run $o (provide {} (e. (fields{})) $lines $k)))"
                         (repr $label) $request $tag $stack $args))
          ($ask (case $mode (((First $_) "first-call") ($other "under"))))
          ($need (gslt:format "(take (run $o (oblige $ctx (e. (need {} (fields{}))) $k))) (make (run $o ({} (e. ({}{})) $k)))"
                    $tag $args $ask $op $args))
          ($before (if (gslt:member $j $used)
                    (let* (($order (gslt:append $in $out))
                           ($fields (registry:fact-fields $order (gslt:range-from 0 (gslt:length $order))))
                           ($body (gslt:format "(take (run $o (oblige $ctx (e. (assuming {} (fields{}) (@apply $body e))) $k))) (make (run $o (oblige (e. (\"{}Push\" (\"{}fact_{}\"{}) (@apply $ctx e))) $body $k)))"
                                 $tag $args $p $p $j $fields)))
                      (LCons ((str:concat "assuming." $j) $body) $rows)) $rows)))
     (External (LCons ($key (Registration $j $label)) $labels)
       (LCons ($suffix $receive)
         (LCons ((str:concat "need." $j) $need) $before)))))

; A miss in a first-answer search is inconclusive. The confirmation
; search observes all answers. Keep requested outputs in the
; continuation until the search has really produced an answer.
; A metered scan keeps its agenda. Otherwise step one already stores
; every alternative with its own substitution. Each terminal must
; answer or explicitly certify failure of that branch. The observer
; can report absence only after the whole graph has been explored.
(= (registry:values $stem $i LNil) "")
(= (registry:values $stem $i (LCons $_ $more))
   (gslt:format " ${}{}{}" $stem $i (registry:values $stem (+ 1 $i) $more)))
(= (registry:confirm $timed LNil) LNil)
(= (registry:confirm $timed (LCons (JudgmentPorts $j $tel $in $out $mode) $more))
   (let* (($head (signature:head $j))
          ($given (gslt:entry-fields (gslt:length $in)))
          ($want (registry:values "wanted" 0 $out))
          ($result (registry:values "result" 0 $out))
          ($root (gslt:format "(root (question ({}{}{}) $k) $context $none)" $head $given $want))
          ($frame (if $timed (gslt:format "(meter $frames $depth {})" $root) $root))
          ($receive (if (== $out LNil) "(@ (verified $k))"
                       (gslt:format "(@ (return-values (values{}) (values{}) (@ (verified $k))))" $want $result)))
          ($call (gslt:format "(under (e. ({}{}{})) {})" $head $given $result $receive))
          ($body (if $timed
                   (gslt:format "(take (restart {} $rp $s)) (make (run (scan {} (z. z) $rp $s) {}))" $frame $frame $call)
                   (gslt:format "(take (confirm ({}{}{}) $k)) (make (run (scan confirm (z. z) end nil) {}))"
                     $head $given $want $call))))
     (LCons ((str:concat "confirm." $j) $body) (registry:confirm $timed $more))))

; Use the ordinary choice mechanism for each entry or its tail. A
; successful first answer commits to an entry. A failed requirement
; backtracks to the next entry with fresh variables.
(= (registry:alternatives True)
   (LCons ("confirm" "(take (confirm $goal $k)) (make (restart (root (question $goal $k) normal (@ (done (@ (empty))))) end nil))") LNil))
(= (registry:alternatives False)
   (gslt:tuple-list (
      ("all-answers" "(take (run (scan confirm $p end nil) (first-call $a $k))) (make (run (scan confirm $p end nil) (under $a $k)))")
      ("try" "(take (pick (alt $t $ts) confirm $p nil $q)) (make (try $t (scan confirm $p end nil) (jump (a. (empty))) $q))")
      ("more" "(take (pick (alt $t (alt $u $ts)) confirm $p nil $q)) (make (pick (alt $u $ts) confirm $p nil $q))")
      ("failed" "(take (failed (scan confirm $p end nil))) (make (empty))")
   )))
(= (registry:confirmation $timed $ports)
   (if (== (gslt:first-names $ports) LNil) (Confirmation "" LNil)
       (let $methods (LCons ("verified" "(take (run (scan $r $p end $s) (verified $k))) (make (* $k))")
                             (registry:alternatives $timed))
         (Confirmation "(confirmation)\n" (gslt:append $methods (registry:confirm $timed $ports))))))

(= (registry:program $prefix $timed $controls $rows)
   (let* (($left (str:concat $prefix "entry"))
          ($right (str:concat $prefix "next"))
          ($commands (gslt:format "(transform {} (take (provide $g $want (cons $one $rest) $k)) (make (admit $g $want (e. $one) $k)))\n(transform {} (take (provide $g $want (cons $one $rest) $k)) (make (provide $g $want $rest $k)))\n"
                        (repr $left) (repr $right)))
          ((Commands $n $text) (service:compile $prefix $timed $commands))
          ($other (gslt:tuple-list (
            ("bind" "(take (run $o (admit $g $want (e. (bind (x. (@apply $body e x)))) $k))) (make (run $o (admit $g $want (e. (@apply $body e (@apply $v e))) $k)))")
            ("head" "(take (run $o (admit $g $want (e. (line (@apply $fields e) (@apply $tests e))) $k))) (make (run $o (return-values $want $fields (@ (demands $g $tests $k)))))")
            ("end" "(take (run $o (demands $g (e. nil) $k))) (make (run $o (* $k)))")
            ("test" "(take (run $o (demands $g (e. (cons (@apply $head e) (@apply $tail e))) $k))) (make (run $o (oblige $g $head (@ (demands $g $tail $k)))))")
            ("all" (gslt:format "(take (run $o (oblige $g (e. (all (x. (@apply $body e x)))) $k))) (make (run $o (oblige (p. (@apply $g {})) (p. (@apply $body {} {})) $k)))"
                     (frame:parent "p") (frame:parent "p") (frame:variable "p")))
          )))
          ($lines (gslt:step-lines $prefix (gslt:append $other (gslt:append $controls $rows)) LNil)))
     (str:concat $text (gslt:inference-text $lines))))

(= (registry:query $lang (gvalue $items $exports $origins $collections $notation) $chosen)
   (let* (((JudgmentPresentation $declarations $rules $used) (gslt:judgment-presentation $items))
          ($ports (gslt:read-judgment-ports (gslt:chosen-inputs $chosen) (gslt:declaration-bodies $declarations)))
          ($labels (hyp:labels $items))
          ($prefix (gslt:local-prefix "registry." $labels))
          ($p (hyp:prefix "Local_" $labels))
          ($calls (gslt:declaration-bodies $rules))
          ($declared (gslt:declared-in $items))
          ($live (hyp:interface True $ports $used $calls (gslt:asked-edges $declared (gslt:computed-edges $ports))))
          ((External $ids $rows) (registry:slots $prefix $p $live $used $ports))
          ($registration (gslt:new-item sessions registry $prefix $ids))
          ($page (gvalue (LCons $registration $items) $exports $origins $collections $notation)))
     (case (gslt:transform-theory-observing $lang $page $chosen)
       (((Compiled $rulesN $frames $text)
         (let* (($timed (allowance:used $ports))
                ((Confirmation $mark $controls) (registry:confirmation $timed $ports)))
           (Typed (str:concat $text (registry:program $prefix $timed $controls $rows))
                  (str:concat (signature:table $lang $items $chosen) $mark))))
        ($bad $bad)))))
