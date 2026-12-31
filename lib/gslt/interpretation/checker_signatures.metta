; A type table for external terms and questions. Its entries are data.
; The accompanying Transform program owns all inference and search.


(= (signature:places LNil) "")
(= (signature:places (LCons $i $rest)) (gslt:format " {}{}" $i (signature:places $rest)))
(= (signature:types $j $order (PortTelescope LNil $types))
   (let $fields (gslt:transform-sort-list (gslt:select-ports $order $types))
     (gslt:transform-text (form (LCons (token "sorts") $fields)))))
(= (signature:types $j $order (PortTelescope (LCons $x $xs) $types))
   (gslt:format "(telescope {})" (signature:telescope LNil LNil (LCons $x $xs) $types $j)))
(= (signature:head $j)
   (let (form (LCons (token $head) LNil)) (gslt:step-call (gslt:premise-call (form (LCons (token $j) LNil))))
     $head))
(= (signature:ports LNil) "")
(= (signature:ports (LCons (JudgmentPorts $j $tel $in $out $mode) $rest))
   (gslt:format "(ports {} (in{}) (out{}) {})\n{}"
     (signature:head $j) (signature:places $in) (signature:places $out)
     (signature:types $j (gslt:append $in $out) $tel) (signature:ports $rest)))
(= (signature:families LNil) "")
(= (signature:families (LCons $j $rest))
   (let $name (signature:head $j)
     (gslt:format "(family {} {})\n{}" $name $name (signature:families $rest))))

(= (signature:source $module $theory none)
   (case (gslt:read-theory-file $module $theory LNil)
     (((gslt:theory-document $name $value $blocks)
       (case (gslt:program-presentation $name $value () $blocks)
         (((Presentation $language $page) (AskedPage $language $page LNil LNil))
          ($bad $bad))))
      ($other $other))))
(= (signature:source $module $theory (some $strategy))
   (gslt:computing-source $module $theory LNil $strategy))

(= (signature:table $lang $items $chosen)
   (let* (((JudgmentPresentation $declarations $rules $families) (gslt:judgment-presentation $items))
          ($ports (gslt:read-judgment-ports (gslt:chosen-inputs $chosen) (gslt:declaration-bodies $declarations)))
          ($attributes (gslt:object-signature $items)))
     (gslt:format "{}{}\n{}{}"
       (signature:terms (gslt:language-terms $lang) "(native-binder lam)\n")
       (repr $attributes) (signature:ports $ports) (signature:families $families))))

; The proof operation records only parameters that its premise
; answers cannot reconstruct. Obtain their positions from the actual
; operation, so the external proof reader cannot choose a different
; order. Child slots are in premise order, with all lexical binders.
(= (signature:parameters LNil) "")
(= (signature:parameters (LCons ($name $type) $more))
   (gslt:format " (${} {}){}" $name (gslt:transform-type $type) (signature:parameters $more)))
(= (signature:inputs $context LNil) "")
(= (signature:inputs $context (LCons $param $others))
   (let $tail (signature:inputs $context $others)
     (case (gslt:index-of (gslt:param-name $param) $context 0)
       (((some $i) (gslt:format " {}{}" $i $tail))
        (none $tail)))))
(= (signature:child $j LNil) (signature:head $j))
(= (signature:child $j (LCons $wrapper $more))
   (gslt:format "({} {})" $wrapper (signature:child $j $more)))
(= (signature:children $path LNil) "")
(= (signature:children $path (LCons $first $more))
   (let $tail (signature:children $path $more)
     (case $first
       (((judgment $j $_) (gslt:format " {}{}" (signature:child $j $path) $tail))
        ((opening $_1 $type $body)
         (let $open (gslt:format "fresh {}" (gslt:transform-type $type))
           (str:concat (signature:children (gslt:append $path (LCons $open LNil)) $body) $tail)))
        ((assuming $_3 $body) (str:concat (signature:children (gslt:append $path (LCons assume LNil)) $body) $tail))
        ($test $tail)))))
(= (signature:clauses $terms LNil) "")
(= (signature:clauses $terms (LCons (dinference $name $ctx $ps (judgment $head $args)) $rest))
   (let (some (grule $op $proof $fields $type $repr)) (gslt:find-rule (str:concat "proof:" $name) $terms)
     (gslt:format "(clause {} {} (parameters{}) (inputs{}) (children{}))\n{}"
       $name (signature:head $head) (signature:parameters $ctx)
       (signature:inputs (gslt:context-names $ctx) $fields)
       (signature:children LNil $ps) (signature:clauses $terms $rest))))

; A checked earlier line is available only as an authenticated instance
; supplied for this request. A bare label, a different statement and a
; statement at the wrong binder depth do not match. The application
; spine is consumed by ordinary higher-order application, one binder
; at a time. Closed lines have no spine.
(= (signature:grants $p $live LNil) LNil)
(= (signature:grants $p $live (LCons (djudgment $j $tel $in $obs) $more))
   (let* (($fields (gslt:generic-arguments 0 (gslt:port-types $tel)))
          ($head (signature:head $j))
          ($call (if (gslt:member $j $live) (gslt:format "{}call_{} (@apply $ctx e)" $p $j) $head))
          ($read "(read (grant $auth $label $claim))")
          ($closed (gslt:format "(take (under (e. ({} (\"seen\" $auth $label){})) $k)) {} (tell (= (e. $claim) (e. ({}{})))) (make (* $k))"
                     $call $fields $read $head $fields))
          ($open (gslt:format "(take (under (e. ({} (\"seen\" $auth $label (@apply $args e)){})) $k)) {} (make (apply-grant (e. $claim) $args (e. ({}{})) $k))"
                   $call $fields $read $head $fields))
          ($tail (signature:grants $p $live $more)))
     (LCons ((str:concat "line." $j) $closed) (LCons ((str:concat "instance." $j) $open) $tail))))
; A proof invoking an additional assumption has to show the actual
; assumed judgment at this stack before using its child. A weakened
; parent simply ignores unused proof binders.
(= (signature:guards $p $live $ports LNil) LNil)
(= (signature:guards $p $live $ports (LCons $assumed $more))
   (let* (((some (JudgmentPorts $j $tel $in $out $mode)) (gslt:judgment-ports $assumed $ports))
          ($args (gslt:generic-arguments 0 (gslt:port-types $tel)))
          ($call (gslt:format "{}call_{}" $p $j))
          ($body (gslt:format "(take (under (e. (requires (@apply $ctx e) (@apply $h e) ({}{}))) $k)) (make (under (e. ({} (@apply $ctx e) (@apply $h e){})) $k))"
                    (signature:head $j) $args $call $args)))
     (if (gslt:member $j $live)
         (LCons ((str:concat "check." $j) $body) (signature:guards $p $live $ports $more))
         (signature:guards $p $live $ports $more))))
(= (signature:required $p $live LNil) LNil)
(= (signature:required $p $live (LCons (djudgment $j $tel $in $obs) $more))
   (let* (($fields (gslt:generic-arguments 0 (gslt:port-types $tel)))
          ($call (gslt:format "{}call_{}" $p $j))
          ($body (gslt:format "(take (under (e. ({} (@apply $ctx e) (\"requires\" (@apply $h e) (@apply $fact e) (@apply $proof e)){})) $k)) (make (under (e. (requires (@apply $ctx e) (@apply $h e) (@apply $fact e))) (@ (under (e. ({} (@apply $ctx e) (@apply $proof e){})) $k))))"
                    $call $fields $call $fields))
          ($tail (signature:required $p $live $more)))
     (if (gslt:member $j $live) (LCons ((str:concat "require." $j) $body) $tail) $tail)))
(= (signature:receivers $source $items
       (CheckedJudgments (language $name $types $terms $equations $rules) $forms $ports
                          $goals $laws $ordinary $sig $used $projected))
   (let* (($p (hyp:prefix "Local_" (hyp:labels $items)))
          ($calls (gslt:declaration-bodies (gslt:append $ordinary $laws)))
          ($declared (gslt:append $equations (gslt:append $rules $calls)))
          ($live (hyp:live $used $calls (gslt:asked-edges $declared (gslt:computed-edges $ports))))
          ($prefix (gslt:local-prefix "session." (gslt:transform-rule-names $items)))
          ($apply (gslt:tuple-list (
            ("apply" "(take (apply-grant (e. (x. (@apply $f e x))) (e. (cons (@apply $a e) (@apply $as e))) $want $k)) (make (apply-grant (e. (@apply $f e (@apply $a e))) $as $want $k))")
            ("done" "(take (apply-grant $claim (e. nil) $want $k)) (tell (= $claim $want)) (make (* $k))"))))
          ($heads (gslt:items-of-kind judgment $source))
          ($guards (signature:guards $p $live (gslt:read-judgment-ports LNil $heads) $used))
          ($claims (gslt:append $guards (signature:required $p $live $heads)))
          ($rows (gslt:append $apply (gslt:append $claims (signature:grants $p $live $heads)))))
     (gslt:inference-text (gslt:step-lines $prefix $rows LNil))))

; An equality indexed by a sort parameter may be witnessed using
; definitions from the library being checked. Expose that comparison
; as a proof child. Its private relation has no published grant port.
(= (signature:claims $j LNil) LNil)
(= (signature:claims $j (LCons $item $more))
   (let $body (case $item
      (((proving "=" (tbase (fvar $s)) (tbase (fvar $s)) $l $r)
        (judgment $j (LCons (fvar $s) (LCons $l (LCons $r LNil)))))
       ((opening $hint $type $inside) (opening $hint $type (signature:claims $j $inside)))
       ((assuming $fact $inside) (assuming $fact (signature:claims $j $inside)))
       ($other $other)))
     (LCons $body (signature:claims $j $more))))
(= (signature:expose $j LNil) LNil)
(= (signature:expose $j (LCons (item $o $label $body) $more))
   (let $next (case $body
      (((dinference $name $ctx $ps $head) (dinference $name $ctx (signature:claims $j $ps) $head))
       ($other $other)))
     (LCons (item $o $label $next) (signature:expose $j $more))))

(= (signature:comparison $name)
   (let* (($fields (gslt:tuple-list ("S" "left" "right")))
          ($types (gslt:tuple-list ("Sort" (fvar "S") (fvar "S")))))
     (gslt:new-item proof-test judgment $name (djudgment $name (PortTelescope $fields $types) 3 ordinary))))

; Each submitted intermediate expression must be the whole result of
; one named step. Descent matches both endpoints at once, requiring
; every sibling outside the chosen path to stay equal. Under a binder
; the shared environment carries the same new variable on both sides.
(= (signature:path none) "")
(= (signature:path (some $j))
   (let $rows (gslt:tuple-list (
     ("compare" (gslt:format "(take (under (e. ({} (\"equality\" (@apply $s e) (@apply $x e) (@apply $y e) $edges) (@apply $t e) (@apply $l e) (@apply $r e))) $k)) (tell (= (values $s $x $y) (values $t $l $r))) (make (equality-path $x $edges $y $k))" $j))
     ("done" "(take (equality-path $x nil $y $k)) (tell (= $x $y)) (make (* $k))")
     ("forward" "(take (equality-path $x (edges (forward $name $path $next) $more) $y $k)) (make (equality-edge $name $path $x (e. $next) (@ (equality-path (e. $next) $more $y $k))))")
     ("reverse" "(take (equality-path $x (edges (reverse $name $path $next) $more) $y $k)) (make (equality-edge $name $path (e. $next) $x (@ (equality-path (e. $next) $more $y $k))))")
     ("binder" "(take (equality-edge $name (site 0 $path) (e. (x. (@apply $l e x))) (e. (x. (@apply $r e x))) $k)) (make (equality-edge $name $path (p. (@apply $l (@apply p (e. (x. e))) (@apply p (e. (x. x))))) (p. (@apply $r (@apply p (e. (x. e))) (@apply p (e. (x. x))))) $k))")
    ))
     (gslt:inference-text (gslt:step-lines "proof-path." $rows LNil))))

; Replay receives the claimed sequent as well as the proof. Its
; endpoints can determine implicit fields needed by a substitution.
(= (signature:proof-inputs LNil) LNil)
(= (signature:proof-inputs (LCons (djudgment $j $tel $in $obs) $more))
   (let $order (gslt:list-to-tuple (gslt:range-from 0 (gslt:length (gslt:port-types $tel))))
     (LCons ($j $order) (signature:proof-inputs $more))))
(= (signature:proof-image $lang $source $claims $name $checker $relation)
   (case (gslt:transform-presentation $name $checker ())
     (((Presentation $reading (gvalue $items $exports $origins $collections $notation))
       (let* (($inputs (signature:proof-inputs (gslt:items-of-kind judgment $items)))
              ($checked (gslt:check-declarations $reading $items $inputs)))
         (case $checked
           (((CheckedJudgments $formed $forms $ports $clauses $laws $ordinary $sig $used $projected)
             (case (gslt:transform-theory-observing $reading (gvalue $items $exports $origins $collections $notation) $inputs)
               (((Compiled $rules $frames $text)
                 (let* (($receivers (signature:receivers $source $items $checked))
                        ($rows (signature:clauses (gslt:language-terms $formed) (gslt:items-of-kind inference $claims)))
                        ($header (signature:table $lang $source LNil)))
                   (Typed (str:concat (str:concat $text $receivers) (signature:path $relation)) (str:concat $header $rows))))
                ($other $other))))
            ($bad $bad)))))
      ($failure $failure))))
(= (signature:proofs (language $name $types $ops $eqs $rules) (gvalue $items $ex $os $cs $nt))
   (let $lang (language $name $types $ops $eqs $rules)
     (case (gslt:check-declarations $lang $items LNil)
       (((CheckedJudgments $_ $_1 $_2 $_3 $_4 $_5 $_6 $_7 $_8)
         (let* (($j (gslt:unused-binder-name "equality" (hyp:labels $items)))
                ($claims (if (== $eqs LNil) (signature:expose $j $items) $items))
                ($expose (not (== $claims $items)))
                ($extra (if $expose (LCons (signature:comparison $j) $claims) $claims)))
           (case (gslt:with-proofs (gvalue $extra $ex $os $cs $nt))
             (((Ok $checker) (signature:proof-image $lang $items $claims $name $checker (if $expose (some $j) none)))
              ($problem (gslt:diagnostic $problem))))))
        ($other $other)))))

(= (signature:compile $module $theory $strategy)
   (case (signature:source $module $theory $strategy)
     (((AskedPage $lang (gvalue $items $exports $origins $collections $notation) $chosen LNil)
       (let $value (gvalue $items $exports $origins $collections $notation)
         (if (== $strategy none) (signature:proofs $lang $value)
             (registry:query $lang $value $chosen))))
      ((AskedPage $_ $_1 $_2 (LCons $gap $more)) (Unresolved $gap $more))
      ($other $other))))

; A session layer is an ordinary unary theory application. Resolve
; the argument in its own module scope and retain its meaning instance
; before running the enclosing theory. Its strategy belongs to that
; selected argument, including when both theories add inferences.
(= (signature:source $module $theory (Session $layer $strategy))
   (signature:session actions $module $theory $layer $strategy))
(= (signature:session $view $module $theory $layer $strategy)
   (case (gslt:module-parser)
     (((gslt:parser $parser)
       (let* (($result (signature:layer $view $parser $module $theory $layer $strategy))
              ($_closed (langdef:close-authored-parser $parser)))
         (case $result
           (((gslt:bad $why $where) (gslt:invalid $why $where)) ($other $other)))))
      ($failure $failure))))
(= (signature:layer $view $parser $module $theory $layer $strategy)
   (case (gslt:canonical-file $layer)
     ((none (gslt:bad "no session module" $layer))
      ((some $key)
       (case (gslt:parse-document-file $parser $key)
         (((gslt:parsed-document $document $_blocks)
           (case (gslt:theories-of $parser LNil (genv LNil) $key $document 64)
             (((Scoped $env $scope)
               (case (gslt:entry-of $document "")
                 (((gentry $entry (LCons (eapply $base LNil) LNil))
                   (signature:body $view $parser $env $scope $entry $base $module $theory $strategy))
                  ($other (gslt:bad "a session extends one selected theory" $other)))))
              ($failure $failure))))
          ($bad $bad)))))))
; A caller may supply another copy of the nominal argument module.
; Resolve its own imports and strategy in that case, without consulting
; any declaration from the bundled copy for execution.
(= (signature:argument $parser $env $scope $base $owner $source $document $theory $canonical)
   (if (== $source $owner) (gslt:eval $env (gscope $scope LNil) 0 (eapply $base LNil) 0)
     (case (gslt:theories-of $parser LNil (genv LNil) $source $document 64)
       (((Scoped $map $visible)
         (let $path (gslt:tuple-list (str:split "." $theory))
           (case (gslt:lookup-theory $visible $path)
             (((some (gclosure $canonical $_ $_1 $_2 $_3))
               (gslt:eval $map (gscope $visible LNil) 0 (eapply $path LNil) 0))
              ($other (gslt:bad "a different theory was supplied for the session argument" $canonical))))))
        ($bad $bad)))))
(= (signature:body $view $parser $env $scope $entry $base $module $theory $strategy)
   (case ((gslt:lookup-theory $scope $entry) (gslt:lookup-theory $scope $base) (gslt:canonical-file $module))
     ((((some $outer) (some (gclosure $canonical $params $body $owner $count)) (some $source))
       (if (== $theory (gslt:last-or $base ""))
         (case (gslt:parse-document-file $parser $source)
           (((gslt:parsed-document $document $blocks)
             (case (signature:argument $parser $env $scope $base $owner $source $document $theory $canonical)
               (((Val (gvalue $i $e $o $b $d) $n)
                 (let* (($argument (gvalue $i $e $o $b $d))
                        ($meaning (gslt:last-instance none $i)))
                   (case (gslt:run-closure $env $outer (LCons $argument LNil) $n)
                     (((Val $value $_next)
                       (gslt:apply-view $view (gslt:path-text $entry) $value $blocks $theory $strategy (some $meaning)))
                      ($bad $bad)))))
                ($problem $problem))))
            ($failure $failure)))
         (gslt:bad "the selected theory differs from the session argument" ($base $theory))))
      ($other (gslt:bad "the session application needs a declared theory" ($entry $base))))))
