!(import! &self relay_saturation)

; A clausal tableau. Every open branch owns its matrix. Focusing on
; L or C splits a model into the case satisfying L and the case satisfying C.
; The original row remains available in either case. New rows come last.
(= (tab:dual (Pos $atom)) (Neg $atom))
(= (tab:dual (Neg $atom)) (Pos $atom))
(= (tab:in $xs $i)
   (if (cl:arity $i) (< $i (size-atom $xs)) False))
(= (tab:branches $matrix $i)
   (if (tab:in $matrix $i)
      (let $row (index-atom $matrix $i)
        (if (> (size-atom $row) 1)
          (let ($lit $rest) (decons-atom $row)
             (Children (cl:append $matrix (($lit))) (cl:append $matrix ($rest))))
          Invalid))
      Invalid))

; A ground connection trace consumes the first agenda entry. Only its
; children receive the extended ancestor path. A repeated literal loses
; just the selected occurrence.
(= (tab:jobs $row $path) (map-atom $row $lit (Job $lit $path)))
(= (tab:erase $row $target)
   (let ($x $tail) (decons-atom $row)
     (if (== $x $target) $tail (cons-atom $x (tab:erase $tail $target)))))
(= (tab:connect $m $todo $trace)
   (if (== $trace ()) (== $todo ())
     (if (== $todo ()) False
       (let* ((((Job $lit $path) $siblings) (decons-atom $todo))
              (($action $later) (decons-atom $trace))
              ($dual (tab:dual $lit)))
         (case $action
           (((Reduce $i)
               (if (tab:in $path $i)
                  (if (== (index-atom $path $i) $dual)
                    (tab:connect $m $siblings $later) False)
                  False))
            ((Extend $i)
               (if (tab:in $m $i)
                 (let $row (index-atom $m $i)
                   (if (gc:contains $row $dual)
                      (let $children (tab:jobs (tab:erase $row $dual) (cons-atom $lit $path))
                        (tab:connect $m (cl:append $children $siblings) $later))
                      False))
                 False))
            ($bad False)))))))

(= (tab:connection $m $start $trace)
   (if (and (tab:in $m $start) (cl:sequence $trace))
       (tab:connect $m (tab:jobs (index-atom $m $start) ()) $trace) False))

; A cut in this preorder program leaves the exact outstanding matrices.
; A queue entry or an answer from a search routine cannot close a branch.
(= (tab:step $sig $front $action)
   (case $front
     (((Branches $todo)
       (if (== $todo ()) (Rejected trailing)
         (let ($m $others) (decons-atom $todo)
           (case $action
             (((Split $i)
                (case (tab:branches $m $i)
                  (((Children $l $r) (Branches (cons-atom $l (cons-atom $r $others))))
                   ($bad (Rejected split)))))
              ((Connection $start $trace)
                (if (tab:connection $m $start $trace)
                   (Branches $others) (Rejected connection)))
              ((Saturation $lines)
                (if (== (check:refutation $sig $m $lines) Accepted)
                   (Branches $others) (Rejected saturation)))
              ($bad (Rejected action)))))))
      ($stop $stop))))

(= (tab:replay $sig $matrix $actions)
   (if (and (sp:closed ($matrix $actions)) (and (cl:sequence $actions)
            (check:valid-input $sig $matrix)))
      (let $result (foldl-atom $actions (Branches ($matrix)) $front $step
                         (tab:step $sig $front $step))
         (case $result
           (((Branches ()) (Established (Inconsistent $sig $matrix) (Tableau $actions) Classical))
            ((Branches $open) (Unfinished $open))
            ($bad $bad))))
      (Rejected matrix)))
