; Optional storage for the statement reader. The first pass collects a
; conservative last line for each decimal number. Only the ordinary reader
; parses records, validates their order, and submits judgments.
!(bind! &statement:index-input (new-state false))
!(bind! &statement:rows (new-state none))
!(bind! &statement:row-error (new-state none))
!(bind! &statement:cut-at (new-state 0))
!(bind! &statement:interval (new-state 65536))

(= (statement:prepare-rows $source $to)
   (let* (($_clear (change-state! &statement:rows none))
          ($_reset (change-state! &statement:row-error none)))
     (if (get-state &statement:index-input)
         (case ($source $to)
           ((((File $path) Session)
             (case (fs:metadata $path follow)
               (((fs:info regular $_size $_identity) (statement:index-file $path))
                ($_ true))))
            ($_ true)))
         true)))

(= (statement:index-file $path)
   (let* (($s (get-state &checker:session))
          ($scan (fs:with-open-read $path (statement:scan-rows $s))))
     (case $scan
       ((stored (let* (($_cut (change-state! &statement:cut-at (get-state &statement:interval)))
                       ($_use (change-state! &statement:rows $s)))
                  true))
        ($_ true)))))

(= (statement:scan-rows $s $file)
   (case (fs:read-chunk $file 1048576)
     (((fs:chunk $text $_at)
       (case (tcalc:input $s (scan $text))
         ((stored (statement:scan-rows $s $file)) ($_ unavailable))))
      ((fs:end $_at) (tcalc:input $s (finish)))
      ($_ unavailable))))

; A failed storage operation has no logical meaning. Remember it even
; if it occurs inside an optional query whose result is discarded.
(= (statement:row-failure)
   (let $_failed (change-state! &statement:row-error (InputRows (get-state &statement:line)))
     (empty)))
(= (statement:store-row $n $e)
   (case (get-state &statement:rows)
     ((none (add-atom &statement:terms (Term $n $e)))
      ($s (case (tcalc:input $s (put $n $e))
            ((stored true)
             (external (add-atom &statement:terms (Term $n $e)))
             ($_ (statement:row-failure))))))))

(= (statement:read-row $n)
   (case (get-state &statement:rows)
     ((none (match &statement:terms (Term $n $e) $e))
      ($s (case (tcalc:input $s (at $n))
            (((row $e) $e)
             (external (match &statement:terms (Term $n $e) $e))
             ($_ (statement:row-failure))))))))

; A type or constructor can be inspected long after its own declaration
; without another literal occurrence of the number of its type.
(= (statement:retain-row $n)
   (case (get-state &statement:rows)
     ((none true) ($s (case (tcalc:input $s (keep $n))
                        ((stored true) ($_ (statement:row-failure))))))))

; Cut only between complete declarations. A sparse source can still
; store rows densely, but its labels need not coincide with positions.
(= (statement:cut-rows $count)
   (case (get-state &statement:rows)
     ((none true)
      ($s (if (or (< $count (get-state &statement:cut-at)) (get-state &statement:sparse)) true
              (let* (($line (get-state &statement:line)) ($drop (tcalc:input $s (cut $line)))
                     ($_dropped (statement:release-batch $s $drop))
                     ($_next (change-state! &statement:cut-at (+ $count (get-state &statement:interval)))))
                true))))))
(= (statement:release-batch $s $drop)
   (case $drop
     ((() true)
      ((Error $_call $_why) (statement:row-failure))
      ($_ (case (checker:release ie $drop)
            ((true (let $more (tcalc:input $s (more)) (statement:release-batch $s $more)))
             ($_ (statement:row-failure))))))))

; Publishing a theorem or opaque constant retains its statement. The
; temporary chain which paired that statement with its body need not
; keep the submitted proof reachable. No externally visible row is reused.
(= (statement:forget-body $kind $m $ps)
   (if (or (== $kind "Proved") (== $kind "Hidden"))
       (case (get-state &statement:rows)
         ((none true)
          ($_ (let $numbers (statement:chain-numbers $m $ps)
                (case (checker:release made $numbers)
                  ((true true) ($_ (statement:row-failure))))))))
       true))
(= (statement:chain-numbers $m $ps)
   (case $ps
     ((() ($m))
      ((cons $_p $more)
       (let* (($n (- $m 1)) ($earlier (statement:chain-numbers $n $more)))
         (cons $m $earlier))))))
