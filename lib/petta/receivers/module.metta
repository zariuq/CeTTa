; Inspect a self-contained module or ask for one rewrite at a declared
; sort. Only the installed grammar reads text. Parser handles stay here.
!(import! &self (library tcalc_gslt_transport))
!(import! &self (library tcalc))

; Retain the ordered, witnessed edges even when the frontier is incomplete.
(= (page:outgoing $report)
   (case (gslt:reverse (gslt:tuple-list $report))
     (((LCons (outgoing $status (work $n)) $rev)
       (let $edges (gslt:list-to-tuple (gslt:reverse $rev))
         (case $status
           ((complete (Delivered (Complete $edges (work $n))))
            (unfinished (Delivered (Pending $edges unfinished (work $n))))
            (undecided (Delivered (Pending $edges undecided (work $n))))
            (refused (Delivered (Unadmitted subject)))
            ($bad (Outside response))))))
      ($bad (Outside response)))))

(= (page:run $image $sort $input $budget)
   (if (== $budget 0)
       (Delivered (Pending () budget (work 0)))
       (let $profile (format-args "budget={}" ($budget))
         (case $image
           (((Declared $_n $_k $code)
             (let $program (format-args "{}(outgoing {} {})\n" ($code (repr $sort) $input))
               (page:outgoing (tcalc:outcomes $program $profile))))
            ((Compiled $_n $_k $code)
             (page:outgoing (stage:outgoing declared $code "" $sort (parse $input) $profile)))
            ($other (Outside compiler)))))))

; Only a term accepted by the sort-directed compiler can become a goal.
(= (page:subject $language $code $sort $text $budget)
   (case (gslt:pattern-reader)
     (((gslt:reader $parser)
       (let* (($term (gslt:read-term (gslt:reader $parser) $language $text))
              ($_ (langdef:close-authored-parser $parser)))
         (case $term
           (((gslt:invalid $why $where) (Delivered (Malformed term)))
            ($object
             (let $input (gslt:transform-object-at $language (tbase $sort) LNil $object)
               (if (== (get-type $input) String)
                   (page:run $code $sort $input $budget)
                   (Delivered (Unadmitted formation)))))))))
      ($other (Outside reader)))))

(= (page:observe $parser $text $page $language $named Inspect)
   (Delivered (Presented $language)))
; The observer retains source labels and binder positions. For a page
; without that projection, request paths from its Transform program.
(= (page:observe $parser $text $page $language $named (Outgoing $sort $term $budget))
   (let $image (case (gslt:project-module-text $parser $text $page)
                  (((gslt:module-read declared $declared) $declared)
                   ($_ (gslt:compile-declarations $language $named LNil))))
     (case $image
       (((gslt:invalid $why $where) (Delivered (Unadmitted $why)))
        ($code (page:subject $language $code $sort $term $budget))))))

; Inspect imports as syntax only. A module does not grant access to files.
(= (page:select $parser $text $page (gmodule $imports $name $theories $entry) $request)
   (if (== $imports LNil)
       (let $module (gmodule LNil $name $theories $entry)
         (case (gslt:elaborate-entry $parser LNil "in-memory" $module $page)
           (((gslt:theory-value $called $value)
             (case (gslt:transform-presentation $called $value ())
               (((Presentation $lang $named) (page:observe $parser $text $page $lang $named $request))
                ((gslt:invalid $why $detail) (Delivered (Unadmitted $why)))
                ($other (Outside presentation)))))
            ((gslt:bad $problem $at) (Delivered (Unadmitted $problem)))
            ($other (Outside selection)))))
       (Delivered (Unadmitted imports))))

(= (page:read $parser $page $text $request)
   (case (gslt:parse-module-text $parser $text)
     (((gslt:module-read $route (LangDef:AuthoredParseAccepted $l $h1 $h2 ($tree)))
        (case (gslt:decode-document $tree)
          (((gslt:parsed-document $module $blocks) (page:select $parser $text $page $module $request))
           ($bad (Delivered (Malformed declarations))))))
      ((gslt:module-read $other (LangDef:AuthoredParseRejected $g $a $b $byte $expected))
       (Delivered (Malformed syntax $byte)))
      ((gslt:module-read $source (LangDef:AuthoredLexicalRefusedV1 $n $i $j $policy $witness))
       (Delivered (Malformed token)))
      ($failure (Outside reader)))))

(= (page:open $page $text $request)
   (if (and (== (get-type $page) String) (== (get-type $text) String))
       (case (gslt:module-parser)
         (((gslt:parser $parser)
           (let* (($result (page:read $parser $page $text $request))
                  ($_ (langdef:close-authored-parser $parser)))
             $result))
          ($other (Outside reader))))
       (Outside data)))

(: receive (-> Atom Atom %Undefined%))
(= (receive $page $request)
   (case $request
     (((Outgoing $source $sort $text $budget)
       (if (and (== (get-type $sort) String) (== (get-type $text) String))
           (if (== (get-type $budget) Number)
               (if (< $budget 0) (Outside budget)
                   (page:open $page $source (Outgoing $sort $text $budget)))
               (Outside budget))
           (Outside data)))
      ($text (page:open $page $text Inspect)))))
