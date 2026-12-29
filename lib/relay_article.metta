; Interpret a replayed proof in premise order, including repeated uses
; of a shared premise and assumptions under native binders.
!(import! &self relay (reverse))
!(import! &self theory)
!(import-as! &self evidence ev)

; The declaration order is installed with the checking page. It is
; also the order of the operations in its source theory.
(= (article:rules $name)
   (case (theory:proof-family $name)
     (((For $source $labels) $labels)
      ($other
       (case (theory:proof-layout $name)
         (((ProofLayout $target $layout)
           (let (For $owner $labels) (theory:proof-family $target) $labels))
          ($bad (Outside theory))))))))

; For a proof-input page, fold the very proof that was supplied. The
; generated layout separates data fields from children. Merely naming a
; rule in an object term does not make it part of the proof.
(= (article:input-fold $page $term $step)
   (if (== (get-metatype $term) Symbol)
       ($step (Assumption $term) ())
       (let ($op $args) (decons-atom $term)
         (if (== (get-metatype $op) Symbol)
            (article:input-fold $page (car-atom $args) $step)
            (let* (((Site $label $skip $count) (theory:proof-site $page $op))
                   ($children (map-atom (range-atom $skip (+ $skip $count)) $i
                     (article:input-fold $page (index-atom $args $i) $step))))
              ($step $label $children))))))

(= (article:input-rules $label $children)
   (let $more (foldl-atom $children () $acc $child
                 (foldl-atom (reverse $child) $acc $seen $name (ev:insert $seen $name)))
      (case $label (((Assumption $local) $more) ($rule (ev:insert $more $rule))))))

(= (article:read $name $claim $proof $budget $step)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $ok)
       (case (theory:open-proof $proof)
         (((ByProof $page ($head $term) $values) (article:input-fold $page $term $step))
          ($bad (Rejected article)))))
      ($other $other))))

(= (article:used $label $children)
   (Rules (article:input-rules $label (map-atom $children (Rules $rules) $rules))))

(= (article:usage $name $claim $proof $budget)
   (article:read $name $claim $proof $budget article:used))

; Size counts occurrences, including each use of a local hypothesis.
(= (article:count $label $children)
   (foldl-atom $children 1 $n $k (+ $n $k)))

(= (article:size $receipt)
   (case (theory:open-proof $receipt)
     (((ByProof $page ($head $term) $values)
       (article:input-fold $page $term article:count))
      ($bad (Rejected article)))))

; A misspelled exclusion is not an empty policy. A blocked article
; does not decide whether some different proof could meet the policy.
(= (article:excluding $name $claim $proof $budget $without)
   (if (and (theory:closed $without) (== (get-metatype $without) Expression))
     (case (article:usage $name $claim $proof $budget)
       (((Rules $used)
          (if (or (== $without ()) (ev:subset $without (article:rules $name)))
            (let $conflicts (filter-atom $used $rule (ev:has $without $rule))
              (if (== $conflicts ()) (Reviewed $name $used) (Blocked $name $conflicts)))
            (Outside rule-list)))
        ($other $other)))
     (Outside rule-list)))

(= (article:publish-input $target $claim $head $witness $budget)
   (let* (($modes (theory:records (theory:modes $target)))
          ($row (theory:question-mode $modes (quote ($head $witness)) True))
          ($sort (index-atom (index-atom $row 4) 1)))
     (case (theory:field-at $target () $sort $witness)
       ((Invalid (Rejected proof-term))
        ($raw (article:verify $target $claim (theory:read-result $raw) $budget))))))

(= (article:published $name)
   (case (theory:proof-layout $name)
     (((ProofLayout $target $layout)
       (if (theory:member $target (theory:checkers)) (ProofLayout $target $layout) None))
      ($other None))))

; A single elaboration may still name helpers in a definition's body.
; Keep the first reading and its type. Expand transparent references in
; the same Space until another pass leaves the syntax unchanged. Bound
; this work independently of the subsequent proof search.
(= (article:expand $sp $type $first $term $left)
   (if (<= $left 0) (Pending expansion)
     (case (in $sp (type:elaborate $term))
       (((Elaborated $T $next)
         (if (== $type $T)
           (if (== $term $next)
             (case (in $sp (type:equal $type $first $next))
               (((Equal $ok) (quote (has $next $type)))
                ($other $other)))
             (article:expand $sp $type $first $next (- $left 1)))
           (Outside changed-type)))
        ($other $other)))))

; This constructs a question. Only the chosen page can certify it.
(= (article:question $sp $source $passes)
   (if (<= $passes 0) (Pending expansion)
     (case (in $sp (type:elaborate $source))
       (((Elaborated $type $term)
         (article:expand $sp $type $term $term (- $passes 1)))
        ($other $other)))))

(= (article:certify $name $claim $budget)
   (article:publish $name $claim Explain $budget))

; The sender supplies a term. The receiving page decides which proof,
; if any, certifies its elaborated judgment.
(: article:arguments (AbtSignatures
   (AbtSignature article:derive (Fields page term passes budget) Bind0)
   (AbtSignature article:receive (Fields page request) Bind0)))
(: (Strategy article:derive) (seq page passes budget))
(: (Strategy article:receive) (seq page))
(= (article:derive $name $term $passes $budget)
   (case (article:question &self $term $passes)
     (((has $body $type) (article:certify $name (quote (has $body $type)) $budget))
      ($other $other))))

(= (article:receive $name $request)
   (case $request
     (((Derive $term $passes $budget) (article:derive $name $term $passes $budget))
      ((Certify $claim $budget) (article:certify $name $claim $budget))
      ($other (Outside request)))))

(= (article:export $name $claim $proof $budget)
   (article:publish $name $claim (quote (Instances $proof)) $budget))

; A proposed term has no authority until the generated checker accepts
; it at the original conclusion, including all of the caller's inputs.
(= (article:publish $name $claim Explain $budget)
   (case (article:published $name)
     (((ProofLayout $target $layout)
       (case (theory:derive $name $claim $budget)
         (((Derived $source $q (ByProof $page ($head $witness) $values))
           (article:publish-input $target $claim $head $witness $budget))
          ($bad $bad))))
      ($other (Outside proof-layout)))))

; Export the witness that passed replay at the submitted endpoint.
(= (article:publish $name $claim (Instances $proof) $budget)
   (case (article:published $name)
     (((ProofLayout $target $layout)
       (case (theory:evidence $name $claim $proof $budget)
         (((Evidence $n $goal $article (ProofFields ($head $witness) $values))
           (article:publish-input $target $claim $head $witness $budget))
          ($bad $bad))))
      ($other (Outside proof-layout)))))

(= (article:verify $target $claim $term $budget)
   (let* ((($op $args) (decons-atom $claim))
          ($full (cons-atom $op (cons-atom $term $args))))
     (case (theory:check $target $full $budget)
       (((Checked $ok) (quote (Certified $target $full)))
        ((NotDerived $no) (Rejected proof-term))
        ($bad $bad)))))
