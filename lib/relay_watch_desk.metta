; The watch's report is local to the selected models. A desk asks in
; its own vocabulary whether to investigate a missing job. Neg is the
; negated query. A refutation is evidence for review, not for resending.
!(import! &self relay_prover)
!(import! &self relay_evidence)

(= (watch:order $owner)
   (quote ((Review 2) (Wire 1) (Local 1) ($owner 0) (Missing 0) (Delivered 0))))
(= (watch:document (Under $owner $depth $count $observed))
   (let* (($s (new-space))
          ($_ (add-atom $s (quote (Equation translate (Wire $x) (Local $x)))))
          ($_ (add-atom $s (RecordFor inbox (Under $owner $depth $count $observed))))
          ($_ (add-atom $s (quote (Pos inbox (Review (Local $owner) (Local $observed))))))
          ($_ (add-atom $s (quote (Neg question (Review (Wire $owner) (Wire Missing)))))))
      $s))

; Forget rewrite order only for the dependency observer. Both rewriting
; orders still refer to the same inbox event and the same translation.
(= (desk:support (Start $sign $source $claim)) (Given $source))
(= (desk:support (Rewrite $prior $law $orient $pos $a $b $after))
   (Via $law (desk:support $prior)))
(= (desk:support (Close $a $b)) (Both (desk:support $a) (desk:support $b)))
(= (desk:compare $s $sig $a $b)
   (if (and (== (sp:verify $s $sig $a) Accepted) (== (sp:verify $s $sig $b) Accepted))
     (let* (($alternatives (Either (desk:support $a) (desk:support $b)))
            ($needed (ev:minimal $alternatives)))
       (Routes (not (== $a $b)) $needed
               (ev:count $alternatives (inbox question translate))
               (ev:count $alternatives (inbox question))))
     Unconfirmed))

; Reminders repeat a report; they are not new observations.
(= (desk:remind $report) (amb (From timer $report) (desk:remind $report)))
(= (desk:stream $report) (amb (desk:remind $report) (From contributor $report)))

; A local desk has two review appointments. A task may read the same
; finding as another task but they may not spend the same appointment.
(= (desk:assign $world $report $job)
   (world:grant $world
     (quote (Transform ((step one)
          (rule mark (read (Finding $report)) (take (Slot)) (make (Assigned $job))))
        (observe Assigned)))))

; Check the intended conclusion, not just some contradiction in this
; Space. The handoff includes the observer's original resolution.
(= (desk:origin (Start $sign $source $claim)) (Start $sign $source $claim))
(= (desk:origin (Rewrite $prior $law $orient $pos $a $b $after)) (desk:origin $prior))

(= (desk:publish $s $report $proof)
   (if (sp:closed ($report $proof))
     (case $report
       (((Under $id $d $n Missing)
          (if (== (sp:verify $s (watch:order $id) $proof) Accepted)
            (let* (((Close $a $b) $proof)
                   ($p (Start Pos inbox (Review (Local $id) (Local Missing))))
                   ($q (Start Neg question (Review (Wire $id) (Wire Missing)))))
               (if (and (== (desk:origin $a) $p)
                        (and (== (desk:origin $b) $q)
                             (sp:parent $s RecordFor inbox $report)))
                  (world:new ((Finding $report) (Slot) (Slot)))
                  DifferentQuestion))
            NotVerified))
        ($other NoInvestigation)))
     (Unresolved handoff)))

; The same binder can name a single estimate or a fresh draw at
; every use. The two projections must be read from ONE actual offer.
!(import! &self relay_language)
(= (desk:language)
   (quote (Language Estimates
     ((Binders Terms (AbtSignatures
        (AbtNames (SymbolPrefix "?"))
        (AbtSignature With (Fields pat body) (BindPattern pat (Scope body)))
        (AbtSignature Consult (Fields fn arg) Bind0)))
      (Demand Consult (seq fn))
      (Rewrite open (Consult (With ?p (ctx $body ?p)) $arg) (run (ctx $body $arg)))
      (Rewrite depth (Detail (Offer $d $n $fee)) $d)
      (Rewrite due (Price (Offer $d $n $fee)) $fee)))))

(= (desk:estimates $plans)
   (let* (($items (map-atom $plans (Plan $d $n $price $how $proof) (Offer $d $n $price)))
          ($draw (cons-atom amb $items)))
       (quote (Consult (With ?plan (Estimate (Detail ?plan) (Price ?plan))) $draw))))

; Compare bags. A price without its proof is only a display, even if
; the estimates match. Keep the original plans and their evidence.
(= (desk:aligned $plans $offers)
   (let $expected (map-atom $plans (Plan $d $n $fee $via $pf) (Estimate $d $fee))
     (if (== (sort-atom $expected) (sort-atom $offers)) $plans
       (Unresolved display))))
