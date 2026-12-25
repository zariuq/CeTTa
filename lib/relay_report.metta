!(import! &self diagnose)
!(import! &self diagnose (bright dark dim Identifies ImpossibleTest
                          Investigation lit ProfileBit ReadingBit unlisted))
!(import! &self policy)
!(import! &self policy (approve Clearance explain pass stopped Vote))
!(import! &self care)
!(import! &self formation (kernel:review-in))
!(import! &self direction (Direction Left Right))
!(import! &self lists (cons List nil))
!(import-as! &self mathematics math)
!(import! &self inspect)
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self adaptive)

; A forecast includes choices and observations in their actual order.
; It uses the proposed model as a pure handler, never an instrument.
(: Finding (Inductive 0 (Sort 0)
   (Constructors (inconclusive Finding)
                 (conclusion (Pi i Nat Finding))
                 (selected (Pi d Direction (Pi rest Finding Finding)))
                 (sampled (Pi q Nat (Pi v (ReadingBit q) (Pi rest Finding Finding)))))))
(: Strategy (Definition (Sort 0)
   (Pi left (Ref Investigation) (Pi right (Ref Investigation) Direction))))
(: Model (Definition (Sort 0) (Pi q Nat ProfileBit)))
(: forecast (Definition
  (Pi profile (Ref Model) (Pi strategy (Ref Strategy) (Pi p (Ref Investigation) Finding)))
  (fn profile (fn strategy (fn p
    (IndG Program (Params Nat (fn i (ReadingBit i)) Nat)
      (fn code Finding)
      (Cases
        (Case Return (fn a (conclusion a)))
        (Case Fail inconclusive)
        (Case Choose (fn l (fn r (fn L (fn R
           (IndG Direction (Params) (fn d Finding)
             (Cases (Case Left (selected Left L)) (Case Right (selected Right R)))
             (Indices) (App (App strategy l) r)))))))
        (Case AskFor (fn q (fn k (fn answers
           (IndG ProfileBit (Params) (fn b Finding)
             (Cases (Case unlisted inconclusive)
                    (Case dim (sampled q (dark q) (App answers (dark q))))
                    (Case lit (sampled q (bright q) (App answers (bright q)))))
             (Indices) (App profile q)))))))
      (Indices) p))))))

; All catalogue rows must be identifiable under either decision.
; Index by position, not by the contents of the row.
(: Covers (Definition
  (Pi rows (List (Ref Model)) (Pi p (Ref Investigation) (Pi budget Nat (Sort 0))))
  (fn rows (fn p (fn budget
    (App (IndG List (Params (Ref Model)) (fn xs (Pi index Nat (Sort 0)))
           (Cases (Case nil (fn index Unit))
                  (Case cons (fn model (fn tail (fn rest (fn index
                    (Sigma here (Ref Identifies model index p budget)
                                (App rest (succ index)))))))))
           (Indices) rows) zero))))))

; A forecast needs a model that is actually in the catalogue. Even a
; client returning without asking cannot report a nonexistent row.
(: Candidate (Inductive 0 (Sort 0)
     (Constructors (outside Candidate) (candidate (Pi profile (Ref Model) Candidate)))))
(: lookupModel (Definition
  (Pi rows (List (Ref Model)) (Pi i Nat Candidate))
  (fn rows
    (IndG List (Params (Ref Model)) (fn xs (Pi index Nat Candidate))
      (Cases (Case nil (fn i outside))
             (Case cons (fn model (fn tail (fn rest (fn i
                (IndG Nat (Params) (fn n Candidate)
                  (Cases (Case zero (candidate model))
                         (Case succ (fn n (fn ih (App rest n)))))
                  (Indices) i)))))))
      (Indices) rows))))

(: Predicts (Definition
  (Pi rows (List (Ref Model)) (Pi p (Ref Investigation)
    (Pi strategy (Ref Strategy) (Pi trace Finding (Pi index Nat (Sort 0))))))
  (fn rows (fn p (fn strategy (fn trace (fn index
    (IndG Candidate (Params) (fn entry (Sort 0))
      (Cases (Case outside ImpossibleTest)
             (Case candidate (fn model (Id Finding (Ref forecast model strategy p) trace))))
      (Indices) (Ref lookupModel rows index)))))))))

(: Certification (Inductive 3
   (Pi rows (List (Ref Model)) (Pi p (Ref Investigation) (Pi budget Nat (Sort 0))))
   (Constructors
     (certified (Pi rows (List (Ref Model)) (Pi p (Ref Investigation) (Pi budget Nat
        (Pi all (Ref Covers rows p budget) (Certification rows p budget)))))))))

; One judgement for an actual request, not three unrelated flags.
(: Publishable (Definition
  (Pi rows (List (Ref Model)) (Pi p (Ref Investigation) (Pi budget Nat
   (Pi strategy (Ref Strategy) (Pi trace Finding (Pi index Nat
     (Pi gates (List (Pi s Finding Vote)) (Sort 1))))))))
  (fn rows (fn p (fn budget (fn strategy (fn trace (fn index (fn gates
    (Sigma all (Certification rows p budget)
      (Sigma predicted (Ref Predicts rows p strategy trace index)
                       (Ref Clearance Finding trace gates))))))))))))

(= (report:catalog $rows)
   (foldl-atom (inspect:reverse $rows) (quote (nil (Ref Model))) $tail $row
     (let $world (diagnose:profile $row)
       (quote (cons (Ref Model) $world $tail)))))

(= (report:trace $events $result)
   (foldl-atom (inspect:reverse $events) (quote (conclusion $result)) $tail $entry
     (case $entry
       (((Chose $i $d) (quote (selected $d $tail)))
        ((Observed (Consult $i () dialogue $q) $who $raw $T $value)
            (quote (sampled $q $raw $tail)))
        ($bad InvalidTrace)))))

; Infer the dependent tuple of requirements in one question.
; A reconstructed proof is still checked against the receiving type.
(= (report:derive $m $rows $program $bound)
   (case (diagnose:validate $rows $bound)
     (((Columns $n)
        (let* (($xs (report:catalog $rows))
               ($budget (diagnose:nat $bound))
               ($claim (quote (Ref Covers $xs $program $budget))))
          (case (module:query $m (quote (type:normal $claim)))
            (((Answers ((Normal (Sort 0) $T)))
               (case (diagnose:witness $T)
                 ((NoWitness NoCoverageWitness)
                  ($body (quote (CandidateProof (certified $xs $program $budget $body)))))))
             ($other (quote (NotJudged $other)))))))
      ($bad $bad))))

(= (report:basis $m $rows $program $bound $mode)
   (case $mode
     ((Derive (report:derive $m $rows $program $bound))
      ((CandidateProof $proof)
        (case (diagnose:validate $rows $bound)
          (((Columns $n) $mode)
           ($bad $bad))))
      ($other BadBasis))))

(= (report:proof $covered $trace $gates)
    (quote (Pair $covered (Pair (Refl $trace)
                    (Ref approve Finding $trace $gates (Refl pass))))))

; Before sending anything, replay the submitted syntax in the requested
; module, check the selected directions and construct the joint claim.
; The participant names are not erased from the submission.
(= (report:prepare $m $submission $mode)
   (case $submission
      (((StudyReport $rows $program $bound $strategy $events $gates)
         (case (adaptive:audit $m $program $events $strategy)
           (((Replayed $i)
              (case (report:basis $m $rows $program $bound $mode)
                (((CandidateProof $ready)
                    (report:assemble $m $submission $i $ready))
                 ($other $other))))
            ($other (quote (NotReplayed $other))))))
       ($other BadReport))))

(= (report:assemble $m $submission $i $covered)
   (let (StudyReport $rows $program $bound $strategy $events $gates) $submission
     (let* (($matrix (report:catalog $rows))
            ($trace (report:trace $events $i))
            ($depth (diagnose:nat $bound))
            ($goal (quote (Ref Publishable $matrix $program $depth $strategy $trace $i $gates)))
            ($proof (report:proof $covered $trace $gates)))
        (report:check $m $submission $i $proof $goal))))

(= (report:check $m $submission $i $proof $goal)
   (case (module:query $m (quote (type:check $proof $goal)))
      (((Answers ((Checked $T)))
         (case (math:stamp $m)
           (((Signature $s)
             (quote (Reviewed (Edition $s $submission $i) (Has $proof $goal))))
            ($other $other))))
       ((Answers ((Rejected $why $q))) (report:why $m $proof $goal $why))
       ($other (quote (NotJudged $other))))))

; Diagnose a rejected bundle in the same immutable interpretation.
; A refusal of a particular proof does not disprove the goal.
(= (report:why $m (Pair $covered $checks)
       (Ref Publishable $xs $p $budget $rank $trace $i $gs) $why)
   (case (module:query $m (quote (type:normal (Ref explain Finding $trace $gs))))
     (((Answers ((Normal $T (stopped $C $x $gates $reason))))
        (Blocked (policy:position $reason)))
      ($other
       (case (module:query $m (quote (type:check $covered (Certification $xs $p $budget))))
          (((Answers ((Checked $type)))
             (case (module:query $m (quote (type:check (Refl $trace)
                                            (Ref Predicts $xs $p $rank $trace $i))))
               (((Answers ((Rejected $cause $query))) (NotPredicted $i))
                ($unknown (NotEstablished $why)))))
           ($unknown (NotCertified $why))))))))

; The independent reviewer receives exactly the goal reconstructed from
; the report. Only a host-selected service should be used here.
(= (report:compare $service $authority $m $submission $mode)
   (case (report:prepare $m $submission $mode)
     (((Reviewed $edition $proof)
        (kernel:review-in $service $authority $m (cons-atom $proof ())))
      ($other $other))))

; Each contributor votes once on the complete record, including repeats.
; The separate reviewer may not be a contributor or share an address.
(= (report:panel $m $submission $mode $members)
   (case (report:prepare $m $submission $mode)
     (((Reviewed $edition $premise)
        (let (StudyReport $rows $program $bound $rank $events $gates) $submission
          (case (report:roster $events $members)
            (((Panel $names)
               (report:session $m $edition $premise $members $names))
             ($bad $bad)))))
      ($other $other))))

(= (report:roster $events $members)
   (let $people (foldl-atom $events () $names $e
        (case $e
          (((Observed $site $who $raw $type $value)
              (if (care:member $who $names) $names (cons-atom $who $names)))
           ($choice $names))))
     (if (and (care:symbols $people) (not (care:member Referee $people)))
       (let $need (cons-atom Referee $people)
         (if (care:addressed $need $members) (quote (Panel $need)) InvalidRoster))
       InvalidContributor)))

; The commissioned rule consumes all the approvals in one firing.
; The public notice contains a reference, not the underlying readings.
(= (report:session $m (Edition $s $submitted $i) $premise $members $names)
   (let* (($edition (quote (Edition $s $submitted $i)))
          ($source (quote (Source (Record $edition))))
          ($text (source:write atoms $source)))
     (case $text
       (((Unreadable $why) (NotRecorded $why))
        ($body
         (let* (($ref (sha256 $body))
                ($seed (quote ((Waiting $ref))))
                ($facts (foldl-atom $names $seed $xs $id
                          (cons-atom (quote (Invited $id)) $xs)))
                ($w (world:recorded $facts))
                ($inputs (foldl-atom $names (quote ((take (Waiting $ref)))) $xs $id
                            (cons-atom (quote (take (Agree $id))) $xs)))
                ($all (cons-atom , $inputs))
                ($rule (quote (Requires $premise (Rule $all (Published $ref $i))))))
           (report:issue $m $w $rule $edition $members)))))))

; Compare declarations before delegating. The live premise check on
; the rule binds its authority to this issuing declaration revision.
(= (report:issue $m $w $rule $edition $members)
   (case (module:query $m (quote (type:declarations)))
     (((Answers ($ds))
       (if (== (type:declarations) $ds)
          (let $grant (world:grant $w $rule)
            (case $grant
              (((NativeHandle "relay-grant" $id)
                 (let* (($rights (map-atom $members (To $i $address)
                                (care:card $w $i $address $edition)))
                        ($lock (world:seal $w)))
                   (if (== $lock sealed)
                      (quote (Session $w $grant $rights))
                      NotSealed)))
               ($other (quote (NoGrant $other))))))
          DifferentSignature))
      ($bad (quote (NoSignature $bad))))))

; A trusted referee can require separate replay before using its
; own vote. Reconstruct the claim, never accept a submitted receipt.
(= (report:referee $service $authority $key $card $m $submission $mode)
   (case $card
     (((Card Referee $yes $no $stop)
        (case (report:prepare $m $submission $mode)
          (((Reviewed $edition $proof)
             (case (kernel:review-in $service $authority $m (cons-atom $proof ()))
               (((Audited $reader ((Receipt $digest KernelTranslated)))
                  (let $vote (care:reply $key $card Yes $edition)
                    (quote (ComparedReport $reader $digest $vote))))
                ($other (quote (NoVote $other))))))
           ($bad (quote (NoVote $bad))))))
      ($other NotReferee))))
