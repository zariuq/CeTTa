; A profile selects both the input grammar and the generated proof rules.
; A receiver takes only terms. It never runs code supplied with a proof.
!(import! &self syntax)
!(import! &self theory)
!(import! &self guest)

; An application in a claim is part of the statement. Reducing it before
; submission would ask the proof to justify a different term.
(: checker:arguments (AbtSignature checker:receive (Fields page request) Bind0))
(: (Strategy checker:receive) (seq page))

(= (checker:image $name)
   (if (not (theory:closed $name)) (Outside open)
     (if (foldl-atom (checker:names) False $ok $page (or $ok (== $page $name)))
       (let $program (foldl-atom (checker:blocks $name) "" $s $k
                         (str:concat $s (checker:block $k)))
         (Image $name $program))
       (Outside theory))))

(= (checker:open $name)
   (case (checker:image $name)
     (((Image $page $program)
       (case (syntax:goals $page)
         (((Ready $prepare)
           (Ready (fn request (checker:submit $page $program $prepare request))))
          ($bad $bad))))
      ($bad $bad))))

; Only a completed search with no outstanding work can give a verdict.
(= (checker:run $page $image $prepare $request $limit)
   (case ($prepare $request)
     (((Goal $name $job)
       (if (== $name $page)
         (case (guest:replies $image (Goal $page $job) $limit)
           (((Report () (Unproved $n) (Withheld 0) (Waiting 0))
             (if (> $n 0) (NotDerived $page) (Outside response)))
            ((Report ($one) (Unproved $n) (Withheld 0) (Waiting 0)) (Reply $one))
            ((Report $many $failed $held $waiting) (Outside selection))
            ($other $other)))
         (Outside theory)))
      ($other $other))))

(= (checker:judge $page $image $prepare $claim $limit)
   (case (checker:run $page $image $prepare (quote (For $claim $limit)) $limit)
     (((Reply (accepted)) (Checked $page))
      ((Reply $other) (Outside response))
      ($other $other))))

; Re-read the returned fields as Relay terms, then check the proposed
; statement with the same proof at the receiver's original boundary.
(= (checker:recover $page $image $prepare $inputs $limit)
   (case (checker:run $page $image $prepare (quote (Infer $inputs $limit)) $limit)
     (((Reply $row)
       (if (== (car-atom $row) answer)
         (let* (($fields (map-atom (cdr-atom $row) $x (theory:read-result $x)))
                ($claim (union-atom $inputs $fields)))
           (case (checker:judge $page $image $prepare $claim $limit)
             (((Checked $name) (quote (Inferred $name $claim)))
              ((NotDerived $name) (Outside readback))
              ($other $other))))
         (Outside response)))
      ($other $other))))

(= (checker:submit $page $image $prepare $request)
   (case $request
     (((For $claim $limit) (checker:judge $page $image $prepare $claim $limit))
      ((Infer $inputs $limit) (checker:recover $page $image $prepare $inputs $limit))
      ($other (Outside request)))))

(= (checker:receive $name $request)
   (case (checker:open $name)
     (((Ready $send) ($send $request))
      ($bad $bad))))
(= (checker:check $name $claim $limit)
   (checker:receive $name (quote (For $claim $limit))))
(= (checker:infer $name $inputs $limit)
   (checker:receive $name (quote (Infer $inputs $limit))))
