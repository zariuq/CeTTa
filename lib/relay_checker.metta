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

; Both observations start with the receiver's own grammar and image.
(= (checker:request $page $image $prepare $request $limit $observation)
   (case ($prepare $request)
     (((Goal $name $job)
       (if (== $name $page)
         (if (== $observation Whole)
           (guest:replies $image (Goal $page $job) $limit)
           (guest:frontier $image (Goal $page $job) $limit $observation))
         (Outside theory)))
      ($other $other))))

; Keep one decision rule for whole and interrupted searches. Even
; a single visible reply is provisional while another arm is waiting.
(= (checker:decision $page $report)
   (case $report
     (((Report () (Unproved $n) (Withheld 0) (Waiting 0))
        (if (> $n 0) (NotDerived $page) (Outside response)))
      ((Report ($one) (Unproved $n) (Withheld 0) (Waiting 0)) (Reply $one))
      ((Report $many $failed (Withheld 0) (Waiting 0)) (Outside selection))
      ((Report $many $failed $held $waiting) (Pending $held $waiting))
      ($other $other))))

(= (checker:verdict $page $result)
   (case $result
     (((Reply (accepted)) (Checked $page))
      ((Reply $other) (Outside response))
      ($other $other))))

(= (checker:judge $page $image $prepare $claim $limit)
   (let $result (checker:request $page $image $prepare (quote (For $claim $limit)) $limit Whole)
     (checker:verdict $page (checker:decision $page $result))))

; Re-read the returned fields as Relay terms. The statement remains
; private until a fresh request with the original proof checks it.
(= (checker:readback $inputs $result)
   (case $result
     (((Reply $row)
       (if (== (car-atom $row) answer)
         (let $fields (map-atom (cdr-atom $row) $x (theory:read-result $x))
           (Candidate (union-atom $inputs $fields)))
         (Outside response)))
      ($other $other))))

(= (checker:confirmed $claim $verdict)
   (case $verdict
     (((Checked $name) (quote (Inferred $name $claim)))
      ((NotDerived $name) (Outside readback))
      ($other $other))))

(= (checker:recover $page $image $prepare $inputs $limit)
   (let $result (checker:request $page $image $prepare (quote (Infer $inputs $limit)) $limit Whole)
     (case (checker:readback $inputs (checker:decision $page $result))
       (((Candidate $claim)
         (checker:confirmed $claim (checker:judge $page $image $prepare $claim $limit)))
        ($other $other)))))

; A visit advances only the current search. On completing inference
; the caller receives a new reader for the closed claim, before its
; first firing. Callers cannot supply a report to the continuation.
(= (checker:review $page $phase $reader $finish)
   (case $reader
     (((NativeHandle "relay-proof-work" $id)
        (Reviewing $phase (fn request (checker:advance $page $reader $finish request))))
      ($other $other))))

(= (checker:advance $page $reader $finish $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       ((Close (work:cancel $reader))
        (View (work:view $reader))
        ((Visit $n)
         (let $result (guest:visit $reader $n)
           (case $result
             (((Report $rows $bad $held $waiting)
               (let $_ (work:cancel $reader)
                 ($finish (checker:decision $page $result))))
              ((Pending $states $used $cycle) (let $_ (work:cancel $reader) $result))
              ($other $other)))))
        ($other (Outside request))))))

(= (checker:replay $page $image $prepare $inputs $limit $mode $result)
   (case (checker:readback $inputs $result)
     (((Candidate $claim)
        (let $job (checker:request $page $image $prepare (quote (For $claim $limit)) $limit $mode)
           (checker:review $page Replay $job
             (fn reply (checker:confirmed $claim (checker:verdict $page reply))))))
      ($other $other))))

(= (checker:begin-review $page $image $prepare $question $mode)
   (if (not (or (== $mode Outcomes) (== $mode Probes))) (Outside observation)
     (case $question
       (((For $claim $limit)
          (let $job (checker:request $page $image $prepare $question $limit $mode)
            (checker:review $page Check $job (fn reply (checker:verdict $page reply)))))
        ((Infer $inputs $limit)
          (let $job (checker:request $page $image $prepare $question $limit $mode)
            (checker:review $page Infer $job
               (fn reply (checker:replay $page $image $prepare $inputs $limit $mode reply)))))
        ($other (Outside request))))))

; Compare a requested edition with the receiver's own compiled
; rules, declarations and modes. This optional guard only selects a
; destination. The nested request still has to pass every check.
(= (checker:edition $page $image)
   (let* (($rules (sha256 $image))
          ($decls (sha256 (theory:text $page)))
          ($modes (sha256 (theory:modes $page))))
     (quote (Checker $page (GuestRules $rules) (Declarations $decls) (Modes $modes)))))

; Check the envelope before matching. An open command would otherwise
; unify with the first compatible choice of operation.
(= (checker:submit $page $image $prepare $request)
   (if (not (theory:closed $request)) (Outside open)
     (case $request
       ((Edition (checker:edition $page $image))
        ((At $edition $question)
          (if (== $edition (checker:edition $page $image))
             (checker:dispatch $page $image $prepare $question)
             (Outside revision)))
        ($other (checker:dispatch $page $image $prepare $other))))))

(= (checker:dispatch $page $image $prepare $request)
   (case $request
     (((Review $question $mode) (checker:begin-review $page $image $prepare $question $mode))
      ((Search ($action $terms $limit))
        (checker:request $page $image $prepare (quote ($action $terms $limit)) $limit Outcomes))
      ((Search ($action $terms $limit) Probes)
        (checker:request $page $image $prepare (quote ($action $terms $limit)) $limit Probes))
      ((For $claim $limit) (checker:judge $page $image $prepare $claim $limit))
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
