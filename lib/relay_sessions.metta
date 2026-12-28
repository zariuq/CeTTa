; Compile the complete request tree over a supplied finite response
; menu. Each answer stores its own transcript in request order.
!(import! &self results (AllResults certify-results))
!(import! &self lists (append cons List nil))
!(import! &self effects (AskFor Choose Fail Program Return))

(: Exchanges (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Sort 0)))
  (fn Q (fn R (List (Sigma q Q (App R q)))))))

(: PathResult (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Sort 0))))
  (fn Q (fn R (fn A (Sigma trace (Ref Exchanges Q R) A))))))

(: Paths (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0) (Sort 0))))
  (fn Q (fn R (fn A (List (Ref PathResult Q R A)))))))

(: record-one (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi q Q (Pi r (App R q) (Pi rest (Ref PathResult Q R A) (Ref PathResult Q R A)))))))
  (fn Q (fn R (fn A (fn q (fn r (fn rest
    (Pair (cons (Sigma key Q (App R key)) (Pair q r) (Fst rest)) (Snd rest))))))))))

(: record-answer (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi q Q (Pi r (App R q) (Pi rows (Ref Paths Q R A) (Ref Paths Q R A)))))))
  (fn Q (fn R (fn A (fn q (fn r (fn rows
    (IndG List (Params (Ref PathResult Q R A)) (fn xs (Ref Paths Q R A))
      (Cases
        (Case nil (nil (Ref PathResult Q R A)))
        (Case cons (fn row (fn tail (fn later
          (cons (Ref PathResult Q R A)
             (Ref record-one Q R A q r row)
             later))))))
      (Indices) rows)))))))))

(: paths-at (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
    (Pi q Q (Pi replies (List (App R q))
      (Pi next (Pi r (App R q) (Ref Paths Q R A)) (Ref Paths Q R A)))))))
  (fn Q (fn R (fn A (fn q (fn replies (fn next
    (IndG List (Params (App R q)) (fn xs (Ref Paths Q R A))
      (Cases
        (Case nil (nil (Ref PathResult Q R A)))
        (Case cons (fn r (fn tail (fn later
          (Ref append (Ref PathResult Q R A)
              (Ref record-answer Q R A q r (App next r)) later))))))
      (Indices) replies)))))))))

(: program-paths (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
    (Pi menu (Pi q Q (List (App R q))) (Pi client (Program Q R A) (Ref Paths Q R A))))))
  (fn Q (fn R (fn A (fn menu (fn client
    (IndG Program (Params Q R A) (fn p (Ref Paths Q R A))
      (Cases
        (Case Return (fn x (cons (Ref PathResult Q R A)
           (Pair (nil (Sigma q Q (App R q))) x) (nil (Ref PathResult Q R A)))))
        (Case Fail (nil (Ref PathResult Q R A)))
        (Case Choose (fn l (fn r (fn L (fn B (Ref append (Ref PathResult Q R A) L B))))))
        (Case AskFor (fn q (fn k (fn answers
             (Ref paths-at Q R A q (App menu q) answers))))))
      (Indices) client))))))))

; A read leaves its answering occurrence available. A take consumes
; one. These modes share a key space and a reply family.
(: Access (Inductive 1 (Pi K (Sort 0) (Sort 0))
   (Constructors
     (look (Pi K (Sort 0) (Pi key K (Access K))))
     (spend (Pi K (Sort 0) (Pi key K (Access K)))))))

(: key-of (Definition (Pi K (Sort 0) (Pi question (Access K) K))
  (fn K (fn question
    (IndG Access (Params K) (fn q K)
      (Cases (Case look (fn key key)) (Case spend (fn key key)))
      (Indices) question)))))

; A plan states both a property of all returns (not only those offered
; by the finite menu) and the precise table for the chosen projection.
(: PathLaw (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi P (Pi x A (Sort 0)) (Pi menu (Pi q Q (List (App R q)))
       (Pi client (Program Q R A) (Pi rows (Ref Paths Q R A) (Sort 0))))))))
  (fn Q (fn R (fn A (fn P (fn menu (fn client (fn rows
     (Sigma safe (Ref AllResults Q R A P client)
         (Id (Ref Paths Q R A) (Ref program-paths Q R A menu client) rows)))))))))))
(= (session:response $K $R)
   (quote (fn q (App (Ann (Pi i $K (Sort 0)) $R) (Ref key-of $K q)))))
(= (session:options $K $R $menu)
   (quote (fn q (App (Ann (Pi i $K (List (App (Ann (Pi x $K (Sort 0)) $R) i))) $menu)
                 (Ref key-of $K q)))))

; A session gives the key type, its reply family, the answer type,
; the policy, the reply menu, the program and the universal reason.
(= (session:plan (Session $K $R $A $P $menu $client $proof))
   (let* (($Q (quote (Access $K)))
          ($responses (session:response $K $R))
          ($options (session:options $K $R $menu))
          ($table (quote (Ref program-paths $Q $responses $A $options $client))))
      (case (type:normal $table)
        (((Normal $type $rows)
            (let* (($law (quote (Ref PathLaw $Q $responses $A $P $options $client $rows)))
                   ($w (quote (Pair $proof (Refl $rows)))))
               (case (type:check $w $law)
                 (((Checked $T) (quote (Plan $rows (Has $w $law))))
                  ($other $other)))))
         ($other $other)))))
(= (session:plan (OpenSession $K $R $A $P $E $client $proof)) (Outside menu))

; A read can be served by a later take of that reply. A read after
; the last take needs a separate, persistent occurrence. Thus the
; choice of requirements goes backwards through the transcript.
(= (session:present $x $xs)
   (foldl-atom $xs False $yes $y (or $yes (== $x $y))))

(= (session:access $mode $item (Demand $take $read))
   (case $mode
      ((spend (Demand (cons-atom $item $take) $read))
       (look (if (or (session:present $item $take) (session:present $item $read))
                 (Demand $take $read)
                 (Demand $take (cons-atom $item $read))))
       ($other (Outside access)))))
(= (session:requirements $tag $trace)
   (case $trace
     (((nil $type) (Demand () ()))
      ((cons $type (Pair ($mode $K $key) $answer) $rest)
        (case (session:requirements $tag $rest)
          (((Demand $take $read)
           (session:access $mode (quote (Reply $tag $key $answer)) (Demand $take $read)))
           ($bad $bad))))
      ($other (Outside trace)))))

; Preserve the path position in the published fact. Equal values
; reached via two branches remain separate alternatives.
(= (session:row $tag $i $steps $answer)
   (case (session:requirements $tag $steps)
     (((Demand $linear $hold)
       (let* (($title (str:string->symbol (format-args "route-{}" ($i))))
              ($take (cons-atom take (cons-atom (quote (Start $tag)) $linear)))
              ($read (cons-atom read $hold)))
          (quote (transform $title $take $read (make (Returned $tag $i $answer))))))
      ($bad $bad))))

(= (session:rules $tag $i $paths)
   (case $paths
     (((nil $type) (Rules ()))
      ((cons $type (Pair $trace $answer) $rest)
       (case (session:row $tag $i $trace $answer)
         (((Outside $why) (Outside $why))
          ($rule (case (session:rules $tag (+ 1 $i) $rest)
            (((Rules $rs) (Rules (cons-atom $rule $rs)))
             ($other $other)))))))
      ($other (Outside paths)))))

(= (session:emit $tag $plan)
   (case $plan
     (((Plan $paths $premise)
        (case (session:rules $tag 0 $paths)
          (((Rules ()) NoListedPath)
           ((Rules $rules)
             (let $body (cons-atom (quote (step one)) $rules)
               (quote (Requires $premise (Transform $body (observe Returned))))))
           ($bad $bad))))
      ($bad $bad))))

(= (session:compile $tag $program)
   (case (scope:generalize (quote (For $tag $program)))
     (((Contextual 0 $closed) (session:emit $tag (session:plan $program)))
      ($open (Outside open)))))
(= (session:grant $owner $tag $program)
   (case (session:compile $tag $program)
     (((Requires $premise $rule) (world:grant $owner (quote (Requires $premise $rule))))
      ($bad $bad))))

; A client can elect to publish its reasons. This second policy checks
; the same predicate at the first projection of every enriched return.
(: attached-reasons (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi P (Pi x A (Sort 0)) (Pi p (Program Q R A)
        (Pi h (Ref AllResults Q R A P p)
          (Ref AllResults Q R (Sigma x A (App P x)) (fn pair (App P (Fst pair)))
              (Ref certify-results Q R A P p h))))))))
  (fn Q (fn R (fn A (fn P (fn p
    (IndG Program (Params Q R A)
      (fn s (Pi h (Ref AllResults Q R A P s)
         (Ref AllResults Q R (Sigma x A (App P x)) (fn pair (App P (Fst pair)))
           (Ref certify-results Q R A P s h))))
      (Cases
        (Case Return (fn x (fn h h)))
        (Case Fail (fn h ()))
        (Case Choose (fn l (fn r (fn L (fn B (fn h
          (Pair (App L (Fst h)) (App B (Snd h)))))))))
        (Case AskFor (fn q (fn k (fn proofs (fn h
          (fn reply (App (App proofs reply) (App h reply)))))))))
      (Indices) p))))))))

(= (session:with-reasons (Session $K $R $A $P $menu $client $proof))
   (session:attach Session $K $R $A $P $menu $client $proof))
(= (session:with-reasons (OpenSession $K $R $A $P $E $client $proof))
   (session:attach OpenSession $K $R $A $P $E $client $proof))
(= (session:attach $mode $K $R $A $P $domain $client $proof)
   (let* (($Q (quote (Access $K)))
          ($responses (session:response $K $R))
          ($property (quote (Ann (Pi a $A (Sort 0)) $P))))
     (quote ($mode $K $R
       (Sigma a $A (App $property a))
       (fn pair (App $property (Fst pair)))
       $domain
       (Ref certify-results $Q $responses $A $P $client $proof)
       (Ref attached-reasons $Q $responses $A $P $client $proof)))))
