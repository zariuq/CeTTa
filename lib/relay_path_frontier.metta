; Keep one typed witness for each undominated answer and resource
; demand. This is a compilation for the possible-outcomes observer.
!(import! &self trail)
!(import! &self trail (trace-one Trail))
!(import! &self outcome)
!(import! &self direction (Left Right))
!(import! &self lists (cons List nil))
!(import-as! &self occurs hop)
!(import-as! &self mathematics math)
!(import! &self effects (AskFor Choose Fail Program Return))
!(import! &self results (AllResults))
!(import! &self port)
!(import! &self session)
!(import! &self session (Access PathResult Paths))

; The receiver can check all retained paths without enumerating the
; rejected ones. A proof about these rows alone is not a completeness
; certificate for the compiler.
(: retained-rows (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi p (Program Q R A)
        (Pi paths (List (Ref Trail Q R A E p)) (Ref Paths Q R A)))))))
  (fn Q (fn R (fn A (fn E (fn p (fn paths
    (IndG List (Params (Ref Trail Q R A E p)) (fn xs (Ref Paths Q R A))
      (Cases (Case nil (nil (Ref PathResult Q R A)))
             (Case cons (fn t (fn tail (fn later
               (cons (Ref PathResult Q R A) (Ref trace-one Q R A E p t) later))))))
      (Indices) paths)))))))))
(: RetainedLaw (Definition
  (Pi Q (Sort 0) (Pi R (Pi q Q (Sort 0)) (Pi A (Sort 0)
     (Pi E (Pi q Q (Pi r (App R q) (Sort 0))) (Pi P (Pi x A (Sort 0))
       (Pi p (Program Q R A) (Pi paths (List (Ref Trail Q R A E p))
          (Pi rows (Ref Paths Q R A) (Sort 0)))))))))
  (fn Q (fn R (fn A (fn E (fn P (fn p (fn paths (fn rows
      (Sigma h (Ref AllResults Q R A P p)
          (Id (Ref Paths Q R A) (Ref retained-rows Q R A E p paths) rows))))))))))))

(= (frontier:extend $frame (Effect $trail $take $read $x))
   (case $frame
     (((Used $q $r $proof)
        (let* ((($mode $K $key) $q) ($reply (quote (Input $key $r)))
               ((Demand $ts $rs) (session:access $mode $reply (Demand $take $read)))
               ($linear (sort-atom $ts)))
          (quote (Effect (Pair $r (Pair $proof $trail)) $linear $rs $x))))
      ($side (quote (Effect (Pair $side $trail) $take $read $x))))))

(= (frontier:join $kept $side $next)
   (case ($kept $next)
     ((((Frontier $xs) (Frontier $ys))
        (Frontier (foldl-atom $ys $xs $acc $e
                    (outcome:insert $acc (frontier:extend $side $e)))))
      (((Frontier $xs) $bad) $bad)
      (($bad $other) $bad))))

; Keep a local association between an exposed continuation and its
; frontier. Even repeated replies retain distinct membership evidence
; until the outcome projection is made.
(= (frontier:lookup $cache $p)
   (foldl-atom $cache NotFound $known (Memo $key $value)
      (if (== $key $p) (Hit $value) $known)))
(= (frontier:after $visit $m $session $cache $p)
   (case (frontier:lookup $cache $p)
      (((Hit $value) (Reusing $cache $value))
       (NotFound
         (let $result ($visit $p)
           (Reusing (cons-atom (quote (Memo $p $result)) $cache) $result))))))

(= (frontier:menu $visit $m $session $client $all $rest $i $kept $cache)
   (case $rest
     (((nil $elem) $kept)
      ((cons $elem $reply $tail)
        (let (AskFor $Q $R $A $q $k) $client
          (case (port:continue $m $Q $R $A $q $k $reply)
            (((Answers ((Normal (Program $t $f $a) $next)))
               (let* (((Reusing $extra $entries) (frontier:after $visit $m $session $cache $next))
                      ($proof (hop:path $elem $reply $all $i))
                      ($more (frontier:join $kept (quote (Used $q $reply $proof)) $entries)))
                  (frontier:menu $visit $m $session $client $all $tail (+ 1 $i) $more $extra)))
             ($bad (Unresolved reply))))))
      ($bad (Unresolved menu)))))
(= (frontier:walk $m $session $p)
   (frontier:node (fn child (frontier:walk $m $session child)) $m $session $p))

; The visitor can record checked subproblems as it descends.
(= (frontier:node $visit $m $session $p)
   (case $p
     (((Return $Q $R $A $x) (quote (Frontier ((Effect () () () $x)))))
      ((Fail $Q $R $A) (Frontier ()))
      ((Choose $Q $R $A $l $r)
        (let* (($left ($visit $l))
               ($right (if (== $l $r) $left ($visit $r))))
          (frontier:join (frontier:join (Frontier ()) Left $left) Right $right)))
      ((AskFor $Q $R $A $q $k)
        (case (trail:menu $m $session $q)
          (((Menu $type $xs) (frontier:menu $visit $m $session $p $xs $xs 0 (Frontier ()) ()))
           ($bad $bad))))
      ($bad (Unresolved program)))))

(= (frontier:review $session $effects)
   (frontier:verify $session (map-atom $effects (Effect $trail $take $read $x) $trail)))
(= (frontier:verify (Session $K $R $A $P $menu $client $proof) $paths)
   (let* (($Q (quote (Access $K)))
          ($response (session:response $K $R))
          ($E (trail:evidence $K $R $menu))
          ($T (quote (Ref Trail $Q $response $A $E $client)))
          ($ts (foldl-atom $paths (nil $T) $vs $trail
                  (quote (cons $T $trail $vs))))
          ($program (quote (Ref retained-rows $Q $response $A $E $client $ts))))
     (case (type:normal $program)
       (((Normal $type $rows)
         (let* (($law (quote (Ref RetainedLaw $Q $response $A $E $P $client $ts $rows)))
                ($term (quote (Pair $proof (Refl $rows)))))
           (case (type:check $term $law)
             (((Checked $t) (quote (Plan $rows (Has $term $law))))
              ($bad $bad)))))
        ($bad $bad)))))
(= (frontier:plan $session) (frontier:using (math:freeze) $session))
(= (frontier:using $schema $session)
   (case $session
     (((Session $K $R $A $P $menu $client $proof) (frontier:finite $schema $session))
      ((OpenSession $K $R $A $P $E $client $proof) (Outside menu))
      ($other (Outside session)))))
(= (frontier:finite $schema $session)
   (case (trail:start $schema $session)
     (((TrailCursor $m $original $p ())
       (case (frontier:walk $m $original $p)
          (((Frontier $xs) (frontier:review $original $xs))
           ($bad $bad))))
      ($bad $bad))))

; Supply a previously frozen mathematical module for repeated compilations.
; Proofs are rechecked on use. Only the syntax of the mathematical input,
; including declaration order and all bodies, may justify reuse here.
(= (frontier:plan-in $schema $session)
   (if (== (module:inspect $schema) (math:document ()))
       (frontier:using $schema $session)
       ChangedDeclarations))

(= (frontier:compile $tag $program)
   (case (scope:generalize (quote (For $tag $program)))
      (((Contextual 0 $closed)
         (outcome:project (session:emit $tag (frontier:plan $program))))
       ($open (Outside open)))))
(= (frontier:grant $owner $tag $program)
   (case (frontier:compile $tag $program)
      (((Requires $premise $t) (world:grant $owner (quote (Requires $premise $t))))
       ($bad $bad))))

(= (frontier:compile-in $schema $tag $program)
   (case (scope:generalize (quote (For $tag $program)))
      (((Contextual 0 $closed)
         (outcome:project (session:emit $tag (frontier:plan-in $schema $program))))
       ($open (Outside open)))))
