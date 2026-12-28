; Two readings of one term. The presentation supplies derivation data.
; The frozen mathematics module checks uses in its own signature.
; Native conversion compares both endpoints; it does not claim that a
; particular one-step reduction or derivation is unique.
!(import! &self theory)
!(import! &self relay (reverse))
!(import-as! &self mathematics math)

(= (judgment:use $m $t $a)
   (math:review $m (quote (type:check $t $a))))
(= (judgment:read $m $claim)
   (case $claim
     (((has $t $a) (judgment:use $m $t $a))
      ((checks $t $a) (judgment:use $m $t $a))
      ((agrees $a $x $y) (math:review $m (quote (type:equal $a $x $y))))
      ((computes $t $v $a)
        (Conversion (judgment:use $m $t $a) (judgment:use $m $v $a)
                    (math:review $m (quote (type:equal $a $t $v)))))
      ($other (Outside judgment)))))
(= (judgment:compare $m $claim $budget)
   (if (theory:closed $claim)
     (let* (($native (judgment:read $m $claim))
            ($proof (theory:explain Dependent $claim $budget)))
        (quote (Readings $claim $proof $native)))
     (Outside open)))
(= (judgment:replay $m $claim $article $budget)
   (if (and (theory:closed $claim) (theory:closed $article))
      (let* (($native (judgment:read $m $claim))
             ($proof (theory:evidence Dependent $claim $article $budget)))
         (quote (Readings $claim $proof $native)))
      (Outside open)))

; Read the receiver's full annotation before comparing with the rules.
; The proof is for the written question, including inserted arguments
; and recursors. A convertible replacement still has a different question.
(= (judgment:written $m $source $budget)
   (judgment:read-written $m $source Discover $budget))
(= (judgment:replay-written $m $source $proof $budget)
   (judgment:read-written $m $source (Replay $proof) $budget))
(= (judgment:read-written $m $source $mode $budget)
   (case $source
     (((Has $t $a)
       (judgment:request-written $m $source (quote (type:check $t $a)) $mode $budget))
      ((Agrees $a $x $y)
       (judgment:request-written $m $source (quote (type:equal $a $x $y)) $mode $budget))
      ($bad (Outside source)))))

(= (judgment:request-written $m $source $query $mode $budget)
   (let* (($review (math:reviewer $m))
          (($fuel $check)
            (case $budget
              (((Levels $n $r $c $p) ($n (union-atom $query (quote ((Levels $r $c $p))))))
               ($n (quote ($n $query)))))))
     (case (App $review $check)
       (((Judged $key $q $verdict)
          (case ($source $verdict)
            ((((Has $t $a) (Checked $type))
               (judgment:prove-written $key $source $mode $fuel
                 (judgment:annotation $review $key $a $t)))
             (((Agrees $a $x $y) (Equal $type))
               (judgment:prove-written $key $source $mode $fuel
                 (judgment:both $review $key $a $x $y)))
             ($bad (SourceRefused (quote (Judged $key $q $verdict)))))))
        ($bad (SourceRefused $bad))))))

(= (judgment:annotation $review $key $a $t)
   (case (App $review (quote (type:elaborate (Ann $a $t))))
     (((Judged $id $ask (Elaborated $normal (Ann $b $u)))
        (if (== $id $key) (quote (Has $u $b)) ChangedSignature))
      ($bad (ElaborationRefused $bad)))))

; Ask for the same written type on both sides. A coincidence of normal
; forms cannot substitute an article at another source question.
(= (judgment:both $review $key $a $x $y)
   (case (judgment:annotation $review $key $a $x)
     (((Has $u $b)
        (case (judgment:annotation $review $key $a $y)
          (((Has $v $c)
             (if (== $b $c) (quote (Agrees $b $u $v)) DifferentAnnotations))
           ($bad $bad))))
      ($bad $bad))))

(= (judgment:prove-written $key $source $mode $fuel $explicit)
   (case $explicit
     (((Has $u $b)
       (judgment:finish-written $key $source $mode $fuel $explicit (quote (checks $u $b))))
      ((Agrees $b $u $v)
       (judgment:finish-written $key $source $mode $fuel $explicit (quote (agrees $b $u $v))))
      ($bad $bad))))
(= (judgment:finish-written $key $source $mode $fuel $explicit $goal)
   (case $mode
     ((Inspect (quote (Reading $key $explicit)))
      ($action
       (case (judgment:written-proof $goal $action $fuel)
         (((Proved $proof) (quote (Written $key $source $explicit $proof)))
          ($bad $bad)))))))
(= (judgment:written-proof $goal Discover $budget)
   (case (theory:request ExplicitPaths $goal $budget (Shared Discover))
     (((Derived ExplicitPaths $asked $proof)
       (judgment:written-proof $goal (Replay $proof) $budget))
      ($bad $bad))))
(= (judgment:written-proof $goal (Replay $proof) $budget)
   (case (theory:replay ExplicitPaths $goal $proof $budget)
     (((Checked ExplicitPaths) (quote (Proved $proof)))
      ($bad $bad))))

; A written inclusion is a request to elaborate, not a conversion
; between the source proof and its image. Replay the insertion at its
; own conclusion. The smaller display term has to pass both readers.
(= (judgment:expand $m $source $budget) (judgment:paths $m $source $budget Routes))
(= (judgment:explicit $m $source $budget) (judgment:paths $m $source $budget Terms))

(= (judgment:paths $m (Has $t $a) $budget $mode)
   (case (judgment:use $m $t $a)
     (((Judged $key $query (Checked $type))
       (case (theory:candidates ExplicitPaths (quote (elaborate $t $a)) $budget)
         (((Candidates $proofs)
           (if (== $mode Routes)
             (let $article (reflect $proofs)
                (judgment:display $m $key $t $a $budget $article))
             (let $terms (map-atom $proofs $article
                (case (judgment:display $m $key $t $a $budget $article)
                  (((Expansion $id $request $inserted $evidence $short) $short)
                   ($other $other))))
               (reflect (unique-atom $terms)))))
          ($other $other))))
      ($other (SourceRefused $other)))))

(= (judgment:display $m $key $t $a $budget $article)
   (case (theory:checked-output ExplicitPaths (quote (elaborate $t $a)) $article $budget)
     (((Derived ExplicitPaths (elaborate $src $target $u) $proof)
       (case (math:review $m (quote (type:normal (Ann $a $u))))
         (((Judged $id $ask (Normal $ty $v))
           (case (judgment:use $m $v $a)
             (((Judged $final $q (Checked $result))
               (case (theory:check ExplicitPaths (quote (checks $v $a)) $budget)
                 (((Checked ExplicitPaths)
                   (if (and (== $id $key) (== $final $key))
                     (quote (Expansion $key (Has $t $a) (Has $u $a) $proof (Has $v $a)))
                     ChangedSignature))
                  ($other (DisplayRefused $other)))))
              ($other (DisplayRefused $other)))))
          ($other (NormalizationRefused $other)))))
      ($other $other))))

; A path can occur in an argument AND in the requested type. Keep
; both ends of this change visible. The entry points take a frozen
; module, not a purported native verdict.
(= (judgment:translate $m $source $budget)
   (judgment:translation $m $source Discover $budget))
(= (judgment:translate-one $m $source $budget)
   (judgment:translation $m $source Select $budget))
(= (judgment:check-translation $m $source $target $article $budget)
   (judgment:translation $m $source (Replay $target $article) $budget))

(= (judgment:translation $m $source $mode $budget)
   (case $source
     (((Has $t $a) (judgment:cross $m $t $a $mode $budget))
      ($other (Outside source)))))

(= (judgment:cross $m $t $a $mode $budget)
   (let $review (math:reviewer $m)
     (case (App $review (quote (type:check $t $a)))
       (((Judged $key $query (Checked $type))
         (case (judgment:route $t $a $mode $budget)
           (((Derived ExplicitPaths (translate $src $from $u $b) $proof)
             (case (App $review (quote (type:check $u $b)))
               (((Judged $id $ask (Checked $result))
                 (if (== $id $key)
                   (quote (Translation $key (Has $t $a) (Has $u $b) $proof))
                   ChangedSignature))
                ($other (TargetRefused $other)))))
            ($bad $bad))))
        ($bad (SourceRefused $bad))))))

(= (judgment:route $t $a $mode $budget)
   (judgment:derive ExplicitPaths (quote (translate $t $a)) $mode $budget))

(= (judgment:derive $theory $inputs Discover $budget)
   (theory:propose $theory $inputs $budget))
(= (judgment:derive $theory $inputs Select $budget)
   (theory:select $theory $inputs $budget))
(= (judgment:derive $theory $inputs SelectShared $budget)
   (theory:select-shared $theory $inputs $budget))
(= (judgment:derive $theory $inputs (Replay $target $proof) $budget)
   (case $target
     (((Has $u $b)
       (let $goal (union-atom $inputs (quote ($u $b)))
         (case (theory:replay $theory $goal $proof $budget)
           (((Checked $name) (quote (Derived $name $goal $proof)))
            ($bad $bad)))))
      ($other (Outside target)))))

; A course is evidence for the accepted prefix, not its stopping
; reason. The receiving module supplies the latter, even on replay.
(= (judgment:course $m $f $args $budget)
   (judgment:read-course $m $f $args Find $budget))
(= (judgment:replay-course $m $f $args $article $budget)
   (judgment:read-course $m $f $args (quote (Replay $article)) $budget))

(= (judgment:fields $xs)
   (foldl-atom (reverse $xs) NoFields $tail $x (quote (Field $x $tail))))

(= (judgment:domain (Input $x $A)) $A)
(= (judgment:domain (Opened $x $P))
   (let (Children ((Contextual 0 Pi) (Contextual 0 $A) $_body))
       (scope:view (Contextual 0 $P))
     $A))

(= (judgment:read-course $m $f $args $mode $budget)
   (judgment:with-course $m $f $args $mode
     (fn key (fn claim (fn action (judgment:course-proof $m claim action $budget))))))

; Observation and evidence are separate. A suspended suffix remains
; a current observation, never part of a portable typing claim.
(= (judgment:inspect-course $review $head $xs)
   (case (App $review (quote (type:spine $head $xs)))
     (((Judged $key $query (Spine $path $T $why))
       (let* (($ds (map-atom $path $step (judgment:domain $step)))
              ($used (map-atom $path ($kind $x $info) $x))
              ($status (if (== $why Done) Done
                        (let $left (foldl-atom $path $xs $rest $_ (cdr-atom $rest))
                          (quote (Stopped $why $left))))))
          (quote (Observed $key (Course $head $used $ds $T) $status))))
      ($other (SourceRefused $other)))))

(= (judgment:with-course $m $f $args $mode $prove)
   (case (scope:generalize (quote ($f $args $mode)))
     (((Contextual 0 ($head $xs $action))
       (case (judgment:inspect-course (math:reviewer $m) $head $xs)
         (((Observed $key $claim $status)
            (case (App (App (App $prove $key) $claim) $action)
              (((Proved $article)
                (let $review (quote (Reviewed $key $claim $article))
                  (case $status
                    ((Done $review)
                     ((Stopped $why $left) (quote (Stopped $why $left $review)))))))
               ($other $other))))
          ($bad $bad))))
      ($open (Outside open)))))

(= (judgment:course-proof $m (Course $f $used $ds $T) Find $budget)
   (let* (($args (judgment:fields $used)) ($expected (judgment:fields $ds)))
     (case (theory:select-shared ExplicitPaths (quote (course $f $args)) $budget)
       (((Derived ExplicitPaths (course $g $xs $domains $U) $article)
          (if (== $domains $expected)
            (if (== $T $U) (quote (Proved $article))
              (judgment:bridge $m $T $U $article Find $budget))
            (quote (Different ($expected $T) ($domains $U)))))
        ($bad $bad)))))

(= (judgment:course-proof $m (Course $f $used $ds $T) (Replay $article) $budget)
   (let* (($args (judgment:fields $used)) ($expected (judgment:fields $ds))
          ((Target $U $proof $mode)
           (case $article
             (((Contract $t $p $step) (quote (Target $t $p (Replay $step))))
              ($other (quote (Target $T $other Exact)))))))
     (case (theory:replay ExplicitPaths (quote (course $f $args $expected $U)) $proof $budget)
       (((Checked ExplicitPaths)
         (if (== $mode Exact) (quote (Proved $proof))
           (judgment:bridge $m $T $U $proof $mode $budget)))
        ($bad $bad)))))

; A native motive application can be one contraction away from the
; authored result. Keep both types. The step must have an article at
; the receiver's actual universe and both ends must compare there.
(= (judgment:bridge $m $T $U $proof $mode $budget)
   (let $review (math:reviewer $m)
     (case (App $review (quote (type:infer $T)))
       (((Judged $id $ask (Typed (Sort $i)))
          (case (App $review (quote (type:equal (Sort $i) $T $U)))
            (((Judged $key $query (Equal (Sort $i)))
              (let $goal (quote (computes $T $U (Sort $i)))
                (judgment:contract $goal $U $proof $mode $budget)))
             ($bad (ComparisonRefused $bad)))))
        ($bad (FormationRefused $bad))))))

(= (judgment:contract $goal $U $proof Find $budget)
   (case (theory:derive ExplicitPaths $goal $budget)
     (((Derived ExplicitPaths $question $step)
        (judgment:contract $goal $U $proof (quote (Replay $step)) $budget))
      ($bad $bad))))

(= (judgment:contract $goal $U $proof (Replay $step) $budget)
   (case (theory:replay ExplicitPaths $goal $step $budget)
     (((Checked ExplicitPaths) (quote (Proved (Contract $U $proof $step))))
      ($bad $bad))))
