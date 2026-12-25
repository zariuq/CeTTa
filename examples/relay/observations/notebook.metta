; One plan changes the question. Each step consumes an object from the
; previous one. Only the agent's test memory is small; the plans are not.
!(import! &self why)
!(import! &self observed-evidence (prove-typed))
!(import-as! &self clauses cl)
!(import-as! &self saturation gc)
!(import-as! &self model-reading reading)
!(import-as! &self observed-types obs)
!(import! &self observed-types (typed?))
!(import-as! &self finite-memory mem)
!(import! &self observe)
!(include "plan_world.metta")

; Can I safely run the two parts concurrently? Discover a real exception.
!(bind! &trial (typed? (plans) hurry Consented Consented))
!(bind! &original (let (Except $x gives $y) &trial $x))
!(bind! &hasty (let (Except $x gives $y) &trial $y))
!(let (Except $x gives $y) &trial (Counterexample $x $y))
!(prove-typed (plans) careful Consented Consented)
!(prove-typed (plans) hurry Consented Consented)

; Retain safety under all future constructor contexts. No deletion of
; source data is needed to test what could be answered without it.
!(bind! &safe (mem:question v1 (plans) (Consented)))
!(bind! &memory (mem:propose &safe))
!(mem:replay &safe &memory)
!(bind! &state (let (Image $q $reps $raw $map $small $pairs) &memory (mem:at $small &hasty)))
!(let (Image $q $reps $raw $map $small $pairs) &memory
   (Stored &state (mem:read $small Consented &state) (obs:told $pairs 0 1)))

; Did the plan ask at all? The witness tells us which experiment is missing.
; The policy is a Relay program, not another controller in the evaluator.
; Reuse if the question is already admitted. Otherwise extend just this
; observation family, then ask which part of the old source is missing.
(= (ask-more $world $old $packet $state $test $revision)
   (case (mem:replay $old $packet)
     (((Verified $size $checks)
       (let (Image (Observe $r $sig $see $ls $family) $names $raw $p $small $pairs) $packet
         (case (mem:read $small $test $state)
           (((Answer $bit) (Existing $bit))
            ($other (let $q (mem:question $revision $world
                                (cl:append $family (cons-atom $test ())))
                      (Refine $q (mem:propose $q))))))))
      ($bad $bad))))
!(ask-more (plans) &safe &memory &state Consented v2)
!(bind! &decision (ask-more (plans) &safe &memory &state Asks v2))
!(bind! &both (let (Refine $q $p) &decision $q))
!(bind! &full (let (Refine $q $p) &decision $p))
!(bind! &missing (mem:revise &safe &memory &both &full &state Forgotten))
!(let $need &missing $need)
!(mem:revise &safe &memory &both &full &state (Saved &hasty))
!(bind! &lit (let (NeedSource $a $b (By $c $p)) &missing
                (let $t (obs:plug $c &hasty) (quote (Pos ($p $t))))))
!(bind! &named (observe:using &both &full &lit))
!(bind! &witness (reading:start &named 0 0))
!(observe:replay &named &witness 0)
!(observe:using &safe &memory &lit)

; Turn the observed answer into a question, not an axiom. With only
; equations on constructors the source need not assign Asks this meaning.
!(bind! &challenge (observe:challenge &named &witness))
!(bind! &blank (let (Reading $r $s $xs () (In (Model $n $op $pred)) $l) &named
    (Model $n $op (map-atom $pred ($p $bits)
        (let $zeros (map-atom $bits $bit False) (quote ($p $zeros)))))))
!(observe:replay &challenge (Evidence &challenge (Counter &blank)) 0)

; An explicit assumption changes the task. This small agent treats a
; reported ask as a premise p(a), from which it may infer a review q(a).
; The report is linked to the plan in the revision, not a global fact.
(= (intake $q $packet)
   (case (observe:replay $q $packet 0)
     (((Checked (InModel True)) (Report $q (quote (((Pos (p a)))))))
      ($else NoReport))))
!(bind! &sig (quote (Signature ((a 0)) ((p 1) (q 1)))))
!(bind! &policy (quote (((Neg (p $x)) (Pos (q $x))))))
!(bind! &current (let (Report $link $facts) (intake &named &witness)
     (observe:ask (SeenAt $link) &sig (cl:append $facts &policy) () Entails (Pos (q a)))))

; Search and proof production are independently resumable.
; The policy prefers the implication at slot 1 if it is still pending.
; No new inference is licensed by scheduling it before a lighter job.
(= (policy-first $round $jobs)
   (foldl-atom $jobs (gc:lightest $round $jobs) $best (Job $i $weight)
     (if (== $i 1) (Job $i $weight) $best)))
!(let $agenda (quote ((Job 2 2) (Job 1 4)))
   (Choices (policy-first 1 $agenda) (gc:lightest 1 $agenda)))
!(bind! &frontier (reading:start &current 1 0))
!(let (Pending $q (Search $state)) &frontier (Paused search))
!(bind! &lines (reading:resume-with &current &frontier policy-first 10 0))
!(let (Pending $q (Seal $ls)) &lines (Paused seal (size-atom $ls)))
!(bind! &proof (reading:resume &current &lines 0 3000000))
!(let (Supports $q $tree) (why:inspect &current &proof 3000000) (Because $tree))
!(bind! &after (observe:ask retired &sig &policy () Entails (Pos (q a))))
!(observe:replay &after &proof 3000000)
!(let (Needs $missing $more) (why:revise &current &proof &after (Gone 0) 3000000)
    (let (Undetermined $q) (reading:resume &after $more 10 3000000)
      (Reopen $missing)))

; With the report withdrawn there are now two lawful answers.
(= (remaining $value)
   (let* (($m (Model 1 ((a (0))) ((p (False)) (q ($value)))))
          ($q (observe:ask retired &sig &policy () (In $m) (Pos (q a)))))
     (observe:replay $q (reading:start $q 0 0) 0)))
!(remaining True)
!(remaining False)
