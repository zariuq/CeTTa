!(import! &self relay_refinement)

; A typed binder exposes its declared domain even when the unfinished
; body still has equations to solve. Other heads synthesize a Pi type.
(= (tactic:domain $term)
   (case $term
     (((fn x $domain (ctx $body x)) (Domain $domain))
      ($computed (case (type:infer $computed)
         (((Typed (Pi x $domain (ctx $body x))) (Domain $domain))
          ($other (Unavailable $other))))))))

(= (tactic:telescope $ports $edits $partial $target $equations)
   (if (== $ports ()) (Complete $partial $target $equations)
     (let ($key $tail) (decons-atom $ports)
       (case (tactic:domain $partial)
         (((Domain $domain)
            (case (refine:lookup $edits $key)
              ((Missing (Need $key $domain $tail $partial $target $equations))
               ((Found $term)
                 (case (type:check $term $domain)
                   (((Checked $seen)
                      (let $next (refine:open $partial $term)
                        (tactic:telescope $tail $edits $next $target $equations)))
                    ($why (Blocked $key $why))))))))
          ($why (Blocked $key $why)))))))

; Inspect every explicit port. Port references are display data only.
; The reader never treats them as terms supplied by a contributor.
(= (tactic:ports $ports $edits $term)
   (if (== $ports ()) ()
     (let ($key $tail) (decons-atom $ports)
       (case (tactic:domain $term)
         (((Domain $domain)
            (let* (($entry (refine:lookup $edits $key))
                   ($arg (refine:display $key $entry))
                   ($next (refine:open $term $arg))
                   ($rest (tactic:ports $tail $edits $next)))
               (cons-atom (PortInfo $key $domain $entry) $rest)))
          ($why ((Deferred $ports $why))))))))

(= (tactic:inspect $task $team)
   (case (refine:collect $task $team)
      (((Partial $done)
         (case $task
           (((Request $world $ports (Dependent $fn $goal))
               (Goals (tactic:ports $ports $done $fn) ()))
            ((Request $world $ports (SubjectTo (Dependent $fn $goal) $eqs))
               (Goals (tactic:ports $ports $done $fn) $eqs))
            ($other (Unavailable telescope)))))
       ($other $other))))

; A later reflexivity proof suggests the value of an earlier endpoint.
; Recheck the proposal in the entire plan, including all other uses.
(= (tactic:suggest $task $team $author)
   (let* (((Goals $ports $_eqs) (tactic:inspect $task $team))
          ($entry (superpose $ports))
          ((PortInfo $proof (Id $type $a $b) (Found (Refl $v))) $entry)
          ((Port $k) (amb $a $b))
          (True (gc:contains $ports (PortInfo $k $type Missing))))
      (refine:propose (refine:fork $task $author) $k $v)))

(= (tactic:focus $task $team)
   (case (refine:collect $task $team)
     (((Partial $edits)
       (case $task
         (((Request $world $ports (Dependent $fn $goal))
             (tactic:telescope $ports $edits $fn $goal ()))
          ((Request $world $ports (SubjectTo (Dependent $fn $goal) $eqs))
             (case (tactic:telescope $ports $edits $fn $goal $eqs)
               (((Need $k $d $tail $term $target $constraints)
                 (refine:early $task $team (Need $k $d $tail $term $target $constraints)))
                ($other $other))))
          ($other (Unavailable telescope)))))
      ($other $other))))

; A finite menu is a search strategy. Every member is a separate occurrence.
; A candidate can be rejected locally. A budget cut saves the actual drafts.
; The only successful exit is through the independent reader.
(= (tactic:walk $task $team $author $menu $fuel)
   (case (tactic:focus $task $team)
     (((Need $key $domain $later $partial $target $eqs)
        (if (== $fuel 0) (Paused $team $key)
          (case (refine:lookup $menu $key)
            (((Found $choices)
               (if (and (cl:sequence $choices) (not (== $choices ())))
                 (let* (($term (superpose $choices))
                        ($edit (refine:propose (refine:fork $task $author) $key $term)))
                    (tactic:walk $task (cons-atom $edit $team) $author $menu (- $fuel 1)))
                 (Open $team $key)))
             (Missing (Open $team $key))))))
      ((Complete $proof $goal $eqs) (refine:reconcile $task $team))
      ($other $other))))

; Duplicate candidates inside one choice list are intentional. Two
; competing lists for a port would make lookup depend on arrival order.
(= (tactic:well-formed $ports $menu $keys)
   (if (== $menu ()) True
     (let ($head $tail) (decons-atom $menu)
       (case $head
         (((Fill $key $values)
             (if (and (cl:sequence $values)
                      (and (gc:contains $ports $key) (not (gc:contains $keys $key))))
               (tactic:well-formed $ports $tail (cons-atom $key $keys)) False))
          ($other False))))))

(= (tactic:search $task $team $author $menu $fuel)
   (case $task
      (((Request $world $ports $question)
         (if (and (cl:arity $fuel) (and (sp:closed $menu)
                   (and (cl:sequence $ports) (cl:sequence $menu))))
           (if (tactic:well-formed $ports $menu ())
             (tactic:walk $task $team $author $menu $fuel)
             (Rejected strategy))
           (Rejected strategy)))
       ($bad (Rejected request)))))
