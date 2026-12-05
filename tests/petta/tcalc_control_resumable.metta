!(import! &self (library lib_tcalc_control))

; Each retained handle carries the captured dependency epochs and remaining work.
(: retain (-> Atom Atom Atom Atom %Undefined%))
(= (retain $key $sources $plan $answer)
   (let $work (tcalc:prepare-work $sources $plan $answer)
     (add-atom &self (held $key $work))))
(= (advance $key $n)
   (match &self (held $key $work)
     (case (tcalc:resume-work $work $n)
       (((TCalc:Paused $same) paused) ($r $r)))))
(= (contents $s) (sort-atom (collapse (get-atoms $s))))

!(bind! &clauses (new-space))
!(bind! &facts (new-space))
!(bind! &journal (new-space))
!(bind! &observer (new-space))
!(add-atom &clauses (implies (p $v) (q $v)))
!(add-atom &facts (p a))
!(add-atom &facts (p b))
!(add-atom &journal base)
!(add-atom &observer base)

; Forward chaining matches the stored rule against a premise using one shared
; substitution. Mutating an independent space preserves the prepared work.
!(retain fc (&clauses &facts) ((read &clauses (implies $p $q)) (read &facts $p) (make &facts $q)) $q)
!(fc-zero (advance fc 0))
!(fc-cut (advance fc 1))
!(fc-before (contents &facts))
!(add-atom &observer unrelated)
!(fc-root (advance fc 100000))
!(fc-after (contents &facts))

; Backward chaining selects a rule by its conclusion and reads the resulting subgoal.
!(retain bc (&clauses &facts) ((read &clauses (implies $sub (q b))) (read &facts $sub)) $sub)
!(bc-root (advance bc 100000))

; Positive and negative evidence both expire. A changed participant invalidates
; an absence witness before it can publish to a different space.
!(retain neg (&facts &journal) ((absent &facts (blocked)) (make &journal wrong)) leaked)
!(neg-cut (advance neg 1))
!(add-atom &facts (blocked))
!(neg-status (advance neg 100000))
!(neg-after (contents &journal))
!(retain retry (&facts &journal) ((absent &facts (blocked)) (make &journal wrong)) leaked)
!(neg-fresh (advance retry 100000))

!(retain update (&facts &journal) ((read &facts (p b)) (make &journal observed-b)) b)
!(update-cut (advance update 1))
!(remove-atom &facts (p b))
!(update-status (advance update 100000))
!(update-after (contents &journal))

; Restoring the same extension does not restore the old epoch.
!(retain restored (&facts) ((read &facts (p a))) a)
!(remove-atom &facts (p a))
!(add-atom &facts (p a))
!(restored-status (advance restored 100000))

; A reduction step closes a complementary literal on the current branch.
; The first choice tentatively consumes a different atom and binds x to a.
; Failure of its continuation restores that atom and leaves x free on the right.
!(bind! &path (new-space))
!(add-atom &path (pos a))
!(add-atom &path (pos b))
!(add-atom &path (neg b))
!(retain conn (&path &journal)
   ((choose ((take &path (pos $x)) (read &path (neg $x))) ((fail)))
    (make &journal (closed $x))) $x)
!(conn-cut (advance conn 1))
!(conn-root (advance conn 100000))
!(conn-left (contents &path))
!(conn-after (contents &journal))

; An undeclared space reached through a variable cannot receive writes.
!(add-atom &facts (route &observer))
!(retain grant (&facts) ((read &facts (route $dest)) (make $dest secret)) bad)
!(grant-root (advance grant 100000))
!(grant-after (contents &observer))
!(invalid-source (tcalc:prepare-work (no-such-source) () root))
!(invalid-sources (tcalc:prepare-work broken () root))
!(zero-sources (tcalc:resume-work (tcalc:prepare-work () () root) 100000))
!(held-answer (tcalc:resume-work (tcalc:prepare-work () () (add-atom &journal rogue)) 100000))
!(held-after (contents &journal))
