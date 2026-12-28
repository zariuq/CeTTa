; Add a family that uses Paint, change the type of the payload, and
; add an alternative to Paint itself. Ask an old question after each edit.
!(import! &self family)
!(import-as! &self mathematics math)
!(bind! &mark (quote (Record (: Mark (Inductive 0 (Sort 0) (Constructors (red Mark) (blue Mark)))))))
!(bind! &hue (quote (Record (: Hue (Definition (Sort 0) Mark)))))
!(bind! &paint (quote (Record (: Paint (Inductive 0 (Sort 0) (Constructors
    (box (Pi entry (Ref Hue) Paint)) (blank Paint)))))))
!(bind! &root (module:install (Source &mark &hue &paint)))
!(bind! &q (quote (type:check (box red) Paint (Levels 0 0 0))))
!(bind! &other (quote (Record (: Memo (Inductive 0 (Sort 0)
     (Constructors (write (Pi note Paint Memo)) (clear Memo)))))))
!(bind! &more (module:install (Source &mark &hue &paint &other)))
!(bind! &edit (module:install (Source &mark (quote (Record (: Hue (Definition (Sort 0) Nat)))) &paint)))
!(bind! &extra (module:install (Source &mark &hue
   (quote (Record (: Paint (Inductive 0 (Sort 0)
      (Constructors (box (Pi entry (Ref Hue) Paint)) (blank Paint) (erase Paint)))))))))
!(bind! &record (math:review &root &q))

; A fresh signature invalidates the stamp. The question is still
; meaningful. Compare the selected declarations and check both modules.
(= (show-revision $answer)
   (case $answer
     (((Reviewed $change $result (Judged $key $q $verdict))
        (Review $change $result (car-atom $verdict)))
      ($problem $problem))))
(= (review-at $target $question)
    (show-revision (family:revisit &root $target (math:review &root $question))))

; Only the written input type mentions Memo. The discarded argument
; and the zero returned by the function are the same in both modules.
!(bind! &discard (quote (type:check
  (App (fn f (Pi u Memo Nat) zero) (fn u zero)) Nat (Levels 0 0 0))))
!(let (Basis $names $decls) (family:basis &more &discard)
   (Annotation $names (module:query &root &discard) (module:query &more &discard)))
!(show-revision (family:revisit &more &root (math:review &more &discard)))
!(review-at &more (quote (type:check
  (App (fn f (Pi u Paint Nat) zero) (fn u zero)) Nat (Levels 0 0 0))))
!(review-at &more (quote (type:equal Nat
  (App (fn f (Pi u Paint Nat) zero) (fn u zero)) (succ zero) (Levels 0 0 0))))

!(math:recheck &more &record)
!(show-revision (family:revisit &root &more &record))
!(review-at &more (quote (type:check (box zero) Paint (Levels 0 0 0))))
!(review-at &more (quote (type:equal Mark red blue (Levels 0 0 0))))
!(show-revision (family:revisit &root &edit &record))
!(review-at &edit (quote (type:check (box zero) Paint (Levels 0 0 0))))
!(review-at &edit (quote (type:check blank Paint (Levels 0 0 0))))
!(show-revision (family:revisit &edit &more &record))
!(let (Judged $stamp $question $answer) &record
    (family:revisit &root &more (Judged $stamp $question (Checked Nat))))

; A new alternative in Paint preserves construction, yet breaks a
; previously exhaustive case split even when the new case never fires.
!(show-revision (family:revisit &root &extra &record))
!(review-at &extra (quote (type:equal Mark (IndG Paint (Params) (fn p Mark)
     (Cases (Case box (fn b b)) (Case blank red)) (Indices) (box blue)) blue (Levels 0 0 0))))

; The projection retains a whole declaration, including unchosen branches.
; A bound variable with a familiar spelling contributes no dependency.
!(let (Basis $keys $source) (family:basis &more &q)
   (let $receiver (module:install $source)
     (Restored $keys (module:query $receiver &q)
       (module:query $receiver (quote (type:infer clear))))))
!(let (Basis $keys $source) (family:basis &more
     (quote (type:check (fn Memo Memo) (Pi Mark Nat Nat) (Levels 0 0 0))))
   (Closed $keys (module:query (module:install $source)
     (quote (type:check (fn x x) (Pi x Nat Nat) (Levels 0 0 0))))))
!(review-at &more (quote (type:check unknown Paint (Levels 0 0 0))))
!(family:basis &more (quote (type:check $x Paint (Levels 0 0 0))))
!(family:basis &more (quote (type:check (Ref missing) Paint (Levels 0 0 0))))

; A stored type can depend on a level scheme as well as a constructor.
!(import! &self lists (List nil))
!(bind! &lists (math:freeze))
!(bind! &raised (quote (type:check (nil (Sort 0)) (List (Sort 0)))))
!(let (Basis $ids $doc) (family:basis &lists &raised)
   (let* (($whole (module:install $doc))
          ($base (module:install (Source (index-atom $doc 1))))
          ($proof (math:review $whole &raised)))
      (show-revision (family:revisit $whole $base $proof))))

; Hiding a choice can invalidate an equation that used its body.
; The proof that the choice equals itself survives a change of value.
; The receiver still checks both bodies.
(= (paint-shop $visibility $colour)
   (module:install (Source &mark &hue
     (quote (Record (: choice ($visibility (Ref Hue) $colour))))
     (quote (Record (: reason (Definition (Id Mark (Ref choice) (Ref choice))
                            (Refl (Ref choice)))))))))
!(bind! &visible (paint-shop Definition red))
!(bind! &covered (paint-shop Opaque red))
!(bind! &switched (paint-shop Opaque blue))
!(bind! &selfEq (quote (type:check (Ref reason) (Id Mark (Ref choice) (Ref choice)) (Levels 0 0 0))))
!(bind! &redEq (quote (type:check (Ref reason) (Id Mark (Ref choice) red) (Levels 0 0 0))))
!(show-revision (family:revisit &visible &covered (math:review &visible &redEq)))
!(show-revision (family:revisit &covered &switched (math:review &covered &selfEq)))
!(let (Basis $keys $source) (family:basis &switched &selfEq)
    (let $receiver (module:install $source)
       (Read $keys (module:query $receiver &selfEq)
         (module:query $receiver &redEq))))
!(let $bad (paint-shop Opaque zero)
   (case (math:review $bad &selfEq)
     (((Judged $id $ask $result) (car-atom $result))
      ($other $other))))
