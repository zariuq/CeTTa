; Keep the inductive declaration exactly the same. Change only
; the projection that computes its recursive index.
!(import! &self depth (Depth half halve halves small-one))
!(import! &self formation)
!(import! &self family)
!(import! &self nat)
!(bind! &rows (formation:source (quote (halves half Depth))))
(= (project-module (Declarations $pair (: $name (Definition $type $fn)) $family) $choice)
   (let $body (case $choice
          ((down $fn)
           (up (quote (fn n (Snd (Ref halves n)))))))
     (module:install (quote (Source (Record $pair)
         (Record (: $name (Definition $type $body))) (Record $family))))))
!(bind! &down (project-module &rows down))
!(bind! &up (project-module &rows up))

; A one-step trace and a two-step trace for the same input.
(= (reading-of-three $module)
   (let* (($n (nat:term 3))
          ((Answers ($m)) (module:query $module (quote (Ref half $n))))
          ((Answers ($one)) (module:query $module
             (quote (type:check (halve (succ zero) zero small-one)
                (Depth $n (succ zero))))))
          ((Answers ($two)) (module:query $module
             (quote (type:check (halve (succ zero) (succ zero) (halve zero zero small-one))
                (Depth $n (succ (succ zero))))))))
      (Half (nat:read $m) (car-atom $one) (car-atom $two))))

!(== (module:query &down (quote (type:induction Depth)))
     (module:query &up (quote (type:induction Depth))))
!(reading-of-three &down)
!(reading-of-three &up)
!(reading-of-three &down)

; The same proof is also a question in the authored rules. A
; successful answer carries an article that can be checked again.
!(bind! &selected (quote (halves half Depth)))
!(bind! &short (quote (halve (succ zero) zero small-one)))
!(bind! &one (quote (Depth (succ (succ (succ zero))) (succ zero))))
!(bind! &long (quote (halve (succ zero) (succ zero) (halve zero zero small-one))))
!(bind! &two (quote (Depth (succ (succ (succ zero))) (succ (succ zero)))))
!(bind! &first (family:compare &down &selected &short &one 60000))
(= (reading-status (FamilyRead $names (Readings $q $gslt (Judged $sig $ask $native))))
   (Read (Native (car-atom $native)) (Transform (car-atom $gslt))))
(= (read-again $where (FamilyRead $keys (Readings $old (Evidence $id $goal $proof $env)
                                             (Judged $sig (type:check $t $T) $native))))
    (reading-status (family:replay $where $keys $t $T $proof 60000)))

!(reading-status &first)
!(read-again &up &first)
!(reading-status (family:compare &up &selected &short &one 60000))
!(reading-status (family:compare &up &selected &long &two 60000))
!(read-again &down &first)

; A different question: both methods send 2 to 1. The proof
; expression survives; the article citing the method table does not.
!(bind! &term2 (quote (halve zero zero small-one)))
!(bind! &goal2 (quote (Depth (succ (succ zero)) (succ zero))))
!(bind! &record2 (family:compare &down &selected &term2 &goal2 60000))
!(reading-status &record2)
!(read-again &up &record2)
!(reading-status (family:compare &up &selected &term2 &goal2 60000))

!(family:show (family:infer &up Depth &long 60000))
!(family:show (family:infer &down Depth &short 60000))
