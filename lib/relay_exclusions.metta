; Finite sets of premises, represented as lists of distinct names.
; This library proposes questions. It does not check evidence.
!(import-as! &self evidence ev)

; Each region represents all omissions containing yes and avoiding no.
; A checked reason must be hit by any omission that could reveal a new
; minimal support. Split on the first permitted hit, not the powerset.
(= (cuts:needs $supports $yes)
   (foldl-atom $supports Ready $result $s
     (if (== $result Ready)
       (if (== (intersection-atom $s $yes) ()) (Hit $s) Ready)
       $result)))

(= (cuts:split $yes $no $s $rest)
   (let (Cuts $rows $ban)
     (foldl-atom $s (Cuts () $no) $state $x
       (let (Cuts $acc $skip) $state
         (if (ev:has $skip $x) $state
           (Cuts (cons-atom (Region (cons-atom $x $yes) $skip) $acc)
                 (cons-atom $x $skip)))))
     (foldl-atom $rows $rest $stack $region (cons-atom $region $stack))))

; A smaller omission asks a stronger question. Delete redundant names
; before contacting the proof finder. The region, not the shortened
; question, says which alternatives are still owed.
(= (cuts:reduce $supports $yes)
   (sort-atom
     (foldl-atom $yes $yes $left $x
        (let $less (filter-atom $left $y (not (== $x $y)))
          (if (== (cuts:needs $supports $less) Ready) $less $left)))))

; A singleton intersection is a private witness: omitting its
; only member would uncover that support. If these witnesses suffice,
; they are the unique minimal subset of the proposed cut.
(= (cuts:probe $supports $yes)
   (let $one (foldl-atom $supports () $forced $s
           (case (intersection-atom $s $yes)
             ((($x) (cons-atom $x $forced))
              ($other $forced))))
     (let $must (unique-atom $one)
       (if (== (cuts:needs $supports $must) Ready)
           (sort-atom $must)
           (cuts:reduce $supports $yes)))))

(= (cuts:seek $stack $gaps $supports)
   (cuts:descend $stack $gaps $supports $supports))

; A child still hits every support hit by its parent. Only the sibling
; stack needs a fresh scan when a branch is closed.
(= (cuts:descend $stack $gaps $supports $todo)
   (if (== $stack ()) Done
      (let* ((((Region $yes $no) $rest) (decons-atom $stack))
             ($gap (foldl-atom $gaps False $hit $old (or $hit (ev:subset $old $yes)))))
        (if $gap (cuts:seek $rest $gaps $supports)
          (if (== $todo ()) (Ask (cuts:probe $supports $yes) $stack)
            (let ($s $ss) (decons-atom $todo)
              (if (== (intersection-atom $s $yes) ())
                 (let $next (cuts:split $yes $no $s $rest)
                   (if (== (size-atom $next) (size-atom $rest))
                       (cuts:seek $rest $gaps $supports)
                       (cuts:descend $next $gaps $supports $ss)))
                 (cuts:descend $stack $gaps $supports $ss))))))))

(= (cuts:agenda $stack $gaps $supports)
   (Agenda (cuts:seek $stack $gaps $supports) $gaps $supports))

(= (cuts:begin $supports)
   (cuts:agenda ((Region () ())) () $supports))

(= (cuts:via (Agenda (Ask $omit $stack) $gaps $supports) $names)
   (if (== (intersection-atom $names $omit) ())
     (cuts:agenda $stack $gaps (cons-atom $names $supports))
     (Rejected exclusion)))

(= (cuts:gap (Agenda (Ask $omit $stack) $gaps $supports))
   (cuts:agenda (cdr-atom $stack) (cons-atom $omit $gaps) $supports))

; A previous gap covers supersets of its omission. A lost
; proof used to discharge every omission missing that support.
; Keep the suspended regions and add back both kinds of work.
(= (cuts:revise (Agenda $due $gaps $old) $supports)
   (let* (($work (case $due ((Done ()) ((Ask $omit $stack) $stack))))
          ($open (foldl-atom $gaps $work $acc $g (cons-atom (Region $g ()) $acc)))
          ($todo (foldl-atom $old $open $acc $s
                    (if (ev:has $supports $s) $acc (cons-atom (Region () $s) $acc)))))
     (cuts:agenda (unique-atom $todo) () $supports)))
