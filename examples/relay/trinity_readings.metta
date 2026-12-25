; One session, three readings. An address always belongs to a
; particular table; a proof describes a particular proposition.
!(import-as! &self list-graph seq)
!(import! &self depth)
!(import! &self depth (floor-log log-explained))
!(import-as! &self port-paths hop)
!(import-as! &self stream-view stream)
!(import-as! &self set-reading reading)
!(import! &self set)
!(import! &self set (hotg:power-claim))
!(import! &self relay (answers))
!(import! &self nat)
!(import! &self lists (append append-nil List nil onto plain
                       reversals-agree))
!(import! &self stream)
!(import! &self stream (next Unfold))
!(import! &self graph)
!(import! &self relation)
!(import! &self theory)

; 1. Append has a universal right-unit law. The set calculation
; shifts just the addresses in the right table.
!(bind! &xs (seq:term (2 1 1)))
!(bind! &ys (seq:term (3 0)))
!(bind! &left (seq:graph &xs 100))
!(bind! &right (seq:graph &ys 100))
!(let* (($x &xs) ($y &ys) ($call (quote (Ref append Nat $x $y)))
        ($result (run $call)) ($nil (seq:graph (nil Nat) 100)))
   (Append
     (seq:read $result)
     (car-atom (type:check (Ref append-nil)
       (Pi A (Sort 0) (Pi zs (List A) (Id (List A) (Ref append A zs (nil A)) zs)))))
     (seq:same (seq:graph $result 100) (seq:join &left &right 100))
     (seq:same &left (seq:join &left $nil 100))
     (seq:same &left (seq:join &left &right 100))))

; 2. Halving is not recursion on an immediate constructor field.
; Replacing 16 by 17 preserves all future counts, not the history.
!(bind! &prefix (depth:resume (depth:start 65) 2))
!(let* (((Prefix $n $r $k $path) &prefix) ($other (nat:term 17))
        ($answer (depth:resume &prefix 4)))
   (Binary (depth:report &prefix) (depth:report $answer)
      (nat:read (Ref floor-log $n))
      (== (Ref floor-log $r) (Ref floor-log $other))
      (car-atom (depth:resume (Prefix $n $other $k $path) 4))
      (car-atom (type:check (Ref log-explained) (Pi i Nat (depth:Depth i (Ref floor-log i)))))))

; 3. Two ports lead to node 1. Removing one changes the answer
; bag and the type of the path, but not the reachability relation.
!(bind! &network (new-space))
!(let $g &network
  (Published (graph:sort $g Point)
    (graph:role $g Point next Point bag)
    (map-atom (0 1 2) $i (graph:node $g $i Point $i))
    (map-atom ((0 1) (1 1) (2 2)) ($rank $end)
       (graph:attach $g 0 next $rank $end))))
!(bind! &before (hop:snapshot &network next))
!(bind! &withdrawn (hop:witness &before 0))
!(bind! &saved (hop:witness &before 1))
!(Hop (answers (quote (graph:members &network 0 next)))
      (hop:check &before &withdrawn) (hop:check &before &saved))
!(remove-atom &network (Port 0 next 0 1))
!(bind! &after (hop:snapshot &network next))
!(let* (((Slice $rs $a) (hop:relation &before 100))
        ((Slice $ss $b) (hop:relation &after 100))
        ((Rebuilt $i $p) (hop:rebuild &before &after &saved)))
    (Revised (answers (quote (graph:members &network 0 next)))
       (set:equal $a $b) (hop:rebuild &before &after &withdrawn)
       (car-atom (hop:check &after &saved))
       (hop:check &after $p)))

; 4. A finite page, a total signal and the circular-set reading.
; A page is checked by projecting the signal at its reported positions.
!(bind! &counter (quote (Unfold Nat Nat zero (fn state (Pair state (succ state))))))
!(bind! &work (stream:observe &counter))
!(bind! &page (let (Page $rows $more) (take &work 3) (relation:slice $rows 100)))
!(Counter (stream:review &counter &page 3) (relation:at &page 3 3)
          (stream:window &counter 10) (take &work 2))

; The first unequal *number* need not be the first detectable set
; distinction. The two tails are easier to distinguish than 10 and 11.
(= (settle $first $later)
   (let* (($x (nat:term $first)) ($y (nat:term $later)))
      (quote (Unfold Nat Nat $x (fn state (Pair state $y))))))
!(bind! &a (settle 10 0))
!(bind! &b (settle 11 1))
!(let* (($p (stream:perspective &a)) ($q (stream:perspective &b)))
    (Signals (let (Different $i $x $y) (stream:compare Nat &a &b 1) (UnequalAt $i))
       (stream:window &a 7) (stream:window &b 7)
       (set:distinguish (Depth 6) $p $q)
       (set:distinguish (Depth 7) $p $q)
       (stream:distinguish &a &b 14)))

; 5. A proof about powersets, without an enumeration. Its three laws
; become explicit assumptions of a closed dependent theorem.
!(let* (($q (hotg:power-claim))
        ($article (theory:article (theory:derive HOTG $q 5000)))
        ($read (reading:replay $q $article 5000))
        ((Under $env $term $goal) $read))
    (Enclosure (theory:replay HOTG $q $article 5000)
       (reading:laws-used $env) (car-atom (type:check $term $goal))
       (theory:check Dependent (reading:question $read) 500000)))

; 6. The same list in reverse order. Run both checked definitions,
; then compare against reflecting the addresses in the set graph.
; The proof is pointwise. It is not conversion of the two programs.
!(let* (($l &xs)
        ($p (search (Ref plain Nat $l))) ($q (search (Ref onto Nat $l (nil Nat))))
        ((Page ($xs) complete) (take $p 1)) ((Page ($ys) complete) (take $q 1))
        ((Frontier $a $b $c $s $plain) (work:view $p))
        ((Frontier $e $f $g $t $onto) (work:view $q))
        ($mirror (seq:mirror &left 100)))
    (Reversal (seq:read $xs) (seq:same (seq:graph $xs 100) $mirror)
         (seq:same (seq:graph $ys 100) $mirror)
         (car-atom (type:check (Ref reversals-agree)
           (Pi A (Sort 0) (Pi zs (List A)
             (Id (List A) (Ref onto A zs (nil A)) (Ref plain A zs))))))
         (car-atom (type:equal (Pi zs (List Nat) (List Nat))
                     (Ref plain Nat) (fn zs (Ref onto Nat zs (nil Nat)))))
         (> $plain $onto)))
