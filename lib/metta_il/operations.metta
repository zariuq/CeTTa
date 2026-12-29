; MeTTa-IL (= GSLT-IL) Lean Runtime Operations
; Self-contained 5 backend hook families (store, ho, arith/cond, choice/commit)
; with minimal startup footprint (NO lib/gslt or tcalc_gslt compiler imports).
; Dual-dialect: identical across standard --lang petta, --lang petta --profile extended,
; and --lang he --profile extended.

!(import! &self "core.metta")
!(import! &self (library lib_transform))
!(import! &self (library work))
!(import! &self (library str))

; =============================================================================
; First-Class Mutable Cell (Space-Backed, Works Identically in PeTTa and HE)
; =============================================================================

(: mil-cell:new (-> %Undefined% %Undefined%))
(= (mil-cell:new $init)
   (let* (($sp (new-space))
          ($entry (mil-core:cons mil-cell-val ($init)))
          ($_1 (add-atom $sp $entry)))
     $sp))

(: mil-cell:get (-> %Undefined% %Undefined%))
(= (mil-cell:get $cell)
   (let $vs (collapse (match $cell (mil-cell-val $v) $v))
     (if (> (mil-core:size $vs) 0) (mil-core:car $vs) MilEmptyCell)))

(: mil-cell:set (-> %Undefined% %Undefined% %Undefined%))
(= (mil-cell:set $cell $val)
   (let* (($olds (collapse (match $cell (mil-cell-val $v) (mil-cell-val $v))))
          ($_1 (mil-core:remove-exact-list! $cell $olds))
          ($entry (mil-core:cons mil-cell-val ($val)))
          ($_2 (add-atom $cell $entry)))
     $val))

; =============================================================================
; 1. Store Hooks (Real CeTTa Spaces + Per-Head Index + Latest Map + Monotonic Epoch)
; =============================================================================

(: mil-store:head-arity (-> %Undefined% %Undefined%))
(= (mil-store:head-arity $atom)
   (if (mil-core:is-nonempty-expr $atom)
       (let* (($h (mil-core:car $atom))
              ($ar (- (mil-core:size $atom) 1)))
         (Pair $h $ar))
       (Pair $atom 0)))

(: mil-store:extract-kv (-> %Undefined% %Undefined%))
(= (mil-store:extract-kv $atom)
   (if (mil-core:is-nonempty-expr $atom)
       (let $n (mil-core:size $atom)
         (if (== $n 2)
             (let* (($k (mil-core:car $atom))
                    ($v (mil-core:car (mil-core:cdr $atom))))
               (Some (Pair $k $v)))
             (if (and (== $n 3)
                      (let $h (mil-core:car $atom)
                        (and (not (mil-core:is-var? $h))
                             (mil-core:tuple-member $h (kv entry map-entry pair =)))))
                 (let* (($k (mil-core:tuple-nth 1 $atom))
                        ($v (mil-core:tuple-nth 2 $atom)))
                   (Some (Pair $k $v)))
                 None)))
       None))

(: mil-store:bump-epoch (-> %Undefined% Number))
(= (mil-store:bump-epoch $epoch-cell)
   (let* (($cur (mil-cell:get $epoch-cell))
          ($next (+ $cur 1))
          ($_1 (mil-cell:set $epoch-cell $next)))
     $next))

; Exact non-unifying structural equality (Variables only equal identical Variables,
; NEVER unifying (tok $x) with (tok a) or ($h 1) with (tok 1)!).
(: mil-store:exact-eq-list? (-> %Undefined% %Undefined% Bool))
(= (mil-store:exact-eq-list? $xs $ys)
   (if (not (mil-core:is-nonempty-expr $xs))
       (not (mil-core:is-nonempty-expr $ys))
       (if (not (mil-core:is-nonempty-expr $ys))
           False
           (let ($x $xr) (decons-atom $xs)
             (let ($y $yr) (decons-atom $ys)
               (if (mil-store:exact-eq? $x $y)
                   (mil-store:exact-eq-list? $xr $yr)
                   False))))))

(: mil-store:exact-eq? (-> %Undefined% %Undefined% Bool))
(= (mil-store:exact-eq? $a $b)
   (if (mil-core:is-var? $a)
       (if (mil-core:is-var? $b) (mil-core:atom-eq $a $b) False)
       (if (mil-core:is-var? $b)
           False
           (if (mil-core:is-nonempty-expr $a)
               (if (mil-core:is-nonempty-expr $b)
                   (mil-store:exact-eq-list? $a $b)
                   False)
               (if (mil-core:is-nonempty-expr $b) False (mil-core:atom-eq $a $b))))))

(: mil-store:count-exact-list (-> %Undefined% %Undefined% Number))
(= (mil-store:count-exact-list $target $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) 0
       (let ($h $t) (decons-atom $xs)
         (+ (if (mil-store:exact-eq? $h $target) 1 0)
            (mil-store:count-exact-list $target $t)))))

(: mil-store:count-exact (-> %Undefined% %Undefined% Number))
(= (mil-store:count-exact $sp $atom)
   (let $all (collapse (get-atoms $sp))
     (mil-store:count-exact-list $atom $all)))

(: mil-store:has-exact? (-> %Undefined% %Undefined% Bool))
(= (mil-store:has-exact? $sp $atom)
   (> (mil-store:count-exact $sp $atom) 0))

(: mil-store:drop-first-exact (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:drop-first-exact $target $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (if (mil-store:exact-eq? $h $target)
             $t
             (let $r (mil-store:drop-first-exact $target $t)
               (mil-core:cons $h $r))))))

(: mil-store:add-all-atoms (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:add-all-atoms $sp $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ok
       (let ($h $t) (decons-atom $xs)
         (let $_1 (add-atom $sp $h) (mil-store:add-all-atoms $sp $t)))))

(: mil-store:rebuild-head-index-items (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:rebuild-head-index-items $hidx $atoms)
   (if (not (mil-core:is-nonempty-expr $atoms)) ok
       (let ($a $rest) (decons-atom $atoms)
         (let (Pair $h $ar) (mil-store:head-arity $a)
           (let* (($entry (mil-core:cons head-entry ($h $ar $a)))
                  ($_1 (add-atom $hidx $entry)))
             (mil-store:rebuild-head-index-items $hidx $rest))))))

(: mil-store:sync-head-index (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:sync-head-index $sp $hidx)
   (let* (($olds (collapse (match $hidx (head-entry $h $ar $a) (head-entry $h $ar $a))))
          ($_1 (mil-core:remove-exact-list! $hidx $olds))
          ($atoms (collapse (get-atoms $sp))))
     (mil-store:rebuild-head-index-items $hidx $atoms)))

(: mil-store:rebuild-latest-items (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:rebuild-latest-items $lidx $atoms)
   (if (not (mil-core:is-nonempty-expr $atoms)) ok
       (let ($a $rest) (decons-atom $atoms)
         (let $_1 (case (mil-store:extract-kv $a)
                    (((Some (Pair $k $v))
                      (let* (($olds (collapse (match $lidx (latest $k $old) (latest $k $old))))
                             ($_r (mil-core:remove-exact-list! $lidx $olds))
                             ($entry (mil-core:cons latest ($k $v))))
                        (add-atom $lidx $entry)))
                     ($none ok)))
           (mil-store:rebuild-latest-items $lidx $rest)))))

(: mil-store:sync-latest-index (-> %Undefined% %Undefined% %Undefined%))
(= (mil-store:sync-latest-index $sp $lidx)
   (let* (($olds (collapse (match $lidx (latest $k $v) (latest $k $v))))
          ($_1 (mil-core:remove-exact-list! $lidx $olds))
          ($atoms (collapse (get-atoms $sp))))
     (mil-store:rebuild-latest-items $lidx $atoms)))

; Registry of all managed MilStoreV1 stores so multi-space mil:commit can detect
; revision mutations on EVERY referenced store (primary, secondary, or destination)
; and resync its head/latest indexes & epoch accurately!
!(bind! &mil-managed-stores (new-space))

(: mil-store:register-managed! (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-store:register-managed! $kind $sp $ep $hidx $lidx)
   (let $rec (managed-store $sp $kind $ep $hidx $lidx)
     (add-atom &mil-managed-stores $rec)))

(: mil-store:snapshot-managed-list (-> %Undefined% %Undefined%))
(= (mil-store:snapshot-managed-list $stores)
   (if (not (mil-core:is-nonempty-expr $stores)) ()
       (let* ((($s $rest) (decons-atom $stores))
              ((Managed $sp $kind $ep $hidx $lidx) $s)
              ($rev0 (_minimal-space-revision $sp))
              ($more (mil-store:snapshot-managed-list $rest))
              ($entry (Snap $sp $ep $hidx $lidx $rev0)))
         (mil-core:cons $entry $more))))

(: mil-store:snapshot-all-managed (-> %Undefined%))
(= (mil-store:snapshot-all-managed)
   (let $all (collapse (match &mil-managed-stores (managed-store $sp $kind $ep $hidx $lidx) (Managed $sp $kind $ep $hidx $lidx)))
     (mil-store:snapshot-managed-list $all)))

(: mil-store:sync-all-changed (-> %Undefined% %Undefined%))
(= (mil-store:sync-all-changed $snaps)
   (if (not (mil-core:is-nonempty-expr $snaps)) ok
       (let* ((($sn $rest) (decons-atom $snaps))
              ((Snap $sp $ep $hidx $lidx $rev0) $sn)
              ($_1 (mil-store:sync-if-changed $sp $ep $hidx $lidx $rev0)))
         (mil-store:sync-all-changed $rest))))

(: mil:store:new (-> %Undefined% %Undefined%))
(= (mil:store:new $kind)
   (if (mil:valid-space-kind? $kind)
       (let* (($sp (new-space))
              ($ep (mil-cell:new 0))
              ($hidx (new-space))
              ($lidx (new-space))
              ($_reg (mil-store:register-managed! $kind $sp $ep $hidx $lidx)))
         (MilStoreV1 $kind $sp $ep $hidx $lidx))
       (let $err (mil-core:cons InvalidSpaceKind ($kind))
         (MilErrorV1 $err))))

(: mil:store:epoch (-> %Undefined% Number))
(= (mil:store:epoch (MilStoreV1 $kind $sp $ep $hidx $lidx))
   (mil-cell:get $ep))

(: mil:store:valid-epoch (-> %Undefined% Number Bool))
(= (mil:store:valid-epoch (MilStoreV1 $kind $sp $ep $hidx $lidx) $expected)
   (== (mil-cell:get $ep) $expected))

; Atom-typed pattern & template: PeTTa CBV and HE NEVER evaluate $pat or $tmpl eagerly!
(: mil:store:match (-> %Undefined% Atom Atom %Undefined%))
(= (mil:store:match (MilStoreV1 $kind $sp $ep $hidx $lidx) $pat $tmpl)
   (match $sp $pat $tmpl))

(: mil:store:lookup-head (-> %Undefined% Atom Number %Undefined%))
(= (mil:store:lookup-head (MilStoreV1 $kind $sp $ep $hidx $lidx) $head $arity)
   (match $hidx (head-entry $head $arity $atom) $atom))

(: mil:store:latest (-> %Undefined% Atom %Undefined%))
(= (mil:store:latest (MilStoreV1 $kind $sp $ep $hidx $lidx) $key)
   (match $lidx (latest $key $val) $val))

(: mil:store:add (-> %Undefined% Atom Number))
(= (mil:store:add (MilStoreV1 $kind $sp $ep $hidx $lidx) $atom)
   (if (and (or (mil-core:atom-eq $kind set) (mil-core:atom-eq $kind monotone))
            (mil-store:has-exact? $sp $atom))
       (mil-cell:get $ep)
       (let* (($_1 (add-atom $sp $atom))
              ((Pair $h $ar) (mil-store:head-arity $atom))
              ($hentry (mil-core:cons head-entry ($h $ar $atom)))
              ($_2 (add-atom $hidx $hentry))
              ($_3 (case (mil-store:extract-kv $atom)
                     (((Some (Pair $k $v))
                       (let* (($olds (collapse (match $lidx (latest $k $old) (latest $k $old))))
                              ($_r (mil-core:remove-exact-list! $lidx $olds))
                              ($lentry (mil-core:cons latest ($k $v))))
                         (add-atom $lidx $lentry)))
                      ($none ok))))
              ($next (mil-store:bump-epoch $ep)))
         $next)))

; PeTTa semantics: removes ALL matching copies, resyncs head & latest indexes, bumps epoch monotonically.
(: mil:store:remove-all (-> %Undefined% Atom Bool))
(= (mil:store:remove-all (MilStoreV1 $kind $sp $ep $hidx $lidx) $pat)
   (let $matched (collapse (match $sp $pat $pat))
     (if (== (mil-core:size $matched) 0)
         False
         (let* (($_1 (mil-core:remove-exact-list! $sp $matched))
                ($_2 (mil-store:sync-head-index $sp $hidx))
                ($_3 (mil-store:sync-latest-index $sp $lidx))
                ($_4 (mil-store:bump-epoch $ep)))
           True))))

; Exact-one structural removal via CeTTa's __cetta_lib_space_replace_first + atomic
; unforgeable (new-space) marker handle! Because a Space handle is an atomic Grounded
; atom (never an Expression), no open row like (tok $x) or variable-head row like ($h 1)
; can ever match the marker during remove-atom; strictly ONE exact copy is removed!
(: mil:store:remove-one (-> %Undefined% Atom %Undefined%))
(= (mil:store:remove-one (MilStoreV1 $kind $sp $ep $hidx $lidx) $atom)
   (let* (($marker (new-space))
          ($replaced (__cetta_lib_space_replace_first $sp $atom $marker)))
     (if (mil-core:is-true? $replaced)
         (let* (($_1 (remove-atom $sp $marker))
                ((Pair $h $ar) (mil-store:head-arity $atom))
                ($hentry (mil-core:cons head-entry ($h $ar $atom)))
                ($hmarker (new-space))
                ($hr (__cetta_lib_space_replace_first $hidx $hentry $hmarker))
                ($_2 (if (mil-core:is-true? $hr) (remove-atom $hidx $hmarker) (mil-store:sync-head-index $sp $hidx)))
                ($_3 (mil-store:sync-latest-index $sp $lidx))
                ($_4 (mil-store:bump-epoch $ep)))
           ())
         ())))

; =============================================================================
; 2. Higher-Order Binding & Sealed Quotation Hooks
; =============================================================================

!(bind! &mil-fresh-space (new-space))
!(add-atom &mil-fresh-space (fresh-seq 0))

(: mil-ho:next-id (-> Number))
(= (mil-ho:next-id)
   (let* (($vals (collapse (match &mil-fresh-space (fresh-seq $n) $n)))
          ($cur (mil-core:car $vals))
          ($next (+ $cur 1))
          ($_1 (remove-atom &mil-fresh-space (fresh-seq $cur)))
          ($_2 (add-atom &mil-fresh-space (fresh-seq $next))))
     $next))

(: mil-ho:fresh-impl (-> %Undefined% %Undefined%))
(= (mil-ho:fresh-impl $hint)
   (let $n (mil-ho:next-id)
     (if (mil-core:is-var? $hint)
         (let $txt (format-args "$v_mil_{}" ($n))
           (parse $txt))
         (if (mil-core:atom-eq (get-type $hint) String)
             (let $txt (format-args "{}_mil_{}" ($hint $n))
               (str:string->symbol $txt))
             (let* (($hs (repr $hint))
                    ($txt (format-args "{}_mil_{}" ($hs $n))))
               (str:string->symbol $txt))))))

(: mil:ho:fresh (-> %Undefined% %Undefined%))
(= (mil:ho:fresh $hint) (mil-ho:fresh-impl $hint))

(: mil:ho:quote (-> Atom %Undefined%))
(= (mil:ho:quote $t) (mil:quote $t))

(: mil:ho:drop (-> %Undefined% %Undefined%))
(= (mil:ho:drop $t) (mil:drop $t))

(: mil:ho:bind (-> %Undefined% %Undefined% %Undefined%))
(= (mil:ho:bind $vars $body) (mil:bind $vars $body))

; Exact identity that safely distinguishes Variables from symbols/expressions.
(: mil-ho:same-var? (-> %Undefined% %Undefined% Bool))
(= (mil-ho:same-var? $a $b)
   (if (mil-core:is-var? $a)
       (if (mil-core:is-var? $b) (mil-core:atom-eq $a $b) False)
       (if (mil-core:is-var? $b) False (mil-core:atom-eq $a $b))))

(: mil-ho:var-in? (-> %Undefined% %Undefined% Bool))
(= (mil-ho:var-in? $v $vs)
   (if (not (mil-core:is-nonempty-expr $vs)) False
       (let ($h $t) (decons-atom $vs)
         (if (mil-ho:same-var? $v $h) True (mil-ho:var-in? $v $t)))))

; Matches $v against $bvars accounting for BOTH bare name x and (mil:var x)!
(: mil-ho:var-shadowed? (-> %Undefined% %Undefined% Bool))
(= (mil-ho:var-shadowed? $v $bvars)
   (if (mil-ho:var-in? $v $bvars) True
       (if (mil-core:has-head $v mil:var)
           (let $vn (mil-core:car (mil-core:cdr $v))
             (mil-ho:var-in? $vn $bvars))
           (let $mv (mil-core:cons mil:var ($v))
             (mil-ho:var-in? $mv $bvars)))))

; Shift free de Bruijn (mil:bvar k) >= $cutoff by $delta, respecting $qheads sealing and mil:bind depth!
(: mil-ho:shift-bvars-list (-> Atom %Undefined% Number Number %Undefined%))
(= (mil-ho:shift-bvars-list $qheads $xs $cutoff $delta)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (let* (($sh (mil-ho:shift-bvars $qheads $h $cutoff $delta))
                ($st (mil-ho:shift-bvars-list $qheads $t $cutoff $delta)))
           (mil-core:cons $sh $st)))))

(: mil-ho:shift-bvars (-> Atom %Undefined% Number Number %Undefined%))
(= (mil-ho:shift-bvars $qheads $term $cutoff $delta)
   (if (or (== $delta 0) (mil-core:is-var? $term)) $term
       (if (not (mil-core:is-nonempty-expr $term)) $term
           (let ($h $args) (decons-atom $term)
             (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                 (let* (($sh (mil-ho:shift-bvars $qheads $h $cutoff $delta))
                        ($sargs (mil-ho:shift-bvars-list $qheads $args $cutoff $delta)))
                   (mil-core:cons $sh $sargs))
                 (if (if (mil-core:head-in-atom-list? $h $qheads) (== (mil-core:size $args) 1) False)
                     $term
                     (if (mil-core:atom-eq $h mil:bvar)
                         (let $k (mil-core:car $args)
                           (if (>= $k $cutoff)
                               (let $k2 (+ $k $delta) (mil:bvar $k2))
                               $term))
                         (if (mil-core:atom-eq $h mil:bind)
                             (let* (($bvars (mil-core:tuple-nth 0 $args))
                                    ($inner (mil-core:tuple-nth 1 $args))
                                    ($n (mil-core:tuple-len $bvars))
                                    ($sinner (mil-ho:shift-bvars $qheads $inner (+ $cutoff $n) $delta)))
                               (mil:bind $bvars $sinner))
                             (let $sargs (mil-ho:shift-bvars-list $qheads $args $cutoff $delta)
                               (mil-core:cons $h $sargs))))))))))

; Collect free variables in a term (strictly respecting $qheads sealing and mil:bind shadowing).
(: mil-ho:free-vars-list-q (-> Atom %Undefined% %Undefined% %Undefined%))
(= (mil-ho:free-vars-list-q $qheads $xs $bound)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-append (mil-ho:free-vars-q $qheads $h $bound)
                                (mil-ho:free-vars-list-q $qheads $t $bound)))))

(: mil-ho:free-vars-q (-> Atom %Undefined% %Undefined% %Undefined%))
(= (mil-ho:free-vars-q $qheads $term $bound)
   (if (mil-core:is-var? $term)
       (if (mil-ho:var-shadowed? $term $bound) () ($term))
       (if (not (mil-core:is-nonempty-expr $term))
           (if (and (mil-core:is-symbol? $term) (not (mil-ho:var-shadowed? $term $bound)))
               ($term) ())
           (let ($h $args) (decons-atom $term)
             (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                 (mil-core:tuple-append (mil-ho:free-vars-q $qheads $h $bound)
                                        (mil-ho:free-vars-list-q $qheads $args $bound))
                 (if (if (mil-core:head-in-atom-list? $h $qheads) (== (mil-core:size $args) 1) False)
                     ()
                     (if (mil-core:atom-eq $h mil:var)
                         (let $vn (mil-core:car $args)
                           (if (mil-ho:var-shadowed? $vn $bound) () ($term $vn)))
                         (if (mil-core:atom-eq $h mil:bind)
                             (let* (($bvars (mil-core:tuple-nth 0 $args))
                                    ($body (mil-core:tuple-nth 1 $args))
                                    ($new-bound (mil-core:tuple-append $bvars $bound)))
                               (mil-ho:free-vars-q $qheads $body $new-bound))
                             (mil-ho:free-vars-list-q $qheads $args $bound)))))))))

(: mil-ho:free-vars (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:free-vars $term $bound) (mil-ho:free-vars-q (mil:quote @) $term $bound))

; Collect only genuine open variables (MeTTa Variable atoms and (mil:var $n) nodes) for seal-except.
(: mil-ho:open-vars-list (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:open-vars-list $xs $bound)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-append (mil-ho:open-vars $h $bound)
                                (mil-ho:open-vars-list $t $bound)))))

(: mil-ho:open-vars (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:open-vars $term $bound)
   (if (mil-core:is-var? $term)
       (if (mil-ho:var-shadowed? $term $bound) () ($term))
       (if (not (mil-core:is-nonempty-expr $term)) ()
           (let ($h $args) (decons-atom $term)
             (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                 (mil-core:tuple-append (mil-ho:open-vars $h $bound)
                                        (mil-ho:open-vars-list $args $bound))
                 (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False) ()
                     (if (mil-core:atom-eq $h mil:var)
                         (let $vn (mil-core:car $args)
                           (if (mil-ho:var-shadowed? $vn $bound) () ($term)))
                         (if (mil-core:atom-eq $h mil:bind)
                             (let* (($bvars (mil-core:tuple-nth 0 $args))
                                    ($body (mil-core:tuple-nth 1 $args))
                                    ($new-bound (mil-core:tuple-append $bvars $bound)))
                               (mil-ho:open-vars $body $new-bound))
                             (mil-ho:open-vars-list $args $bound)))))))))

; Collect ALL symbols, variables, and (mil:var $n) names occurring anywhere in a term
; so fresh alpha-renaming NEVER captures a pre-existing name like y_mil_1!
(: mil-ho:all-names-list (-> %Undefined% %Undefined%))
(= (mil-ho:all-names-list $xs)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (mil-core:tuple-append (mil-ho:all-names $h) (mil-ho:all-names-list $t)))))

(: mil-ho:all-names (-> %Undefined% %Undefined%))
(= (mil-ho:all-names $term)
   (if (mil-core:is-var? $term) ($term)
       (if (not (mil-core:is-nonempty-expr $term))
           (if (mil-core:is-symbol? $term)
               (if (mil-core:head-in-atom-list? $term (mil:quote @ mil:query mil:check mil:revise)) () ($term))
               ())
           (let ($h $args) (decons-atom $term)
             (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                 (mil-core:tuple-append (mil-ho:all-names $h) (mil-ho:all-names-list $args))
                 (if (mil-core:atom-eq $h mil:var)
                     (let $vn (mil-core:car $args) ($term $vn))
                     (if (mil-core:head-in-atom-list? $h (mil:quote @ mil:query mil:check mil:revise))
                         (mil-ho:all-names-list $args)
                         (let $rest (mil-ho:all-names-list $args) (mil-core:cons $h $rest)))))))))

(: mil-ho:fresh-avoiding (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:fresh-avoiding $hint $avoid)
   (let $cand (mil-ho:fresh-impl $hint)
     (if (mil-ho:var-in? $cand $avoid)
         (mil-ho:fresh-avoiding $hint $avoid)
         $cand)))

; Role-explicit capture-avoiding substitution with de Bruijn (mil:bvar k) shifting across mil:bind!
(: mil-ho:subst-list-q (-> Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:subst-list-q $qheads $xs $var $val)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (let* (($sh (mil-ho:subst-impl-q $qheads $h $var $val))
                ($st (mil-ho:subst-list-q $qheads $t $var $val)))
           (mil-core:cons $sh $st)))))

(: mil-ho:avoid-capture-q (-> Atom %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:avoid-capture-q $qheads $bvars $body $fvs $avoid)
   (if (not (mil-core:is-nonempty-expr $bvars)) (Pair () $body)
       (let ($bv $rest) (decons-atom $bvars)
         (if (mil-ho:var-shadowed? $bv $fvs)
             (let* (($fresh (mil-ho:fresh-avoiding $bv $avoid))
                    ($avoid2 (mil-core:cons $fresh $avoid))
                    ($body1 (mil-ho:subst-impl-q $qheads $body $bv $fresh))
                    ((Pair $rest-vars $body2) (mil-ho:avoid-capture-q $qheads $rest $body1 $fvs $avoid2))
                    ($nvars (mil-core:cons $fresh $rest-vars)))
               (Pair $nvars $body2))
             (let* (((Pair $rest-vars $body1) (mil-ho:avoid-capture-q $qheads $rest $body $fvs $avoid))
                    ($nvars (mil-core:cons $bv $rest-vars)))
               (Pair $nvars $body1))))))

(: mil-ho:avoid-capture (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:avoid-capture $bvars $body $fvs $avoid)
   (mil-ho:avoid-capture-q (mil:quote @) $bvars $body $fvs $avoid))

(: mil-ho:subst-impl-q (-> Atom %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:subst-impl-q $qheads $body $var $val)
   (if (mil-ho:same-var? $body $var) $val
       (if (mil-core:is-var? $body) $body
           (if (not (mil-core:is-nonempty-expr $body)) $body
               (let ($h $args) (decons-atom $body)
                 (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                     (let* (($sh (mil-ho:subst-impl-q $qheads $h $var $val))
                            ($sargs (mil-ho:subst-list-q $qheads $args $var $val)))
                       (mil-core:cons $sh $sargs))
                     ; Strictly sealed ONLY for unary applications of heads in $qheads!
                     (if (if (mil-core:head-in-atom-list? $h $qheads) (== (mil-core:size $args) 1) False)
                         $body
                         ; Explicitly preserve * and mil:drop while substituting inside!
                         (if (or (mil-core:atom-eq $h *) (mil-core:atom-eq $h mil:drop))
                             (let $sargs (mil-ho:subst-list-q $qheads $args $var $val)
                               (mil-core:cons $h $sargs))
                             (if (mil-core:atom-eq $h mil:var)
                                 (let $vn (mil-core:car $args)
                                   (if (or (mil-ho:same-var? $vn $var) (mil-ho:same-var? $body $var))
                                       $val $body))
                                 (if (mil-core:atom-eq $h mil:bind)
                                     (let* (($bvars (mil-core:tuple-nth 0 $args))
                                            ($inner (mil-core:tuple-nth 1 $args))
                                            ($n (mil-core:tuple-len $bvars)))
                                       (if (mil-core:has-head $var mil:bvar)
                                           ; De Bruijn target (mil:bvar k): shift target AND free bvars in $val!
                                           (let* (($k (mil-core:car (mil-core:cdr $var)))
                                                  ($k2 (+ $k $n))
                                                  ($var2 (mil:bvar $k2))
                                                  ($val2 (mil-ho:shift-bvars $qheads $val 0 $n))
                                                  ($fvs (mil-ho:free-vars-q $qheads $val2 ()))
                                                  ($avoid (mil-core:tuple-append (mil-ho:all-names $inner)
                                                            (mil-core:tuple-append (mil-ho:all-names $val2) $bvars)))
                                                  ((Pair $safe-vars $safe-inner) (mil-ho:avoid-capture-q $qheads $bvars $inner $fvs $avoid))
                                                  ($sub (mil-ho:subst-impl-q $qheads $safe-inner $var2 $val2)))
                                             (mil:bind $safe-vars $sub))
                                           (if (mil-ho:var-shadowed? $var $bvars)
                                               $body
                                               ; Named substitution: ALSO lift free (mil:bvar k) in $val by +$n!
                                               (let* (($val2 (mil-ho:shift-bvars $qheads $val 0 $n))
                                                      ($fvs (mil-ho:free-vars-q $qheads $val2 ()))
                                                      ($avoid (mil-core:tuple-append (mil-ho:all-names $inner)
                                                                (mil-core:tuple-append (mil-ho:all-names $val2)
                                                                  (mil-core:cons $var $bvars))))
                                                      ((Pair $safe-vars $safe-inner) (mil-ho:avoid-capture-q $qheads $bvars $inner $fvs $avoid))
                                                      ($sub (mil-ho:subst-impl-q $qheads $safe-inner $var $val2)))
                                                 (mil:bind $safe-vars $sub)))))
                                     (let $sargs (mil-ho:subst-list-q $qheads $args $var $val)
                                       (mil-core:cons $h $sargs))))))))))))

(: mil-ho:subst-impl (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:subst-impl $body $var $val)
   (mil-ho:subst-impl-q (mil:quote @) $body $var $val))

; Public role-explicit quotation substitution API:
(: mil:ho:subst-with-quotes (-> Atom Atom Atom Atom %Undefined%))
(= (mil:ho:subst-with-quotes $quote-heads $body $var $val)
   (mil-ho:subst-impl-q $quote-heads $body $var $val))

; Guest-language substitution: seals ONLY (mil:quote), allowing HE object-head (@ $x) to be substituted!
(: mil:ho:subst-guest (-> Atom Atom Atom %Undefined%))
(= (mil:ho:subst-guest $body $var $val)
   (mil-ho:subst-impl-q (mil:quote) $body $var $val))

; Default reflective substitution: seals BOTH (mil:quote ...) and (@ ...).
(: mil:ho:subst (-> Atom Atom Atom %Undefined%))
(= (mil:ho:subst $body $var $val)
   (mil-ho:subst-impl-q (mil:quote @) $body $var $val))

; Symmetric nearest-binder alpha-equivalence over mil:bind, @ / mil:quote, * / mil:drop, and expressions.
; Resets binder env to () when crossing quotation boundaries (@ / mil:quote)!
(: mil-ho:binder-depth-left (-> %Undefined% %Undefined% Number %Undefined%))
(= (mil-ho:binder-depth-left $a $env $d)
   (if (not (mil-core:is-nonempty-expr $env)) None
       (let ($entry $rest) (decons-atom $env)
         (let (Pair $l $r) $entry
           (if (mil-ho:same-var? $a $l) (Some $d) (mil-ho:binder-depth-left $a $rest (+ $d 1)))))))

(: mil-ho:binder-depth-right (-> %Undefined% %Undefined% Number %Undefined%))
(= (mil-ho:binder-depth-right $b $env $d)
   (if (not (mil-core:is-nonempty-expr $env)) None
       (let ($entry $rest) (decons-atom $env)
         (let (Pair $l $r) $entry
           (if (mil-ho:same-var? $b $r) (Some $d) (mil-ho:binder-depth-right $b $rest (+ $d 1)))))))

(: mil-ho:zip-binders (-> %Undefined% %Undefined% %Undefined% %Undefined%))
(= (mil-ho:zip-binders $vs1 $vs2 $env)
   (if (and (not (mil-core:is-nonempty-expr $vs1)) (not (mil-core:is-nonempty-expr $vs2)))
       (Some $env)
       (if (or (not (mil-core:is-nonempty-expr $vs1)) (not (mil-core:is-nonempty-expr $vs2)))
           None
           (let ($h1 $t1) (decons-atom $vs1)
             (let ($h2 $t2) (decons-atom $vs2)
               (let $e2 (mil-core:cons (Pair $h1 $h2) $env)
                 (mil-ho:zip-binders $t1 $t2 $e2)))))))

(: mil-ho:alpha-eq-list (-> %Undefined% %Undefined% %Undefined% Bool))
(= (mil-ho:alpha-eq-list $xs $ys $env)
   (if (and (not (mil-core:is-nonempty-expr $xs)) (not (mil-core:is-nonempty-expr $ys)))
       True
       (if (or (not (mil-core:is-nonempty-expr $xs)) (not (mil-core:is-nonempty-expr $ys)))
           False
           (let ($h1 $t1) (decons-atom $xs)
             (let ($h2 $t2) (decons-atom $ys)
               (if (mil-ho:alpha-eq-env $h1 $h2 $env)
                   (mil-ho:alpha-eq-list $t1 $t2 $env)
                   False))))))

(: mil-ho:alpha-eq-env (-> %Undefined% %Undefined% %Undefined% Bool))
(= (mil-ho:alpha-eq-env $a $b $env)
   (let* (($dl (mil-ho:binder-depth-left $a $env 0))
          ($dr (mil-ho:binder-depth-right $b $env 0)))
     (if (mil-core:has-head $dl Some)
         (if (mil-core:has-head $dr Some)
             (== (mil-core:car (mil-core:cdr $dl)) (mil-core:car (mil-core:cdr $dr)))
             False)
         (if (mil-core:has-head $dr Some)
             False
             (if (or (mil-core:is-var? $a) (mil-core:is-var? $b))
                 (mil-ho:same-var? $a $b)
                 (if (or (not (mil-core:is-nonempty-expr $a)) (not (mil-core:is-nonempty-expr $b)))
                     (mil-core:atom-eq $a $b)
                     (let ($h1 $args1) (decons-atom $a)
                       (let ($h2 $args2) (decons-atom $b)
                         (if (if (not (mil-core:is-var? $h1))
                                 (if (not (mil-core:is-var? $h2))
                                     (if (mil-core:atom-eq $h1 mil:bind) (mil-core:atom-eq $h2 mil:bind) False)
                                     False)
                                 False)
                             (case (mil-ho:zip-binders (mil-core:tuple-nth 0 $args1) (mil-core:tuple-nth 0 $args2) $env)
                               (((Some $env2)
                                 (mil-ho:alpha-eq-env (mil-core:tuple-nth 1 $args1) (mil-core:tuple-nth 1 $args2) $env2))
                                ($none False)))
                             ; Unary quotation boundary (@ x / mil:quote x): reset binder env to () so outer binders NEVER leak in!
                             (if (if (not (mil-core:is-var? $h1))
                                     (if (not (mil-core:is-var? $h2))
                                         (if (or (mil-core:atom-eq $h1 @) (mil-core:atom-eq $h1 mil:quote))
                                             (if (mil-core:atom-eq $h1 $h2)
                                                 (if (== (mil-core:size $args1) 1) (== (mil-core:size $args2) 1) False)
                                                 False)
                                             False)
                                         False)
                                     False)
                                 (mil-ho:alpha-eq-list $args1 $args2 ())
                                 (if (mil-ho:alpha-eq-env $h1 $h2 $env)
                                     (mil-ho:alpha-eq-list $args1 $args2 $env)
                                     False)))))))))))

(: mil:ho:alpha-eq (-> %Undefined% %Undefined% Bool))
(= (mil:ho:alpha-eq $a $b) (mil-ho:alpha-eq-env $a $b ()))

; Apply a simultaneous renaming map ((Pair old new) ...) respecting @ / mil:quote sealing and mil:bind shadowing!
(: mil-ho:rename-lookup (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:rename-lookup $v $rmap)
   (if (not (mil-core:is-nonempty-expr $rmap)) None
       (let ($entry $rest) (decons-atom $rmap)
         (let (Pair $old $new) $entry
           (if (mil-ho:same-var? $v $old) (Some $new) (mil-ho:rename-lookup $v $rest))))))

; Filter out ANY binding whose old key matches a bound var in $bvars (bare OR mil:var wrapped)!
(: mil-ho:filter-rmap (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:filter-rmap $bvars $rmap)
   (if (not (mil-core:is-nonempty-expr $rmap)) ()
       (let ($entry $rest) (decons-atom $rmap)
         (let (Pair $old $new) $entry
           (if (mil-ho:var-shadowed? $old $bvars)
               (mil-ho:filter-rmap $bvars $rest)
               (let $r (mil-ho:filter-rmap $bvars $rest)
                 (mil-core:cons $entry $r)))))))

(: mil-ho:apply-rmap-list (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:apply-rmap-list $xs $rmap)
   (if (not (mil-core:is-nonempty-expr $xs)) ()
       (let ($h $t) (decons-atom $xs)
         (let* (($rh (mil-ho:apply-rmap $h $rmap))
                ($rt (mil-ho:apply-rmap-list $t $rmap)))
           (mil-core:cons $rh $rt)))))

(: mil-ho:apply-rmap (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:apply-rmap $term $rmap)
   (let $hit (mil-ho:rename-lookup $term $rmap)
     (if (mil-core:has-head $hit Some)
         (mil-core:car (mil-core:cdr $hit))
         (if (mil-core:is-var? $term) $term
             (if (not (mil-core:is-nonempty-expr $term)) $term
                 (let ($h $args) (decons-atom $term)
                   (if (or (mil-core:is-var? $h) (mil-core:is-nonempty-expr $h))
                       (let* (($rh (mil-ho:apply-rmap $h $rmap))
                              ($ra (mil-ho:apply-rmap-list $args $rmap)))
                         (mil-core:cons $rh $ra))
                       (if (if (or (mil-core:atom-eq $h @) (mil-core:atom-eq $h mil:quote)) (== (mil-core:size $args) 1) False)
                           ; Sealed unary quotation! Never rename inside quotation!
                           $term
                           (if (mil-core:atom-eq $h mil:var)
                               (let $vn (mil-core:car $args)
                                 (let $vhit (mil-ho:rename-lookup $vn $rmap)
                                   (if (mil-core:has-head $vhit Some)
                                       (let $nv (mil-core:car (mil-core:cdr $vhit)) (mil:var $nv))
                                       $term)))
                               (if (mil-core:atom-eq $h mil:bind)
                                   (let* (($bvars (mil-core:tuple-nth 0 $args))
                                          ($inner (mil-core:tuple-nth 1 $args))
                                          ($rmap2 (mil-ho:filter-rmap $bvars $rmap))
                                          ($rinner (mil-ho:apply-rmap $inner $rmap2)))
                                     (mil:bind $bvars $rinner))
                                   (let $ra (mil-ho:apply-rmap-list $args $rmap)
                                     (mil-core:cons $h $ra))))))))))))

(: mil-ho:build-rmap-avoiding (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:build-rmap-avoiding $vars $avoid)
   (if (not (mil-core:is-nonempty-expr $vars)) ()
       (let ($v $rest) (decons-atom $vars)
         (let* (($fresh-inner (if (mil-core:has-head $v mil:var)
                                  (mil-ho:fresh-avoiding (mil-core:car (mil-core:cdr $v)) $avoid)
                                  (mil-ho:fresh-avoiding $v $avoid)))
                ($fresh (if (mil-core:has-head $v mil:var) (mil:var $fresh-inner) $fresh-inner))
                ($avoid2 (mil-core:cons $fresh-inner (mil-core:cons $fresh $avoid)))
                ($tail (mil-ho:build-rmap-avoiding $rest $avoid2)))
           (mil-core:cons (Pair $v $fresh) $tail)))))

(: mil-ho:filter-not-in (-> %Undefined% %Undefined% %Undefined%))
(= (mil-ho:filter-not-in $vars $keep)
   (if (not (mil-core:is-nonempty-expr $vars)) ()
       (let ($v $rest) (decons-atom $vars)
         (let $keep-hit (mil-ho:var-shadowed? $v $keep)
           (if $keep-hit
               (mil-ho:filter-not-in $rest $keep)
               (let $r (mil-ho:filter-not-in $rest $keep)
                 (mil-core:cons $v $r)))))))

; HE polarity: keep variables in $keep free, freshen all OTHER free variables in $term
; (never bound vars, never colliding with any pre-existing name/binder in $term!).
(: mil:ho:seal-except (-> %Undefined% %Undefined% %Undefined%))
(= (mil:ho:seal-except $keep $term)
   (let* (($all-open (mil-core:tuple-dedup (mil-ho:open-vars $term ())))
          ($to-freshen (mil-ho:filter-not-in $all-open $keep))
          ($avoid (mil-core:tuple-append (mil-ho:all-names $term) $keep))
          ($rmap (mil-ho:build-rmap-avoiding $to-freshen $avoid)))
     (mil-ho:apply-rmap $term $rmap)))

; PeTTa polarity: freshen ONLY the variables listed in $freshen, keep all other variables free
; (never colliding with any pre-existing name/binder in $term!).
(: mil:ho:seal-only (-> %Undefined% %Undefined% %Undefined%))
(= (mil:ho:seal-only $freshen $term)
   (let* (($avoid (mil-core:tuple-append (mil-ho:all-names $term) $freshen))
          ($rmap (mil-ho:build-rmap-avoiding (mil-core:tuple-dedup $freshen) $avoid)))
     (mil-ho:apply-rmap $term $rmap)))

; =============================================================================
; 3. Held Conditional & Dialect-Aware Arithmetic Hooks
; =============================================================================

; Held conditional: NEVER evaluates the untaken branch!
(: mil:cond (-> %Undefined% Atom Atom %Undefined%))
(= (mil:cond $c $t $f)
   (if (mil-core:is-var? $c)
       (MilErrV1 BadCondition $c)
       (if (mil-core:is-true? $c)
           (eval $t)
           (if (mil-core:is-false? $c)
               (eval $f)
               (MilErrV1 BadCondition $c)))))

(: mil-arith:is-num? (-> %Undefined% Bool))
(= (mil-arith:is-num? $x)
   (if (mil-core:is-var? $x) False (mil-core:atom-eq (get-type $x) Number)))

(: mil-arith:is-float? (-> Number Bool))
(= (mil-arith:is-float? $x)
   (let* (($s (repr $x))
          ($s1 (str:split "." $s))
          ($s2 (str:split "e" $s))
          ($s3 (str:split "E" $s)))
     (or (> (mil-core:size $s1) 1)
         (or (> (mil-core:size $s2) 1)
             (> (mil-core:size $s3) 1)))))

(: mil-arith:int64-min (-> Number))
(= (mil-arith:int64-min) (- (- 0 9223372036854775807) 1))

(: mil-arith:max-float (-> Number))
(= (mil-arith:max-float) 1.7976931348623157e308)

(: mil-arith:dialect-bool (-> %Undefined% Bool %Undefined%))
(= (mil-arith:dialect-bool he $b) (if $b True False))
(= (mil-arith:dialect-bool petta $b) (if $b true false))

(: mil-arith:overflow-result (-> %Undefined% Bool %Undefined% %Undefined%))
(= (mil-arith:overflow-result petta $neg $detail) (MilErrV1 FloatOverflow $detail))
(= (mil-arith:overflow-result he $neg $detail)
   (let $v (if $neg (parse "-inf") (parse "inf")) (MilValV1 $v)))

(: mil-arith:add-overflows? (-> Number Number Bool))
(= (mil-arith:add-overflows? $a $b)
   (let $lim (mil-arith:max-float)
     (if (and (> $a 0) (> $b 0))
         (> $b (- $lim $a))
         (if (and (< $a 0) (< $b 0))
             (< $b (- (- 0 $lim) $a))
             False))))

(: mil-arith:mul-overflows? (-> Number Number Bool))
(= (mil-arith:mul-overflows? $a $b)
   (let* (($aa (abs-math $a))
          ($ab (abs-math $b)))
     (if (and (> $aa 1.0) (> $ab 1.0))
         (> $ab (/ (mil-arith:max-float) $aa))
         False)))

; Case-dispatched binary arithmetic (prevents HE polymorphic == BadArgType on operator symbols!)
(: mil-arith:eval-bin (-> %Undefined% %Undefined% Number Number %Undefined%))
(= (mil-arith:eval-bin $dialect $op $a $b)
   (case $op
     ((+
       (if (mil-arith:add-overflows? $a $b)
           (let $det (mil-core:cons + ($a $b)) (mil-arith:overflow-result $dialect (< $a 0) $det))
           (let $v (+ $a $b) (MilValV1 $v))))
      (-
       (let $nb (- 0 $b)
         (if (mil-arith:add-overflows? $a $nb)
             (let $det (mil-core:cons - ($a $b)) (mil-arith:overflow-result $dialect (< $a 0) $det))
             (let $v (- $a $b) (MilValV1 $v)))))
      (*
       (if (mil-arith:mul-overflows? $a $b)
           (let* (($neg (or (and (< $a 0) (> $b 0)) (and (> $a 0) (< $b 0))))
                  ($det (mil-core:cons * ($a $b))))
             (mil-arith:overflow-result $dialect $neg $det))
           (let $v (* $a $b) (MilValV1 $v))))
      (/
       (if (== $b 0)
           (let $det (mil-core:cons / ($a $b))
             (if (and (mil-core:atom-eq $dialect he) (and (mil-arith:is-float? $a) (not (== $a 0))))
                 (mil-arith:overflow-result he (< $a 0) $det)
                 (MilErrV1 DivisionByZero $det)))
           (if (and (mil-core:atom-eq $dialect he)
                    (and (not (mil-arith:is-float? $a)) (not (mil-arith:is-float? $b))))
               (if (and (== $a (mil-arith:int64-min)) (== $b -1))
                   (let $det (mil-core:cons / ($a $b)) (MilErrV1 IntegerOverflow $det))
                   (let $q (trunc-math (/ $a $b)) (MilValV1 $q)))
               (let $q (/ $a $b) (MilValV1 $q)))))
      (div
       (if (== $b 0)
           (let $det (mil-core:cons div ($a $b)) (MilErrV1 DivisionByZero $det))
           (if (and (== $a (mil-arith:int64-min)) (== $b -1))
               (let $det (mil-core:cons div ($a $b)) (MilErrV1 IntegerOverflow $det))
               (let $q (trunc-math (/ $a $b)) (MilValV1 $q)))))
      (//
       (if (== $b 0)
           (let $det (mil-core:cons // ($a $b)) (MilErrV1 DivisionByZero $det))
           (if (and (== $a (mil-arith:int64-min)) (== $b -1))
               (let $det (mil-core:cons // ($a $b)) (MilErrV1 IntegerOverflow $det))
               (let $q (trunc-math (/ $a $b)) (MilValV1 $q)))))
      (%
       (if (== $b 0)
           (let $det (mil-core:cons % ($a $b)) (MilErrV1 DivisionByZero $det))
           (if (and (mil-core:atom-eq $dialect he) (and (== $a (mil-arith:int64-min)) (== $b -1)))
               (let $det (mil-core:cons % ($a $b)) (MilErrV1 IntegerOverflow $det))
               (let $r (% $a $b) (MilValV1 $r)))))
      (mod
       (if (== $b 0)
           (let $det (mil-core:cons mod ($a $b)) (MilErrV1 DivisionByZero $det))
           (if (and (mil-core:atom-eq $dialect he) (and (== $a (mil-arith:int64-min)) (== $b -1)))
               (let $det (mil-core:cons mod ($a $b)) (MilErrV1 IntegerOverflow $det))
               (let $r (% $a $b) (MilValV1 $r)))))
      (< (let $v (mil-arith:dialect-bool $dialect (< $a $b)) (MilValV1 $v)))
      (<= (let $v (mil-arith:dialect-bool $dialect (<= $a $b)) (MilValV1 $v)))
      (> (let $v (mil-arith:dialect-bool $dialect (> $a $b)) (MilValV1 $v)))
      (>= (let $v (mil-arith:dialect-bool $dialect (>= $a $b)) (MilValV1 $v)))
      (== (let $v (mil-arith:dialect-bool $dialect (== $a $b)) (MilValV1 $v)))
      (!= (let $v (mil-arith:dialect-bool $dialect (not (== $a $b))) (MilValV1 $v)))
      (min (let $v (if (<= $a $b) $a $b) (MilValV1 $v)))
      (max (let $v (if (>= $a $b) $a $b) (MilValV1 $v)))
      ($other
       (let $det ($dialect $op ($a $b)) (MilErrV1 UnsupportedOp $det))))))

(: mil:arith:eval (-> %Undefined% Atom %Undefined% %Undefined%))
(= (mil:arith:eval $dialect $op $args)
   (if (not (or (mil-core:atom-eq $dialect petta) (mil-core:atom-eq $dialect he)))
       (MilErrV1 UnsupportedDialect $dialect)
       (if (not (mil-core:is-expr? $args))
           (let $det ($op $args) (MilErrV1 BadArgType $det))
           (let $n (mil-core:size $args)
             (if (== $n 1)
                 (let $a (mil-core:car $args)
                   (if (not (mil-arith:is-num? $a))
                       (let $det ($op $args) (MilErrV1 BadArgType $det))
                       (case $op
                         ((neg (let $v (- 0 $a) (MilValV1 $v)))
                          (abs (let $v (abs-math $a) (MilValV1 $v)))
                          ($other (let $det ($dialect $op $args) (MilErrV1 UnsupportedOp $det)))))))
                 (if (== $n 2)
                     (let* (($a (mil-core:tuple-nth 0 $args))
                            ($b (mil-core:tuple-nth 1 $args)))
                       (if (and (mil-arith:is-num? $a) (mil-arith:is-num? $b))
                           (mil-arith:eval-bin $dialect $op $a $b)
                           (let $det ($op $args) (MilErrV1 BadArgType $det))))
                     (let $det ($op $args) (MilErrV1 BadArgType $det))))))))

; =============================================================================
; 4. Choice & Atomic Commit Hooks
; =============================================================================

(: mil:choice:bag (-> Atom %Undefined%))
(= (mil:choice:bag $expr) (collapse (eval $expr)))

(: mil:choice:once (-> Atom %Undefined%))
(= (mil:choice:once $expr) (collapse (once (eval $expr))))

; Real bounded, resumable stream execution backed by CeTTa's native `work` module!
; NEVER calls unbounded `collapse` before budgeting (safe on infinite streams!).
(: mil-work:take-result (-> %Undefined% %Undefined% Number %Undefined%))
(= (mil-work:take-result $h $res $n)
   (case $res
     (((taken $vals complete)
       (let* (($_c (work-cancel $h))
              ($k (mil-core:size $vals))
              ($st (stats (taken $k) (budget $n) (finished True))))
         (MilCompleteV1 $vals $st)))
      ((taken $vals $status)
       (let* (($k (mil-core:size $vals))
              ($pw (PendingWork $h))
              ($cell (mil-cell:new $pw))
              ($cursor (MilCursorV1 $cell work))
              ($st (stats (taken $k) (budget $n) (status $status) (finished False))))
         (MilPendingV1 $cursor $vals $st)))
      ($other (let $e (WorkTakeError $other) (MilErrorV1 $e))))))

(: mil:choice:budget (-> Number Atom %Undefined%))
(= (mil:choice:budget $n $expr)
   (if (< $n 0)
       (let $e (InvalidBudget $n) (MilErrorV1 $e))
       (let* (($h (work-new (eval $expr)))
              ($res (work-take $h $n)))
         (mil-work:take-result $h $res $n))))

(: mil-work:resume-cursor (-> %Undefined% Number %Undefined%))
(= (mil-work:resume-cursor $cursor $budget)
   (if (not (mil-core:has-head $cursor MilCursorV1))
       (let $e (InvalidCursor $cursor) (MilErrorV1 $e))
       (let* (($cell (mil-core:tuple-nth 0 (mil-core:cdr $cursor)))
              ($state (mil-cell:get $cell)))
         (case $state
           (((Completed $res) $res)
            ((PendingWork $h)
             (let $res (work-take $h $budget)
               (case $res
                 (((taken $vals complete)
                   (let* (($_c (work-cancel $h))
                          ($k (mil-core:size $vals))
                          ($st (stats (taken $k) (budget $budget) (finished True)))
                          ($out (MilCompleteV1 $vals $st))
                          ($_2 (mil-cell:set $cell (Completed $out))))
                     $out))
                  ((taken $vals $status)
                   (let* (($k (mil-core:size $vals))
                          ($st (stats (taken $k) (budget $budget) (status $status) (finished False))))
                     (MilPendingV1 $cursor $vals $st)))
                  ($other (let $e (WorkTakeError $other) (MilErrorV1 $e)))))))
            ((PendingChoice $rest)
             (let $rem-n (mil-core:size $rest)
               (if (<= $rem-n $budget)
                   (let* (($st (stats (taken $rem-n) (remaining 0) (finished True)))
                          ($out (MilCompleteV1 $rest $st))
                          ($_1 (mil-cell:set $cell (Completed $out))))
                     $out)
                   (let* (($head (mil-core:tuple-take $budget $rest))
                          ($tail (mil-core:tuple-drop $budget $rest))
                          ($rem2 (- $rem-n $budget))
                          ($_1 (mil-cell:set $cell (PendingChoice $tail)))
                          ($st (stats (taken $budget) (remaining $rem2) (finished False))))
                     (MilPendingV1 $cursor $head $st)))))
            ($other (let $e (UnknownCursorState $other) (MilErrorV1 $e))))))))

(: mil:choice:resume (-> %Undefined% Number %Undefined%))
(= (mil:choice:resume $pending-or-cursor $n)
   (if (mil-core:has-head $pending-or-cursor MilPendingV1)
       (mil-work:resume-cursor (mil-core:tuple-nth 0 (mil-core:cdr $pending-or-cursor)) $n)
       (if (mil-core:has-head $pending-or-cursor MilCursorV1)
           (mil-work:resume-cursor $pending-or-cursor $n)
           (let $e (InvalidCursor $pending-or-cursor) (MilErrorV1 $e)))))

; Sync head/latest indexes and bump epoch ONLY when underlying space actually mutated!
(: mil-store:sync-if-changed (-> %Undefined% %Undefined% %Undefined% %Undefined% Number Bool))
(= (mil-store:sync-if-changed $sp $ep $hidx $lidx $rev0)
   (let $rev1 (_minimal-space-revision $sp)
     (if (not (== $rev0 $rev1))
         (let* (($_1 (mil-store:sync-head-index $sp $hidx))
                ($_2 (mil-store:sync-latest-index $sp $lidx))
                ($_3 (mil-store:bump-epoch $ep)))
           True)
         False)))

; Insert atoms into a set/monotone destination space with exact deduplication, returning count added.
(: mil-store:add-set-dedup (-> %Undefined% %Undefined% Number Number))
(= (mil-store:add-set-dedup $dsp $atoms $acc)
   (if (not (mil-core:is-nonempty-expr $atoms)) $acc
       (let ($a $rest) (decons-atom $atoms)
         (if (mil-store:has-exact? $dsp $a)
             (mil-store:add-set-dedup $dsp $rest $acc)
             (let $_1 (add-atom $dsp $a)
               (mil-store:add-set-dedup $dsp $rest (+ $acc 1)))))))

; Resolve a raw space handle destination to its registered MilStoreV1 if managed,
; so passing either $b or its raw space handle enforces set/monotone uniqueness,
; index consistency, and epoch preservation identically!
(: mil-store:resolve-managed-dest (-> %Undefined% %Undefined%))
(= (mil-store:resolve-managed-dest $dest)
   (if (mil-core:is-var? $dest) $dest
       (if (mil-core:has-head $dest MilStoreV1) $dest
           (let $hits (collapse (match &mil-managed-stores (managed-store $dest $dk $dep $dh $dl) (MilStoreV1 $dk $dest $dep $dh $dl)))
             (if (> (mil-core:size $hits) 0) (mil-core:car $hits) $dest)))))

; Atomic multi-space commit backed directly by CeTTa's native `transform`!
; Atom-typed $sources and $tmpl ensure zero eager evaluation of open patterns/templates.
; Snapshots _minimal-space-revision on EVERY registered MilStoreV1 before commit and
; resyncs head/latest indexes & monotonic epochs on EVERY store whose revision changed:
;   - Read-only commits NEVER bump any epoch!
;   - Multi-space commits (e.g. primary $a + secondary (take $sp_b ...) / (make $sp_c ...))
;     automatically resync & bump ALL mutated managed stores!
;   - Raw space handles belonging to a registered MilStoreV1 resolve to that managed
;     store, enforcing `set`/`monotone` uniqueness and preserving epochs cleanly!
(: mil:commit (-> %Undefined% Atom Atom %Undefined% %Undefined%))
(= (mil:commit (MilStoreV1 $skind $ssp $sep $shidx $slidx) $sources $tmpl $dest)
   (let $snaps (mil-store:snapshot-all-managed)
     (if (or (mil-core:atom-eq $dest caller) (mil-core:atom-eq $dest tf:caller))
         (let* (($res (collapse (transform $ssp $sources $tmpl)))
                ($_s (mil-store:sync-all-changed $snaps)))
           $res)
         (let $rdest (mil-store:resolve-managed-dest $dest)
           (if (mil-core:has-head $rdest MilStoreV1)
               (let (MilStoreV1 $dkind $dsp $dep $dhidx $dlidx) $rdest
                 (if (or (mil-core:atom-eq $dkind set) (mil-core:atom-eq $dkind monotone))
                     (let* (($tmp (new-space))
                            ($_t (collapse (transform $ssp $sources $tmpl $tmp)))
                            ($produced (collapse (get-atoms $tmp)))
                            ($added (mil-store:add-set-dedup $dsp $produced 0))
                            ($_s (mil-store:sync-all-changed $snaps)))
                       $added)
                     (let* (($cnt (collapse (transform $ssp $sources $tmpl $dsp)))
                            ($_s (mil-store:sync-all-changed $snaps)))
                       (if (> (mil-core:size $cnt) 0)
                           (let $c0 (mil-core:car $cnt) (if (mil-arith:is-num? $c0) $c0 0))
                           0))))
               ; Unmanaged raw space or callback destination: still sync & bump ALL mutated managed stores!
               (let* (($raw (collapse (transform $ssp $sources $tmpl $dest)))
                      ($_s (mil-store:sync-all-changed $snaps)))
                 (if (== (mil-core:size $raw) 1) (mil-core:car $raw) $raw)))))))
