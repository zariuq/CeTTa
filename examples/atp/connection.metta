!(import! &self ./matrix.metta)
!(import! &self ./connection_check.metta)

; A connection opens one literal in an input. Or contributes a side
; obligation. And allows either conjunct. Keep nested paths, with no
; distribution or whole-problem CNF expansion.
(= (cx:ports (pos $x)) (Port () (pos $x) ()))
(= (cx:ports (neg $x)) (Port () (neg $x) ()))
(= (cx:ports (Or $a $b)) (cx:under L $a ($b)))
(= (cx:ports (Or $a $b)) (cx:under R $b ($a)))
(= (cx:ports (And $a $b)) (cx:under L $a ()))
(= (cx:ports (And $a $b)) (cx:under R $b ()))
; Close inner obligations before returning to an enclosing disjunction.
(= (cx:under $side $formula $siblings)
   (let (Port $address $lit $rest) (cx:ports $formula)
      (Port (cons-atom $side $address) $lit (matrix:append $rest $siblings))))

;; Take the parameters before a port is unified. One fresh occurrence
;; supplies its literal, the other obligations and the witness tuple.
(= (cx:index-row $index $id $formula)
   (if (and (matrix:ground $id) (matrix:shape $formula))
       (let* (($args (matrix:parameters $formula ()))
              ($_root (add-atom $index (start $id $formula $args)))
              ($_ports (collapse
                 (let (Port $address $lit $rest) (cx:ports $formula)
                   (add-atom $index (port $lit $id $address $args $rest))))))
          (Key $id))
       Invalid))
(= (cx:index $source)
   (let* (($index (new-space))
          ($keys (collapse (match $source (row $id $body) (cx:index-row $index $id $body))))
          ($ids (collapse (unique (let (Key $id) (superpose $keys) $id)))))
      (if (== (size-atom $keys) (size-atom $ids)) (Indexed $index $ids) InvalidMatrix)))

(= (cx:ancestor $wanted $path $index)
   (if (== $path ()) (empty)
       (let ($wanted $rest) (decons-atom $path) $index)))
(= (cx:ancestor $wanted $path $index)
   (if (== $path ()) (empty)
       (let ($_head $rest) (decons-atom $path)
         (cx:ancestor $wanted $rest (+ $index 1)))))

; Substitutions can reach both waiting jobs and earlier uses of a row.
; Carry both through each alternative, including a reduction that opens
; no rows. The caller of collapse cannot recover these bindings later.
(= (cx:actions $index (Bottom) $path $tail $uses) (Step Close $tail $uses))
(= (cx:actions $index (Or $a $b) $path $tail $uses)
   (Step Split (cx:push ($a $b) $path $tail) $uses))
(= (cx:actions $index (And $a $b) $path $tail $uses)
   (Step Left (cons-atom (Job $a $path) $tail) $uses))
(= (cx:actions $index (And $a $b) $path $tail $uses)
   (Step Right (cons-atom (Job $b $path) $tail) $uses))
(= (cx:actions $index $lit $path $tail $uses)
   (let $opposite (matrix:dual $lit)
     (let $level (cx:ancestor $opposite $path 0)
       (Step (Reduce $level) $tail $uses))))
(= (cx:actions $index $lit $path $tail $uses)
   (let $opposite (matrix:dual $lit)
     (match $index (port $opposite $id $address $args $rest)
       (Step (Extend $id $address) (cx:push $rest (cons-atom $lit $path) $tail)
             (cons-atom $args $uses)))))

; Check regularity at visit time, comparing literals by identity. Every
; open job needs at least one action. Finish the tuples at the leaf so a
; late binding on one branch can still determine a previous argument.
(= (cx:next $index $work $uses $fuel)
   (if (< $fuel (size-atom $work)) (empty)
       (let ((Job $lit $path) $tail) (decons-atom $work)
         (if (matrix:has $lit $path) (empty)
             (cx:actions $index $lit $path $tail $uses)))))
(= (cx:leaf $uses)
   (Found () (foldl-atom $uses () $out $args (cons-atom (matrix:close $args) $out))))

; Enumerate all articles up to the action bound.
(= (cx:walk $index $work $uses $fuel)
   (if (== $work ()) (cx:leaf $uses)
       (let* (((Step $action $next $updated) (cx:next $index $work $uses $fuel))
              ((Found $steps $choices) (cx:walk $index $next $updated (- $fuel 1))))
          (Found (cons-atom $action $steps) $choices))))
(= (cx:search $source $start $fuel)
   (let (Indexed $index $_ids) (cx:index $source)
     (match $index (start $start $formula $args)
       (let (Found $steps $choices) (cx:walk $index ((Job $formula ())) ($args) $fuel)
         (Evidence (Connection $start $steps) $choices)))))

; First success uses the same relation. Materialize only the immediate
; alternatives, so the first proof does not require exhausting a contour.
(= (cx:first $index $work $uses $fuel)
   (if (== $work ()) (cx:leaf $uses)
       (let $next (collapse (cx:next $index $work $uses $fuel))
          (cx:try $index $next (- $fuel 1)))))
(= (cx:try $index $branches $left)
   (if (== $branches ()) Miss
       (let ((Step $action $work $uses) $more) (decons-atom $branches)
         (case (cx:first $index $work $uses $left)
           ((Miss (cx:try $index $more $left))
            ((Found $steps $choices) (Found (cons-atom $action $steps) $choices)))))))
(= (cx:roots $index $starts $fuel)
   (if (== $starts ()) Miss
       (let* ((($start $more) (decons-atom $starts))
              ((Root $formula $args) (match $index (start $start $f $as) (Root $f $as))))
         (case (cx:first $index ((Job $formula ())) ($args) $fuel)
           ((Miss (cx:roots $index $more $fuel))
            ((Found $steps $choices) (Evidence (Connection $start $steps) $choices)))))))

; A caller using a different checker can consume cx:find directly.
(= (cx:deepen $index $starts $fuel $limit)
   (case (cx:roots $index $starts $fuel)
     ((Miss (if (>= $fuel $limit) (NoProofWithin $limit)
              (cx:deepen $index $starts (+ $fuel 1) $limit)))
      ($proof $proof))))
(= (cx:find $source $starts $fuel $limit)
   (case (cx:index $source)
     (((Indexed $index $ids)
        (if (foldl-atom $starts True $ok $s (and $ok (matrix:has $s $ids)))
            (cx:deepen $index $starts $fuel $limit)
            InvalidMatrix))
      ($error $error))))
(= (cx:begin $source $starts $fuel $limit)
   (case (cx:find $source $starts $fuel $limit)
     (((Evidence $article $tuples)
        (let $proof (Evidence $article $tuples)
          (if (== (collapse (cx:verify $source $proof)) (Accepted))
              (Refuted $proof)
              (Rejected $proof))))
      ($other $other))))
(= (cx:attempt $source $start $fuel)
   (cx:begin $source ($start) $fuel $fuel))
(= (cx:solve $source $starts $limit)
   (cx:begin $source $starts 0 $limit))
