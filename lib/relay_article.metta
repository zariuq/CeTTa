; Interpret a replayed derivation in premise order. Resolve the rule
; labels in the selected image, including shared declarations. Step
; positions start at 1; inference ordinals start at 0.
!(import! &self relay (reverse))
!(import! &self theory)
!(import-as! &self evidence ev)

(= (article:rules $name)
   (reverse (foldl-atom (theory:forms $name) () $seq $r
     (if (== (car-atom $r) infer) (cons-atom (index-atom $r 1) $seq) $seq))))

; Term and context tables precede the numbered steps. Only read their
; references after the receiving checker has replayed the article.
(= (article:body $proof)
   (let $rs (cdr-atom $proof)
      (if (== (car-atom (car-atom $rs)) terms) (cdr-atom $rs) $rs)))
(= (article:rows $proof)
   (let $rs (article:body $proof)
      (if (== (car-atom (car-atom $rs)) contexts) (cdr-atom $rs) $rs)))

(= (article:context $table $ref)
   (if (== (get-metatype $ref) Expression) $ref
     (if (== $ref 0) (quote (context))
       (let ($outer $more) (decons-atom (cdr-atom (index-atom $table $ref)))
         (union-atom (article:context $table $outer) $more)))))

; Preserve premise order and multiplicity, even if a node has
; several incoming edges. An assumption is a leaf, not a rule id.
(= (article:walk $proof $step $config)
   (car-atom (foldl-atom (article:rows $proof) () $rev $row
     (let* (($parents (if (== (car-atom $row) assumption) () (cdr-atom (index-atom $row 4))))
            ($n (size-atom $rev))
            ($args (map-atom $parents $p (index-atom $rev (- $n $p))))
            ($value ($step $config $row $args)))
        (cons-atom $value $rev)))))

(= (article:labelled (Using $rules $step) $row $args)
   (let $label (if (== (car-atom $row) assumption)
                  (Assumption (index-atom $row 1) (index-atom $row 2))
                  (index-atom $rules (index-atom $row 2)))
     ($step $label $args)))

(= (article:fold $rules $proof $step)
   (article:walk $proof article:labelled (Using $rules $step)))

(= (article:read $name $claim $proof $budget $step)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $ok) (article:fold (article:rules $name) $proof $step))
      ($other $other))))

; A profile may import more than one article uses. Inspect the checked
; replay rows, not their displayed conclusions. Local assumptions do not
; name global rules. These labels do not identify a theory revision,
; the constants in a question or its transitive axiom dependencies.
(= (article:use-step $rules $state $row)
   (case $state
     (((Rules $seen)
        (case (car-atom $row)
          ((assumption $state)
           (inference
             (let $name (index-atom $rules (index-atom $row 2))
                (Rules (ev:insert $seen $name))))
           ($other (Outside article-format)))))
      ($other $state))))

(= (article:usage $name $claim $proof $budget)
   (case (theory:replay $name $claim $proof $budget)
     (((Checked $source)
        (let $rules (article:rules $source)
           (foldl-atom (article:rows $proof) (Rules ()) $seen $row
             (article:use-step $rules $seen $row))))
      ($other $other))))

; A misspelled exclusion is not an empty policy. A blocked article
; does not decide whether some different proof could meet the policy.
(= (article:excluding $name $claim $proof $budget $without)
   (if (and (theory:closed $without) (== (get-metatype $without) Expression))
     (case (article:usage $name $claim $proof $budget)
       (((Rules $used)
          (if (or (== $without ()) (ev:subset $without (article:rules $name)))
            (let $conflicts (filter-atom $used $rule (ev:has $without $rule))
              (if (== $conflicts ()) (Reviewed $name $used) (Blocked $name $conflicts)))
            (Outside rule-list)))
        ($other $other)))
     (Outside rule-list)))

; A proof operation records only the assignments the premises cannot
; supply. The two compiled pages fix the layout. Assignment numbers
; refer to article rows, including the intervening assumption leaves.
(= (article:columns $proof $instances)
   (let (Columns $rev $rest)
     (foldl-atom (article:rows $proof) (Columns (()) (cdr-atom $instances)) $state $row
       (let (Columns $rows $pending) $state
         (if (== (car-atom $row) assumption)
           (Columns (cons-atom () $rows) $pending)
           (let ((instance $i $rule $values) $tail) (decons-atom $pending)
             (Columns (cons-atom $values $rows) $tail)))))
     (reverse $rev)))

; Proof binders and object binders occupy different namespaces in an
; article. Interleave them in the order of the constructor telescope.
; A hypothesis can have a different position in an extended context.
; Resolve its local position to the fact before looking up its binder.
(= (article:locals $outer $scope $row $names $contexts)
   (if (== $scope ()) $outer
     (let* (($ctx (cdr-atom (article:context $contexts (theory:last (index-atom $row 1)))))
            ($vars (reverse (filter-atom $ctx $x (== (car-atom $x) binding))))
            ($hyps (reverse (filter-atom $ctx $x (== (car-atom $x) hypothesis))))
            ((Locals $rev $left $unused)
             (foldl-atom (reverse $scope) (Locals () $vars $hyps) $acc $kind
               (let (Locals $xs $vs $hs) $acc
                 (if (== $kind Hyp)
                   (let ($h $tail) (decons-atom $hs)
                     (Locals (cons-atom $h $xs) $vs $tail))
                   (let ((binding $name $sort) $tail) (decons-atom $vs)
                     (let $key (if (== $names ()) $name (index-atom $names $name))
                       (Locals (cons-atom $key $xs) $tail $hs))))))))
       (union-atom (reverse $rev) $outer))))

; Existing local indices belong to the written assignment. Resolve
; fresh names outside them, then use the ordinary scoped term reader.
(= (article:index $keys $x $depth)
   (foldl-atom (range-atom 0 (size-atom $keys)) $x $v $i
     (if (== (index-atom $keys $i) $x)
         (str:string->symbol (format-args "^{}" ((+ $depth $i)))) $v)))
(= (article:field $keys $raw $depth)
   (if (== $keys ()) $raw
     (if (== (get-metatype $raw) Expression)
        (let* ((($op $args) (decons-atom $raw))
               ($d (if (== $op lam) (+ $depth 1) $depth)))
          (cons-atom $op (map-atom $args $x (article:field $keys $x $d))))
        (article:index $keys $raw $depth))))

; A compact article and its replayed assignments have distinct
; dictionaries. Local names have the same meaning in each.
(= (article:names $table)
   (map-atom $table $t
     (case $t
       (((name $i) (str:string->symbol (format-args "@{}" ($i))))
        ($other $other)))))

(= (article:record $layout $proof $instances $budget)
   (let* (($rows (article:rows $proof))
          ($first (car-atom (article:body $proof)))
          ($contexts (if (== (car-atom $first) contexts) $first ()))
          (($terms $names $data) (case $instances
             (((Shared $dictionary $root $table)
               ((article:names $dictionary) (article:names (index-atom $proof 1)) $table))
              ($plain (() () $plain)))))
          ($book (Book $layout (cons-atom derivation $rows)
                       (article:columns $proof $data) $terms $names $contexts)))
     (article:write-at $book (size-atom $rows) () $budget)))

; Charge each occurrence as we unfold a DAG, even if several premise
; slots cite the same row. Only a replayed article enters this walk.
(= (article:write-at $book $id $keys $budget)
   (if (<= $budget 0) (Pending output)
     (let* (((Book $layout $proof $columns $terms $names $contexts) $book)
            ($row (index-atom $proof $id))
            ($left (- $budget 1)))
       (if (== (car-atom $row) assumption)
         (let $ctx (article:context $contexts (theory:last (index-atom $row 1)))
           (Read (article:index $keys (index-atom $ctx (index-atom $row 2)) 0) $left))
         (let* ((($op $slots $scopes) (index-atom $layout (index-atom $row 2)))
                ($values (index-atom $columns $id))
                ($fields (map-atom $slots $i (index-atom (index-atom $values $i) 1)))
                ($parents (cdr-atom (index-atom $row 4))))
           (case (if (== $terms ()) (Read $fields $left)
                     (theory:cells $terms (size-atom $terms) $fields $left))
             (((Read $raw $fuel)
               (let $args (map-atom $raw $x (article:field $keys $x 0))
                 (article:premises $book $keys $parents $scopes (cons-atom $op $args) $fuel)))
              ($bad $bad))))))))

(= (article:premises $book $keys $parents $scopes $head $budget)
   (if (not (== (size-atom $parents) (size-atom $scopes))) (Outside premises)
     (let (Book $layout $proof $columns $terms $names $contexts) $book
       (foldl-atom (range-atom 0 (size-atom $parents)) (Read $head $budget) $state $i
         (case $state
           (((Read $args $fuel)
             (let* (($k (index-atom $parents $i))
                    ($scope (index-atom $scopes $i))
                    ($env (article:locals $keys $scope (index-atom $proof $k) $names $contexts)))
               (case (article:write-at $book $k $env $fuel)
                 (((Read $p $n)
                   (let $body (foldl-atom $scope $p $b $arg (quote (lam $b)))
                     (Read (union-atom $args (cons-atom $body ())) $n)))
                  ($bad $bad)))))
            ($bad $bad)))))))

; A single elaboration may still name helpers in a definition's body.
; Keep the first reading and its type. Expand transparent references in
; the same Space until another pass leaves the syntax unchanged. Bound
; this work independently of the subsequent proof search.
(= (article:expand $sp $type $first $term $left)
   (if (<= $left 0) (Pending expansion)
     (case (in $sp (type:elaborate $term))
       (((Elaborated $T $next)
         (if (== $type $T)
           (if (== $term $next)
             (case (in $sp (type:equal $type $first $next))
               (((Equal $ok) (quote (has $next $type)))
                ($other $other)))
             (article:expand $sp $type $first $next (- $left 1)))
           (Outside changed-type)))
        ($other $other)))))

; This constructs a question. Only the chosen page can certify it.
(= (article:question $sp $source $passes)
   (if (<= $passes 0) (Pending expansion)
     (case (in $sp (type:elaborate $source))
       (((Elaborated $type $term)
         (article:expand $sp $type $term $term (- $passes 1)))
        ($other $other)))))

(= (article:certify $name $claim $budget)
   (article:publish $name $claim Explain $budget))

; The sender supplies a term. The receiving page decides which proof,
; if any, certifies its elaborated judgment.
(: article:arguments (AbtSignatures
   (AbtSignature article:derive (Fields page term passes budget) Bind0)
   (AbtSignature article:receive (Fields page request) Bind0)))
(: (Strategy article:derive) (seq page passes budget))
(: (Strategy article:receive) (seq page))
(= (article:derive $name $term $passes $budget)
   (case (article:question &self $term $passes)
     (((has $body $type) (article:certify $name (quote (has $body $type)) $budget))
      ($other $other))))

(= (article:receive $name $request)
   (case $request
     (((Derive $term $passes $budget) (article:derive $name $term $passes $budget))
      ((Certify $claim $budget) (article:certify $name $claim $budget))
      ($other (Outside request)))))

(= (article:export $name $claim $proof $budget)
   (article:publish $name $claim (quote (Instances $proof)) $budget))

; A proposed term has no authority until the generated checker accepts
; it at the original conclusion, including all of the caller's inputs.
(= (article:publish $name $claim $action $budget)
   (case (theory:proof-layout $name)
     (((ProofLayout $target $layout)
       (case (theory:request $name $claim $budget $action)
         (((Evidence $n $goal $proof $instances)
           (case (article:record $layout $proof $instances $budget)
             (((Read $raw $left)
               (let* (($term (theory:read-result $raw))
                      (($op $args) (decons-atom $claim))
                      ($full (cons-atom $op (cons-atom $term $args))))
                 (case (theory:check $target $full $budget)
                   (((Checked $ok) (quote (Certified $target $full)))
                    ((NotDerived $no) (Rejected proof-term))
                    ($bad $bad)))))
              ($bad $bad))))
          ($bad $bad))))
      ($other (Outside proof-layout)))))
