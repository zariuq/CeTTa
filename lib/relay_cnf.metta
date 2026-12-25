; The tagged compact reader distinguishes names and variables before
; any lowering. Give each clause its own variable environment. The
; function/predicate alphabet is disjoint from instruction names.
!(import-as! &self lib_tptp tptp)
!(import-as! &self saturation gc)
!(import-as! &self superposition sp)
!(import-as! &self clauses cl)
!(import! &self clauses (eq))
!(import-as! &self clause-check check)

(= (cnf:variables $e $acc)
  (if (cl:sequence $e)
      (case $e
        (((var $name)
            (if (gc:contains $acc $name) $acc (cons-atom $name $acc)))
         ($other (foldl-atom $e $acc $vars $x (cnf:variables $x $vars)))))
      $acc))

(= (cnf:var $env $name)
   (foldl-atom $env () $out (Slot $n $v) (if (== $n $name) $v $out)))
(= (cnf:symbol $name) (str:string->symbol (str:concat "cnf." $name)))
(= (cnf:tree $env $e)
   (case $e
     (((var $name) (cnf:var $env $name))
      ((word $name) (cnf:symbol $name))
      ($other
         (if (and (cl:sequence $e) (not (== $e ())))
           (let ($f $args) (decons-atom $e)
             (case $f
               (((word $name)
                 (cons-atom (cnf:symbol $name)
                     (map-atom $args $x (cnf:tree $env $x))))
                ($bad ()))))
           ())))))

(= (cnf:literal $env $e)
   (case $e
      (((≈ $l $r) (Pos (eq (cnf:tree $env $l) (cnf:tree $env $r))))
       ((≉ $l $r) (Neg (eq (cnf:tree $env $l) (cnf:tree $env $r))))
       ((¬ (≈ $l $r)) (Neg (eq (cnf:tree $env $l) (cnf:tree $env $r))))
       ((¬ (≉ $l $r)) (Pos (eq (cnf:tree $env $l) (cnf:tree $env $r))))
       ((¬ $x) (Neg (cnf:tree $env $x)))
       ($p (Pos (cnf:tree $env $p))))))

(= (cnf:read-clause $d)
  (if (cl:sequence $d)
    (let ($or $items) (decons-atom $d)
      (if (== $or ∨)
         (let* (($names (cnf:variables $items ()))
                ($env (map-atom $names $n (Slot $n (copy_term $local))))
                ($ls (filter-atom $items $x (not (== $x (defined "false"))))))
            (map-atom $ls $x (cnf:literal $env $x)))
         Unsupported))
    Unsupported))

(= (cnf:record $r)
   (case $r
     (((cnf $name $role $d)
       (if (gc:contains (axiom hypothesis negated_conjecture lemma plain assumption definition) $role)
           (cnf:read-clause $d) Unsupported))
      ($other Unsupported))))

(= (cnf:name $entries $f $args)
   (let $entry (cons-atom $f (cons-atom (size-atom $args) ()))
        (if (gc:contains $entries $entry) $entries (cl:append $entries (cons-atom $entry ())))))

(= (cnf:function $entries $x)
   (if (cl:variable $x) $entries
     (case (sp:node $x)
       (((Node $f $args)
         (foldl-atom $args (cnf:name $entries $f $args) $fs $arg (cnf:function $fs $arg)))
        ($bad (cons-atom Invalid $entries))))))

(= (cnf:declare (Signature $fs $ps) ($sign $atom))
   (case (sp:node $atom)
     (((Node $f $args)
        (Signature (foldl-atom $args $fs $old $arg (cnf:function $old $arg))
           (if (== $f eq) $ps (cnf:name $ps $f $args))))
      ($bad (Signature $fs (cons-atom Invalid $ps))))))

(= (cnf:problem $reader $text)
   (let $records (tptp:read-text $reader tagged $text)
     (if (== (get-metatype $records) List)
       (let $rows (map-atom (tuple:from $records) $r (cnf:record $r))
         (if (gc:contains $rows Unsupported) Unsupported
            (let $sig (foldl-atom $rows (Signature () ()) $prev $clause
                           (foldl-atom $clause $prev $s $lit (cnf:declare $s $lit)))
               (if (check:valid-input $sig $rows) (Problem $sig $rows) Unsupported))))
       (ParseIssue $records))))

(= (cnf:prove $reader $policy $limit $mode $text)
   (case (cnf:problem $reader $text)
     (((Problem $sig $clauses) (gc:search $mode $policy $limit $sig $clauses))
      ($other $other))))
