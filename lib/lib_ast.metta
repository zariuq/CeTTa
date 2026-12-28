; Sorted binding ASTs (ABTs) as structured MeTTa data backed by authored GSLT
; definitions (langdef/ast/ast_core_v1.metta) and certified deterministic
; equations (langdef/ast/ast_operations_v1.metta).
;
; Dual-lane shared source (base HE). Generate the PeTTa spelling via:
;   python3 tools/library_spelling.py lib/lib_ast.metta lib/petta/lib_ast.metta
;
; The term algebra (exact 1-to-1 bijection with AstCoreV1):
;   (fvar NAME)               free variable / metavariable (String)
;   (bvar INDEX)              de Bruijn bound variable (Integer >= 0)
;   (apply LABEL ARGS)        application (String|Symbol, LCons/LNil)
;   (coll KIND ELEMS REST)    collection (bag|set|vec, LCons/LNil, none|(some String))
;   (lambda HINT BODY)        single binder (none|(some String), depth +1)
;   (mlambda K HINTS BODY)    multi-binder (Integer >= 0, LNil or K Strings, depth +K)
;   (subst BODY VAL)          explicit substitution (BODY at depth +1, VAL at depth +0)
;   (spanned TERM (span S E)) source-spanned wrapper (0 <= S <= E)
;   (lit-int N)               ground integer leaf
;   (lit-string S)            ground string leaf
;   (lit-symbol S)            ground symbol-name leaf
;
; Semantics notes:
;   - ast:open follows the standard locally-nameless ambient depth-0 convention:
;     replacement VAL is scoped at ambient depth 0 and shifted up by current
;     binder depth K, so (ast:open 0 u (ast:close 0 x t)) == (ast:subst x u t).
;   - Collection rest variables in (coll K ELEMS (some R)):
;       * ast:subst / ast:subst-many splices same-kind (coll K ES2 R2), renames
;         (fvar R2), and faults fail-closed (invalid-rest-subst) on other terms.
;       * ast:close faults fail-closed (cannot-close-rest) if closing R.
;   - In HE, passing a raw (Error ...) atom inside an AST argument evaluates
;     (Error ...) in the caller before entering ast:* (HE's native Error law);
;     AST:Fault retains its payload inertly without leaking raw Error atoms.
;   - HE inert-data boundary: ast:list->tuple, ast:tuple->list, ast:listval->list,
;     and ast:dedup-fast preserve received data inertly via Atom-typed parameters
;     and List values. However, once an Expression tuple with an active head
;     (such as + or a user function) is returned to an untyped HE caller
;     expression (e.g. (wrap $t) or (LCons $t ...)), ordinary HE caller-side
;     argument evaluation will still evaluate $t; keep such sequences as inert
;     List values via ast:list->listval when passing them through untyped HE code.

!(import! &self langdef)
!(import! &self str)
!(import! &self list)

; Faults retain their payload as inert data in HE and PeTTa.
(: AST:Fault (-> Atom Atom Atom))

; Native conversion for assembling inert Transform program forms.
(: __cetta_lib_list_to_expression (-> Atom Atom))

; ---- Structural lists, inert sequences and stable deduplication ----

(= (ast-internal:lv-cons $h $t) (eval (cons-atom $h $t)))

; HE evaluates the argument where the call stands, so a library that was
; imported into a space of its own finds its operations.
(: ast-internal:lv->expr (-> %Undefined% Atom))
(= (ast-internal:lv->expr $lv)
   (function (chain (eval (__cetta_lib_list_to_expression $lv)) $r (return $r))))

(= (ast-internal:fault-lv $stage $detail)
   (ast-internal:lv-cons AST:Fault
     (ast-internal:lv-cons $stage
       (ast-internal:lv-cons $detail (list:from ())))))

(= (ast:list-reverse-acc LNil $acc) $acc)
(= (ast:list-reverse-acc (LCons $h $t) $acc) (ast:list-reverse-acc $t (LCons $h $acc)))
(= (ast:list-reverse $xs) (ast:list-reverse-acc $xs LNil))

(= (ast:list-append LNil $ys) $ys)
(= (ast:list-append (LCons $h $t) $ys) (LCons $h (ast:list-append $t $ys)))

(= (ast:list-length-acc LNil $acc) $acc)
(= (ast:list-length-acc (LCons $_ $t) $acc) (ast:list-length-acc $t (+ $acc 1)))
(= (ast:list-length $xs) (ast:list-length-acc $xs 0))

; Convert LCons/LNil to an inert CeTTa List value (never evaluated in HE even
; when the first element is +, not, or a user-defined function).
(= (ast:list->listval $xs)
   (case $xs
     ((LNil (list:from ()))
      ((LCons $h $t)
       (case (ast:list->listval $t)
         (((AST:Fault $s $d) (AST:Fault $s $d))
          ($ok (ast-internal:lv-cons $h $ok)))))
      ($bad (AST:Fault "invalid-list" $bad)))))

; Finish the tail before returning the cell. Even a nested element may be
; an operation in the host language, so return the cell without reducing it.
(: ast-internal:seq->list (-> Atom %Undefined%))
(= (ast-internal:seq->list $seq)
   (if (== (size-atom $seq) 0)
       LNil
       (let ($h $t) (decons-atom $seq)
         (let $rest (ast-internal:seq->list $t)
           (function (return (LCons $h $rest)))))))

(= (ast:listval->list $lv)
   (if (list:is-list $lv)
       (ast-internal:seq->list $lv)
       (AST:Fault "invalid-listval" $lv)))

; Construct each tuple cell with cons-atom. An active head is data
; here, including when a suffix starts with a special form.
(= (ast-internal:tuple LNil) ())
(= (ast-internal:tuple (LCons $x $xs))
   (let $tail (ast-internal:tuple $xs) (cons-atom $x $tail)))
(= (ast:list->tuple $xs)
   (if (ast-internal:valid-val-list? $xs)
       (ast-internal:tuple $xs)
       (AST:Fault "invalid-list" $xs)))

; Atom-sealed conversion Expression tuple or List value -> LCons/LNil (inert in HE).
(: ast:tuple->list (-> Atom %Undefined%))
(= (ast:tuple->list $xs)
   (let $mt (get-metatype $xs)
     (if (== $mt List)
         (ast-internal:seq->list $xs)
         (if (== $mt Expression)
             (ast-internal:seq->list $xs)
             (AST:Fault "invalid-tuple" $xs)))))

; Only render completed forms. Atom keeps a declaration headed by transform
; from invoking the host operation of the same name.
(: ast:repr-lines (-> Atom %Undefined%))
(= (ast:repr-lines LNil) LNil)
(= (ast:repr-lines (LCons $x $xs)) (LCons (repr $x) (ast:repr-lines $xs)))

; Both operands of cons-atom must already be values. Passing the head to
; an ordinary function here would evaluate it in HE.
(= (ast-internal:lv-append $a $b)
   (if (== (size-atom $a) 0)
       $b
       (let ($h $t) (decons-atom $a)
         (let $rest (ast-internal:lv-append $t $b)
           (cons-atom $h $rest)))))

; Detect whether an atom contains any Float without evaluating active sub-forms in HE.
(: ast-internal:seq-has-float? (-> Atom Bool))
(= (ast-internal:seq-has-float? $seq)
   (if (== (size-atom $seq) 0) False
       (let ($elem $rest) (decons-atom $seq)
         (if (ast-internal:has-float? $elem) True
             (ast-internal:seq-has-float? $rest)))))

(: ast-internal:has-float? (-> Atom Bool))
(= (ast-internal:has-float? $x)
   (let $mt (get-metatype $x)
     (if (== $mt Grounded)
         (if (== (get-type $x) Number) (not (langdef:host-value? "number" $x)) False)
         (if (or (== $mt Expression) (== $mt List))
             (ast-internal:seq-has-float? $x)
             False))))

(: ast-internal:safe-eq-seq (-> Atom Atom Bool))
(= (ast-internal:safe-eq-seq $a $b)
   (if (== (size-atom $a) 0) True
       (let ($ea $ta) (decons-atom $a)
         (let ($eb $tb) (decons-atom $b)
           (if (ast-internal:safe-eq $ea $eb)
               (ast-internal:safe-eq-seq $ta $tb)
               False)))))

(: ast-internal:safe-eq (-> Atom Atom Bool))
(= (ast-internal:safe-eq $a $b)
   (let $ma (get-metatype $a)
     (if (not (== $ma (get-metatype $b))) False
         (if (== $ma Symbol)
             (== (ast-internal:sym->str $a) (ast-internal:sym->str $b))
             (if (== $ma Grounded)
                 (if (== (get-type $a) (get-type $b)) (== $a $b) False)
                 (if (or (== $ma Expression) (== $ma List))
                     (if (not (== (size-atom $a) (size-atom $b))) False
                         (ast-internal:safe-eq-seq $a $b))
                     (== $a $b)))))))

(: ast-internal:list-mem (-> Atom Atom Bool))
(= (ast-internal:list-mem $x LNil) False)
(= (ast-internal:list-mem $x (LCons $h $t))
   (if (ast-internal:safe-eq $x $h) True (ast-internal:list-mem $x $t)))

(: ast-internal:dedup-eq (-> Atom %Undefined% %Undefined%))
(= (ast-internal:dedup-eq $lv $seen)
   (if (== (size-atom $lv) 0)
       (ast:list-reverse $seen)
       (let ($h $t) (decons-atom $lv)
         (if (ast-internal:list-mem $h $seen)
             (ast-internal:dedup-eq $t $seen)
             (ast-internal:dedup-eq $t (LCons $h $seen))))))

; Order-preserving deduplication over LCons/LNil matching == semantics
; (including numeric 1 == 1.0) while keeping active symbol heads (+, not,
; function, user functions) strictly inert via List values. Pure and backtracking-safe.
(= (ast:dedup-fast $xs)
   (case (ast:list->listval $xs)
     (((AST:Fault $s $d) (AST:Fault $s $d))
      ($lv
       (let $uniq (unique-atom $lv)
         (if (ast-internal:seq-has-float? $uniq)
             (ast-internal:dedup-eq $uniq LNil)
             (ast-internal:seq->list $uniq)))))))

; ---- Immutable Backtracking-Safe String Maps & Sets ----
; Backed by inert List values of SipHash-1-3 buckets; zero mutable spaces.

(= (ast-internal:pow2 $target $cap)
   (if (>= $cap $target) $cap (ast-internal:pow2 $target (* $cap 2))))

(= (ast-internal:slot $key $cap)
   (let $r (% (str:siphash13 0 0 $key) $cap)
     (if (< $r 0) (+ $r $cap) $r)))

(= (ast-internal:filter-map-pairs $strict $pairs)
   (if (not (== (get-metatype $pairs) Expression))
       (if (== $pairs LNil) (AST:Ok LNil) (AST:Fault "invalid-map-pairs" $pairs))
       (case $pairs
         (((LCons $entry $rest)
           (case $entry
             ((($k $v)
               (if (langdef:host-value? "string" $k)
                   (case (ast-internal:filter-map-pairs $strict $rest)
                     (((AST:Ok $tail) (AST:Ok (LCons ($k $v) $tail))) ($fault $fault)))
                   (if $strict
                       (AST:Fault "invalid-map-key" $k)
                       (ast-internal:filter-map-pairs $strict $rest))))
              ($bad (AST:Fault "invalid-map-entry" $bad)))))
          ($bad (AST:Fault "invalid-map-pairs" $bad))))))

(= (ast-internal:map-tag $cap $pos LNil) ())
(= (ast-internal:map-tag $cap $pos (LCons ($k $v) $rest))
   (let $tail (ast-internal:map-tag $cap (+ $pos 1) $rest)
     (let $rank (+ (* (ast-internal:slot $k $cap) $cap) $pos)
       (ast-internal:lv-cons $rank $tail))))

(= (ast-internal:group-push $k $v LNil) (LCons ($k (LCons $v LNil)) LNil))
(= (ast-internal:group-push $k $v (LCons ($k0 $vs) $rest))
   (if (== $k $k0)
       (LCons ($k0 (LCons $v $vs)) $rest)
       (LCons ($k0 $vs) (ast-internal:group-push $k $v $rest))))

(= (ast-internal:finish-bucket LNil) LNil)
(= (ast-internal:finish-bucket (LCons ($k $vs) $rest))
   (LCons ($k (ast:list-reverse $vs)) (ast-internal:finish-bucket $rest)))

(= (ast-internal:build-buckets $cap $end $entries $sorted $idx $limit $acc)
   (if (> $limit $end)
       (list:from ())
       (let $rank (index-atom $sorted $idx)
         (if (< $rank $limit)
             (let ($k $v) (index-atom $entries (% $rank $cap))
               (ast-internal:build-buckets $cap $end $entries $sorted (+ $idx 1) $limit
                 (ast-internal:group-push $k $v $acc)))
             (let $bucket (ast-internal:finish-bucket $acc)
               (let $tail (ast-internal:build-buckets $cap $end $entries $sorted $idx (+ $limit $cap) LNil)
                 (ast-internal:lv-cons $bucket $tail)))))))

; Entries and buckets are read by position. A list built element by element
; can be a chain of cells, so each is made one flat List value first.
(= (ast-internal:str-map-build-mode $strict $pairs)
   (case (ast-internal:filter-map-pairs $strict $pairs)
     (((AST:Ok $kept)
       (let $listed (ast:list->listval $kept)
         (let $entries (list:from $listed)
           (let $cap (ast-internal:pow2 (+ (size-atom $entries) 1) 8)
             (let $end (* $cap $cap)
               (let $tags (ast-internal:map-tag $cap 0 $kept)
                 (let $tagged (ast-internal:lv-cons $end $tags)
                   (let $sorted (list:sort-numbers $tagged)
                     (let $built (ast-internal:build-buckets $cap $end $entries $sorted 0 $cap LNil)
                       (let $buckets (list:from $built)
                         (AstStrMap $cap $buckets)))))))))))
      ($fault $fault))))

; Strict String-keyed multimap builder (rejects non-String keys fail-closed).
(= (ast:str-map-build $pairs) (ast-internal:str-map-build-mode True $pairs))

; Lenient String-keyed multimap builder (skips non-String keys; fail-closed on bad entry/list).
(= (ast:str-map-build-skip $pairs) (ast-internal:str-map-build-mode False $pairs))

(= (ast-internal:check-unique-bucket LNil) AST:Valid)
(= (ast-internal:check-unique-bucket (LCons ($k (LCons $_ LNil)) $rest))
   (ast-internal:check-unique-bucket $rest))
(= (ast-internal:check-unique-bucket (LCons ($k (LCons $_ (LCons $__ $___))) $rest))
   (AST:Fault "duplicate-map-key" $k))

(= (ast-internal:check-unique-buckets $buckets $i $n)
   (if (>= $i $n) AST:Valid
       (case (ast-internal:check-unique-bucket (index-atom $buckets $i))
         ((AST:Valid (ast-internal:check-unique-buckets $buckets (+ $i 1) $n))
          ($fault $fault)))))

(= (ast:str-map-build-unique $pairs)
   (case (ast:str-map-build $pairs)
     (((AstStrMap $cap $buckets)
       (case (ast-internal:check-unique-buckets $buckets 0 $cap)
         ((AST:Valid (AstStrMap $cap $buckets)) ($fault $fault))))
      ($fault $fault))))

(= (ast-internal:valid-str-map? $cap $buckets)
   (if (langdef:host-value? "unsigned" $cap)
       (if (> $cap 0)
           (if (list:is-list $buckets) (== (size-atom $buckets) $cap) False)
           False)
       False))

(= (ast-internal:valid-val-list? $vs)
   (if (not (== (get-metatype $vs) Expression))
       (== $vs LNil)
       (case $vs
         (((LCons $_h $t) (ast-internal:valid-val-list? $t))
          ($_bad False)))))

(= (ast-internal:valid-nonempty-list? $vs)
   (if (not (== (get-metatype $vs) Expression)) False
       (case $vs
         (((LCons $_h $t) (ast-internal:valid-val-list? $t))
          ($_bad False)))))

(= (ast-internal:bucket-get $key $bucket)
   (if (not (== (get-metatype $bucket) Expression))
       (if (== $bucket LNil) LNil (AST:Fault "invalid-str-map" $bucket))
       (case $bucket
         (((LCons ($k $vs) $rest)
           (if (not (langdef:host-value? "string" $k))
               (AST:Fault "invalid-str-map" $k)
               (if (not (ast-internal:valid-nonempty-list? $vs))
                   (AST:Fault "invalid-str-map" $vs)
                   (if (== $key $k) $vs (ast-internal:bucket-get $key $rest)))))
          ($bad (AST:Fault "invalid-str-map" $bad))))))

(= (ast:str-map-get-all $map $key)
   (if (not (== (get-metatype $map) Expression))
       (AST:Fault "invalid-str-map" $map)
       (case $map
         (((AstStrMap $cap $buckets)
           (if (ast-internal:valid-str-map? $cap $buckets)
               (if (langdef:host-value? "string" $key)
                   (ast-internal:bucket-get $key (index-atom $buckets (ast-internal:slot $key $cap)))
                   LNil)
               (AST:Fault "invalid-str-map" $map)))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-str-map" $bad))))))

(= (ast:str-map-get $map $key)
   (case (ast:str-map-get-all $map $key)
     ((LNil none)
      ((LCons $v $_) (some $v))
      ((AST:Fault $s $d) (AST:Fault $s $d))
      ($bad (AST:Fault "invalid-str-map" $bad)))))

(= (ast:str-map-has? $map $key)
   (case (ast:str-map-get-all $map $key)
     ((LNil False)
      ((LCons $_ $__) True)
      ((AST:Fault $s $d) (AST:Fault $s $d))
      ($bad (AST:Fault "invalid-str-map" $bad)))))

(= (ast-internal:valid-bucket-list? $xs)
   (if (not (== (get-metatype $xs) Expression))
       (== $xs LNil)
       (case $xs
         (((LCons ($k $vs) $rest)
           (if (langdef:host-value? "string" $k)
               (if (ast-internal:valid-nonempty-list? $vs)
                   (ast-internal:valid-bucket-list? $rest)
                   False)
               False))
          ($_bad False)))))

(= (ast-internal:valid-all-buckets? $buckets $i $n)
   (if (>= $i $n) True
       (if (ast-internal:valid-bucket-list? (index-atom $buckets $i))
           (ast-internal:valid-all-buckets? $buckets (+ $i 1) $n)
           False)))

(= (ast:str-map-buckets $map)
   (if (not (== (get-metatype $map) Expression))
       (AST:Fault "invalid-str-map" $map)
       (case $map
         (((AstStrMap $cap $buckets)
           (if (ast-internal:valid-str-map? $cap $buckets)
               (if (ast-internal:valid-all-buckets? $buckets 0 $cap)
                   $buckets
                   (AST:Fault "invalid-str-map" $map))
               (AST:Fault "invalid-str-map" $map)))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-str-map" $bad))))))

(= (ast-internal:collect-bucket-groups $buckets $i $n)
   (if (>= $i $n) (AST:Ok LNil)
       (let $b (index-atom $buckets $i)
         (if (ast-internal:valid-bucket-list? $b)
             (case (ast-internal:collect-bucket-groups $buckets (+ $i 1) $n)
               (((AST:Ok $rest) (AST:Ok (ast:list-append $b $rest))) ($f $f)))
             (AST:Fault "invalid-str-map" $b)))))

; Deterministic iteration over all ($key $values) groups in bucket order.
(= (ast:str-map-groups $map)
   (if (not (== (get-metatype $map) Expression))
       (AST:Fault "invalid-str-map" $map)
       (case $map
         (((AstStrMap $cap $buckets)
           (if (ast-internal:valid-str-map? $cap $buckets)
               (case (ast-internal:collect-bucket-groups $buckets 0 $cap)
                 (((AST:Ok $groups) $groups) ($f $f)))
               (AST:Fault "invalid-str-map" $map)))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-str-map" $bad))))))

(= (ast-internal:keys->pairs $keys)
   (if (not (== (get-metatype $keys) Expression))
       (if (== $keys LNil) LNil (AST:Fault "invalid-set-keys" $keys))
       (case $keys
         (((LCons $k $rest)
           (if (langdef:host-value? "string" $k)
               (case (ast-internal:keys->pairs $rest)
                 (((AST:Fault $s $d) (AST:Fault $s $d)) ($tail (LCons ($k True) $tail))))
               (AST:Fault "invalid-set-key" $k)))
          ($bad (AST:Fault "invalid-set-keys" $bad))))))

(= (ast:str-set-build $keys)
   (case (ast-internal:keys->pairs $keys)
     (((AST:Fault $s $d) (AST:Fault $s $d))
      ($pairs (case (ast:str-map-build $pairs)
                (((AstStrMap $cap $buckets) (AstStrSet (AstStrMap $cap $buckets)))
                 ($fault $fault)))))))

(= (ast:str-set-has? $set $key)
   (if (not (== (get-metatype $set) Expression))
       (AST:Fault "invalid-str-set" $set)
       (case $set
         (((AstStrSet $map) (ast:str-map-has? $map $key))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-str-set" $bad))))))

; ---- Session-Scoped Mutable Map Space (SPACE_KIND_MAP) ----
; Mutable and session-scoped ONLY; never mutate across nondeterministic superpose
; branches (use pure ast:str-map-* there). Uses (new-space map replace) in extended
; profile and falls back cleanly to a plain space in base profile.

(= (ast:map-space-new)
   (case (new-space map replace)
     (((Error $_ $__) (AstMapSpace plain (new-space)))
      ($made (if (== (get-metatype $made) Expression)
                 (AstMapSpace plain (new-space))
                 (AstMapSpace map $made))))))

(= (ast-internal:remove-key-entries! $sp $key $vals)
   (if (== $vals ()) ()
       (let ($h $t) (decons-atom $vals)
         (let $_ (remove-atom $sp ($key $h))
           (ast-internal:remove-key-entries! $sp $key $t)))))

(= (ast-internal:valid-space? $sp)
   (if (== (get-metatype $sp) Grounded)
       (let $ty (get-type $sp)
         (if (== $ty SpaceType) True
             (if (== (get-metatype $ty) Expression)
                 (if (> (size-atom $ty) 0) (== (index-atom $ty 0) Space) False)
                 False)))
       (if (== (get-metatype $sp) Symbol)
           (== (is-space $sp) True)
           False)))

(= (ast:map-space-put! $ms $key $val)
   (if (not (langdef:host-value? "string" $key))
       (AST:Fault "invalid-map-key" $key)
       (if (not (== (get-metatype $ms) Expression))
           (AST:Fault "invalid-map-space" $ms)
           (case $ms
             (((AstMapSpace map $sp)
               (if (ast-internal:valid-space? $sp)
                   (let $entry ($key $val) (let $_ (add-atom $sp $entry) AST:Valid))
                   (AST:Fault "invalid-map-space" $ms)))
              ((AstMapSpace plain $sp)
               (if (ast-internal:valid-space? $sp)
                   (let $old (collapse (match $sp ($key $v) $v))
                     (let $_1 (ast-internal:remove-key-entries! $sp $key $old)
                       (let $entry ($key $val) (let $_2 (add-atom $sp $entry) AST:Valid))))
                   (AST:Fault "invalid-map-space" $ms)))
              ((AST:Fault $s $d) (AST:Fault $s $d))
              ($bad (AST:Fault "invalid-map-space" $bad)))))))

(= (ast:map-space-get $ms $key)
   (if (not (== (get-metatype $ms) Expression))
       (AST:Fault "invalid-map-space" $ms)
       (case $ms
         (((AstMapSpace $kind $sp)
           (if (if (or (== $kind map) (== $kind plain)) (ast-internal:valid-space? $sp) False)
               (if (langdef:host-value? "string" $key)
                   (let $vals (collapse (match $sp ($key $v) $v))
                     (if (== $vals ()) none (some (car-atom $vals))))
                   none)
               (AST:Fault "invalid-map-space" $ms)))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-map-space" $bad))))))

(= (ast:map-space-has? $ms $key)
   (case (ast:map-space-get $ms $key)
     (((some $_) True) (none False) ($fault $fault))))

; ---- Authored GSLT Oracle Lifecycle & Generic Call Interface ----

(= (ast:open-oracle)
   (langdef:load-deterministic-equations
     (LangDef:EquationSources "langdef/ast/ast_operations_v1.metta")))

(= (ast:close-oracle $handle)
   (langdef:close-deterministic-equations $handle))

(= (ast:with-oracle $fn)
   (let $oracle (ast:open-oracle)
     (case $oracle
       (((NativeHandle $kind $id)
         (let $result ($fn $oracle) (let $_ (ast:close-oracle $oracle) $result)))
        ($fault (AST:Fault oracle-load $fault))))))

; Normalize host booleans to (ast-internal:host-bool-sentinel) so the
; deterministic-equation oracle behaves identically across HE and PeTTa.
(= (ast-internal:is-host-bool? $x)
   (if (== (get-metatype $x) Grounded) (== (get-type $x) Bool) False))

(: ast-internal:sanitize-seq (-> Atom %Undefined%))
(= (ast-internal:sanitize-seq $seq)
   (if (== (size-atom $seq) 0) (list:from ())
       (let ($elem $rest) (decons-atom $seq)
         (let $h (ast-internal:oracle-sanitize $elem)
           (let $t (ast-internal:sanitize-seq $rest)
             (ast-internal:lv-cons $h $t))))))

(= (ast-internal:oracle-sanitize $x)
   (if (ast-internal:is-host-bool? $x) (ast-internal:host-bool-sentinel)
       (if (list:is-list $x) (ast-internal:sanitize-seq $x)
           (if (== (get-metatype $x) Expression)
               (ast-internal:lv->expr (ast-internal:sanitize-seq $x))
               $x))))

(= (ast-internal:flag->bool $flag)
   (case $flag ((AST:Yes True) (AST:No False) ($other $other))))

(= (ast:run-oracle $handle $call)
   (let $clean (ast-internal:oracle-sanitize $call)
     (case (langdef:run-deterministic-equations-data $handle $clean)
       (((Error $op $detail) (AST:Fault oracle-call (Error $op $detail)))
        ($result $result)))))

(= (ast:oracle-run $handle $op $args)
   (case (ast:list->listval $args)
     (((AST:Fault $s $d) (AST:Fault $s $d))
      ($ok
       (let $with-op (ast-internal:lv-cons $op $ok)
         (let $with-tag (ast-internal:lv-cons LangDef:DeterministicCall $with-op)
           (ast-internal:flag->bool (ast:run-oracle $handle (ast-internal:lv->expr $with-tag)))))))))

(= (ast:oracle-call $op $args)
   (let $oracle (ast:open-oracle)
     (case $oracle
       (((NativeHandle $kind $id)
         (let $res (ast:oracle-run $oracle $op $args)
           (let $_ (ast:close-oracle $oracle) $res)))
        ($fault (AST:Fault oracle-load $fault))))))

; Thin 1-line oracle convenience entrypoints delegating to ast:oracle-call.
(= (ast:oracle-validate $t) (ast:oracle-call ast-op:validate (LCons $t LNil)))
(= (ast:oracle-term->core $t) (ast:oracle-call ast-op:term->core (LCons $t LNil)))
(= (ast:oracle-core->term $c) (ast:oracle-call ast-op:core->term (LCons $c LNil)))
(= (ast:oracle-erase-binders $t) (ast:oracle-call ast-op:erase-binders (LCons $t LNil)))
(= (ast:oracle-strip-spans $t) (ast:oracle-call ast-op:strip-spans (LCons $t LNil)))
(= (ast:oracle-canonical? $t) (ast:oracle-call ast-op:canonical? (LCons $t LNil)))
(= (ast:oracle-no-subst? $t) (ast:oracle-call ast-op:no-subst? (LCons $t LNil)))
(= (ast:oracle-binder-free? $t) (ast:oracle-call ast-op:binder-free? (LCons $t LNil)))
(= (ast:oracle-alpha-eq? $l $r) (ast:oracle-call ast-op:alpha-eq? (LCons $l (LCons $r LNil))))
(= (ast:oracle-fvars $t) (ast:oracle-call ast-op:fvars (LCons $t LNil)))
(= (ast:oracle-names $t) (ast:oracle-call ast-op:names (LCons $t LNil)))
(= (ast:oracle-rests $t) (ast:oracle-call ast-op:rests (LCons $t LNil)))
(= (ast:oracle-vector-rests $t) (ast:oracle-call ast-op:vector-rests (LCons $t LNil)))
(= (ast:oracle-bag-rests $t) (ast:oracle-call ast-op:bag-rests (LCons $t LNil)))
(= (ast:oracle-kinded-rests $t) (ast:oracle-call ast-op:kinded-rests (LCons $t LNil)))
(= (ast:oracle-capture-depth $n $d $t) (ast:oracle-call ast-op:capture-depth (LCons $n (LCons $d (LCons $t LNil)))))
(= (ast:oracle-shift $c $d $t) (ast:oracle-call ast-op:shift (LCons $c (LCons $d (LCons $t LNil)))))
(= (ast:oracle-open $k $v $t) (ast:oracle-call ast-op:open (LCons $k (LCons $v (LCons $t LNil)))))
(= (ast:oracle-close $k $n $t) (ast:oracle-call ast-op:close (LCons $k (LCons $n (LCons $t LNil)))))
(= (ast:oracle-subst $n $v $t) (ast:oracle-call ast-op:subst (LCons $n (LCons $v (LCons $t LNil)))))
(= (ast:oracle-reduce-subst $t) (ast:oracle-call ast-op:reduce-subst (LCons $t LNil)))
(= (ast:oracle-from-bnf $b) (ast:oracle-call ast-op:from-bnf (LCons $b LNil)))
(= (ast:oracle-to-bnf $t) (ast:oracle-call ast-op:to-bnf (LCons $t LNil)))

; ---- GSLT Language Admission (AstCoreV1) ----

(= (ast:admit-core $core-term)
   (let $language (langdef:load-language "langdef/ast/ast_core_v1.metta")
     (case $language
       (((NativeHandle $kind $id)
         (let $admission (langdef:admit-term-data $language "AstTerm" $core-term)
           (let $_ (langdef:close-language $language)
             (case $admission
               (((LangDef:TermAdmitted) (AST:TermAdmitted $core-term))
                ((LangDef:TermRejected $reason $message) (AST:TermRejected $reason $message))
                ($other (AST:Fault ast-admission $other)))))))
        ($fault (AST:Fault ast-language $fault))))))

(= (ast:admit $term)
   (case (ast:validate $term)
     ((AST:Valid
       (case (ast:term->core $term)
         (((AST:Fault $stage $detail) (AST:TermRejected $stage $detail))
          ($core (case (ast:admit-core $core)
                   (((AST:TermAdmitted $_) (AST:TermAdmitted $term))
                    ((AST:TermRejected $reason $message) (AST:TermRejected $reason $message))
                    ($other $other)))))))
      ((AST:Fault $stage $detail) (AST:TermRejected $stage $detail)))))

; ---- Generic Algebraic Combinators (All Fail-Closed) ----

(= (ast:depth-push $depth single $_hint) (+ $depth 1))
(= (ast:depth-push $depth (multi $k) $_hints) (+ $depth $k))
(= (ast:depth-push $depth subst $_none) (+ $depth 1))
(= (ast:const-push $env $_kind $_hints) $env)

(= (ast-internal:lift-ok $res)
   (if (not (== (get-metatype $res) Expression)) (AST:Ok $res)
       (case $res (((AST:Fault $s $d) (AST:Fault $s $d)) ($ok (AST:Ok $ok))))))

(= (ast-internal:unwrap-res $res)
   (if (not (== (get-metatype $res) Expression)) $res
       (case $res (((AST:Ok $v) $v) ((AST:Fault $s $d) (AST:Fault $s $d))))))

; Each child is folded before its parent. Only the body of a lambda,
; multi-binder or explicit substitution extends the scope. The extra
; handler can interpret additional leaves or recurse into a new constructor
; using the same scope. A closed language supplies a rejecting handler.
(= (ast-internal:fold-list $width $alg $push $field $extra $scope $parent $index $xs)
   (if (not (== (get-metatype $xs) Expression))
       (if (== $xs LNil) (AST:Ok LNil) (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))
       (case $xs
         (((LCons $h $t)
           (case (ast-internal:fold $width $alg $push $field $extra ($field $scope $parent $index) $h)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($h2 (case (ast-internal:fold-list $width $alg $push $field $extra $scope $parent (+ $index 1) $t)
                     (((AST:Ok $t2) (AST:Ok (LCons $h2 $t2))) ($fault $fault)))))))
          ($_bad (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))))))

(= (ast-internal:fold $width $alg $push $field $extra $scope $term)
   (if (not (== (get-metatype $term) Expression))
       ($extra $scope $term)
       (case $term
         (((fvar $n) ($alg $scope (fvar $n)))
          ((bvar $i) ($alg $scope (bvar $i)))
          ((lit-int $n) ($alg $scope (lit-int $n)))
          ((lit-string $s) ($alg $scope (lit-string $s)))
          ((lit-symbol $s) ($alg $scope (lit-symbol $s)))
          ((apply $l $args)
           (case (ast-internal:fold-list $width $alg $push $field $extra $scope (operator $l) 0 $args)
             (((AST:Ok $as) ($alg $scope (apply $l $as))) ($fault $fault))))
          ((coll $k $elems $rest)
           (if (or (== $k bag) (or (== $k set) (== $k vec)))
               (case (ast-internal:fold-list $width $alg $push $field $extra $scope (collection $k) 0 $elems)
                 (((AST:Ok $es)
                   (case $rest
                     ((none ($alg $scope (coll $k $es none)))
                      ((some $rn) ($alg $scope (coll $k $es (some $rn))))
                      ($_bad (AST:Fault "invalid-coll-rest" "expected none or (some string)")))))
                  ($fault $fault)))
               (AST:Fault "invalid-coll-kind" "coll kind must be bag, set, or vec")))
          ((lambda $hint $body)
           (if (case $hint ((none True) ((some $_x) True) ($_bad False)))
               (let $inner ($push $scope single $hint)
                 (case (ast-internal:fold $width $alg $push $field $extra $inner $body)
                   (((AST:Fault $s $d) (AST:Fault $s $d))
                    ($b ($alg $scope (lambda $hint $b))))))
               (AST:Fault "invalid-lambda-hint" "expected none or (some string)")))
          ((mlambda $k $ns $body)
           (if (if $width (not (langdef:host-value? "unsigned" $k)) False)
               (AST:Fault "invalid-mlambda-arity" "mlambda arity must be a non-negative integer")
               (if (case $ns ((LNil True) ((LCons $_h $_t) True) ($_bad False)))
                   (let $inner ($push $scope (multi $k) $ns)
                     (case (ast-internal:fold $width $alg $push $field $extra $inner $body)
                       (((AST:Fault $s $d) (AST:Fault $s $d))
                        ($b ($alg $scope (mlambda $k $ns $b))))))
                   (AST:Fault "invalid-mlambda-hints" "mlambda hints must be LNil or string list"))))
          ((subst $b $v)
           (let $inner ($push $scope subst none)
             (case (ast-internal:fold $width $alg $push $field $extra $inner $b)
               (((AST:Fault $s $d) (AST:Fault $s $d))
                ($b2 (case (ast-internal:fold $width $alg $push $field $extra ($field $scope replacement 1) $v)
                       (((AST:Fault $s $d) (AST:Fault $s $d)) ($v2 ($alg $scope (subst $b2 $v2))))))))))
          ((spanned $t $sp)
           (case (ast-internal:fold $width $alg $push $field $extra $scope $t)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($t2 (case $sp
                     (((span $st $en) ($alg $scope (spanned $t2 (span $st $en))))
                      ($_bad (AST:Fault "invalid-span" "span expects (span start stop)"))))))))
          ($other ($extra $scope $other))))))

; Under binders the body is field zero. For other operands the field
; callback receives the parent operation or collection and the position,
; including field one of a substitution. Spans are transparent.
(= (ast:fold-addressed $alg $push $field $extra $scope $term)
   (ast-internal:fold True $alg $push $field $extra $scope $term))
(= (ast-internal:same-field $scope $_kind $_index) $scope)
(= (ast:fold-extended $alg $push $extra $scope $term)
   (ast:fold-addressed $alg $push ast-internal:same-field $extra $scope $term))
(= (ast-internal:inspect $alg $mode $term)
   (ast-internal:fold False $alg ast:const-push ast-internal:same-field ast-internal:invalid-node $mode $term))

(= (ast-internal:reject-node $_scope $node) (AST:Fault "malformed-ast" $node))
(= (ast-internal:apply-algebra $alg $node) ($alg $node))
(= (ast:fold-scoped $alg $push $scope $term)
   (ast:fold-extended $alg $push ast-internal:reject-node $scope $term))
(= (ast:cata $alg $term)
   (ast:fold-scoped ast-internal:apply-algebra ast:const-push $alg $term))
(= (ast:cata-env $alg $env $term) (ast:fold-scoped $alg ast:const-push $env $term))

; Structure-preserving scoped endomorphism (supports collection-rest hook).
(= (ast-internal:keep-rest $_scope $k $elems $rest) (AST:Ok (coll $k $elems $rest)))

(= (ast-internal:map-enter (MapScope $leaf $rest $push $scope) $kind $hint)
   (MapScope $leaf $rest $push ($push $scope $kind $hint)))

(= (ast-internal:map-node (MapScope $leaf $rest $push $scope) $node)
   (case $node
     (((coll $kind $xs (some $x)) (ast-internal:unwrap-res ($rest $scope $kind $xs (some $x))))
      ((fvar $_n) ($leaf $scope $node))
      ((bvar $_i) ($leaf $scope $node))
      ((lit-int $_n) ($leaf $scope $node))
      ((lit-string $_s) ($leaf $scope $node))
      ((lit-symbol $_s) ($leaf $scope $node))
      ($other $other))))

(= (ast-internal:invalid-node $_scope $node) (ast-internal:malformed-fault $node))
(= (ast-internal:map-scoped-res $leaf $rest $push $scope $term)
   (ast-internal:lift-ok
     (ast:fold-extended ast-internal:map-node ast-internal:map-enter
       ast-internal:invalid-node (MapScope $leaf $rest $push $scope) $term)))

(= (ast:map-scoped $on-leaf $push $scope $term)
   (ast-internal:unwrap-res
     (ast-internal:map-scoped-res $on-leaf ast-internal:keep-rest $push $scope $term)))

; Linear left-to-right threaded-accumulator scoped fold with fault short-circuiting.
(= (ast-internal:fold-acc-list $step $push $scope $acc $xs)
   (case $acc
     (((AST:Fault $s $d) (AST:Fault $s $d))
      ($ok-acc
       (if (not (== (get-metatype $xs) Expression))
           (if (== $xs LNil) $ok-acc (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))
           (case $xs
             (((LCons $h $t)
               (let $acc2 (ast:fold-acc $step $push $scope $ok-acc $h)
                 (ast-internal:fold-acc-list $step $push $scope $acc2 $t)))
              ($_bad (AST:Fault "invalid-term-list" "expected LCons/LNil term list")))))))))

(= (ast:fold-acc $step $push $scope $acc $term)
   (if (not (== (get-metatype $term) Expression))
       (case $acc (((AST:Fault $s $d) (AST:Fault $s $d)) ($_ (AST:Fault "fold-acc-malformed" $term))))
       (case $acc
         (((AST:Fault $s $d) (AST:Fault $s $d))
          ($ok-acc
           (case $term
             (((fvar $n) ($step $scope $ok-acc (fvar $n)))
              ((bvar $i) ($step $scope $ok-acc (bvar $i)))
              ((lit-int $n) ($step $scope $ok-acc (lit-int $n)))
              ((lit-string $s) ($step $scope $ok-acc (lit-string $s)))
              ((lit-symbol $s) ($step $scope $ok-acc (lit-symbol $s)))
              ((apply $_l $args) (ast-internal:fold-acc-list $step $push $scope $ok-acc $args))
              ((coll $k $elems $rest)
               (if (or (== $k bag) (or (== $k set) (== $k vec)))
                   (case (ast-internal:fold-acc-list $step $push $scope $ok-acc $elems)
                     (((AST:Fault $s $d) (AST:Fault $s $d))
                      ($acc2 (case $rest
                               ((none $acc2)
                                ((some $r) ($step $scope $acc2 (coll-rest $k $r)))
                                ($_bad (AST:Fault "invalid-coll-rest" "expected none or (some string)")))))))
                   (AST:Fault "invalid-coll-kind" "coll kind must be bag, set, or vec")))
              ((lambda $o $b)
               (case $o
                 ((none (ast:fold-acc $step $push ($push $scope single none) $ok-acc $b))
                  ((some $x) (ast:fold-acc $step $push ($push $scope single (some $x)) $ok-acc $b))
                  ($_bad (AST:Fault "invalid-lambda-hint" "expected none or (some string)")))))
              ((mlambda $k $ns $b)
               (if (not (langdef:host-value? "unsigned" $k))
                   (AST:Fault "invalid-mlambda-arity" "mlambda arity must be a non-negative integer")
                   (case $ns
                     ((LNil (ast:fold-acc $step $push ($push $scope (multi $k) LNil) $ok-acc $b))
                      ((LCons $nh $nt) (ast:fold-acc $step $push ($push $scope (multi $k) (LCons $nh $nt)) $ok-acc $b))
                      ($_bad (AST:Fault "invalid-mlambda-hints" "mlambda hints must be LNil or string list"))))))
              ((subst $b $v)
               (let $acc2 (ast:fold-acc $step $push ($push $scope subst none) $ok-acc $b)
                 (ast:fold-acc $step $push $scope $acc2 $v)))
              ((spanned $t $sp)
               (case (ast:fold-acc $step $push $scope $ok-acc $t)
                 (((AST:Fault $s $d) (AST:Fault $s $d))
                  ($acc2 (case $sp
                           (((span $_st $_en) $acc2)
                            ($_bad (AST:Fault "invalid-span" "span expects (span start stop)"))))))))
              ($other (AST:Fault "fold-acc-malformed" $other)))))))))

; ---- Validation, and the projections between terms and the core (pinned to AstOperationsV1) ----

(= (ast-internal:sym->str $sym)
   (langdef:codepoints->string (langdef:symbol->codepoints $sym)))

; Safe string -> symbol conversion rejecting non-strings, empty strings, invalid UTF-8, and NUL.
(= (ast-internal:safe-str->sym $s $stage $msg)
   (if (not (langdef:host-value? "string" $s))
       (AST:Fault $stage $msg)
       (if (== (str:byte-length $s) 0)
           (AST:Fault $stage $msg)
           (if (not (== (str:utf8-error $s) StrUtf8WellFormedV1))
               (AST:Fault $stage $msg)
               (if (== (str:find-index (str:from-bytes (0)) $s) -1)
                   (let $sym (__cetta_lib_str string->symbol $s) (AST:Ok $sym))
                   (AST:Fault $stage $msg))))))

(= (ast-internal:malformed-fault $term)
   (if (or (not (== (get-metatype $term) Expression)) (== $term ()))
       (AST:Fault "malformed-ast" "AST node must be a non-empty expression")
       (let $head (index-atom $term 0)
         (if (not (== (get-metatype $head) Symbol))
             (AST:Fault "malformed-ast" "non-symbol AST head")
             (case $head
               ((fvar (AST:Fault "invalid-arity" "fvar expects 1 argument"))
                (bvar (AST:Fault "invalid-arity" "bvar expects 1 argument"))
                (apply (AST:Fault "invalid-arity" "apply expects 2 arguments"))
                (coll (AST:Fault "invalid-arity" "coll expects 3 arguments"))
                (lambda (AST:Fault "invalid-arity" "lambda expects 2 arguments"))
                (mlambda (AST:Fault "invalid-arity" "mlambda expects 3 arguments"))
                (subst (AST:Fault "invalid-arity" "subst expects 2 arguments"))
                (spanned (AST:Fault "invalid-arity" "spanned expects 2 arguments"))
                (lit-int (AST:Fault "invalid-arity" "lit-int expects 1 argument"))
                (lit-string (AST:Fault "invalid-arity" "lit-string expects 1 argument"))
                (lit-symbol (AST:Fault "invalid-arity" "lit-symbol expects 1 argument"))
                ($other (let $nm (ast-internal:sym->str $other)
                          (AST:Fault "unknown-constructor" $nm)))))))))

(= (ast-internal:val-opt-str $stage $opt)
   (case $opt
     ((none AST:Valid)
      ((some $s) (if (langdef:host-value? "string" $s) AST:Valid
                     (AST:Fault $stage "some payload must be a string")))
      ($_other (AST:Fault $stage "expected none or (some string)")))))

(= (ast-internal:val-term-list $xs)
   (if (not (== (get-metatype $xs) Expression))
       (if (== $xs LNil) AST:Valid (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))
       (case $xs
         (((LCons $h $t) (case (ast:validate $h) ((AST:Valid (ast-internal:val-term-list $t)) ($f $f))))
          ($_other (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))))))

(= (ast-internal:val-str-list-count $xs $acc)
   (if (not (== (get-metatype $xs) Expression))
       (if (== $xs LNil) (some $acc) (AST:Fault "invalid-mlambda-hints" "mlambda hints must be LNil or string list"))
       (case $xs
         (((LCons $h $t)
           (if (langdef:host-value? "string" $h)
               (ast-internal:val-str-list-count $t (+ $acc 1))
               (AST:Fault "invalid-mlambda-hints" "mlambda hint must be a string")))
          ($_other (AST:Fault "invalid-mlambda-hints" "mlambda hints must be LNil or string list"))))))

(= (ast-internal:val-mlambda-hints $k $ns)
   (case $ns
     ((LNil AST:Valid)
      ($other (case (ast-internal:val-str-list-count $other 0)
                (((some $count)
                  (if (== $count $k) AST:Valid
                      (AST:Fault "invalid-mlambda-arity" "mlambda hints length differs from arity")))
                 ($fault $fault)))))))

(= (ast-internal:val-span $sp)
   (if (not (== (get-metatype $sp) Expression))
       (AST:Fault "invalid-span" "span expects (span start stop)")
       (case $sp
         (((span $st $en)
           (if (not (langdef:host-value? "unsigned" $st))
               (AST:Fault "invalid-span" "span start must be non-negative integer")
               (if (not (langdef:host-value? "unsigned" $en))
                   (AST:Fault "invalid-span" "span stop must be non-negative integer")
                   (if (< $en $st) (AST:Fault "invalid-span" "span stop precedes start") AST:Valid))))
          ($_other (AST:Fault "invalid-span" "span expects (span start stop)"))))))

(= (ast:validate $term)
   (if (not (== (get-metatype $term) Expression))
       (AST:Fault "malformed-ast" "AST node must be a non-empty expression")
       (case $term
         (((fvar $n) (if (langdef:host-value? "string" $n) AST:Valid (AST:Fault "invalid-fvar-name" "fvar name must be a string")))
          ((bvar $i) (if (langdef:host-value? "unsigned" $i) AST:Valid (AST:Fault "invalid-bvar-index" "bvar index must be a non-negative integer")))
          ((apply $l $args)
           (if (or (langdef:host-value? "string" $l) (== (get-metatype $l) Symbol))
               (ast-internal:val-term-list $args)
               (AST:Fault "invalid-label" "apply label must be string or symbol")))
          ((coll $k $elems $rest)
           (if (or (== $k bag) (or (== $k set) (== $k vec)))
               (case (ast-internal:val-term-list $elems)
                 ((AST:Valid (ast-internal:val-opt-str "invalid-coll-rest" $rest)) ($f $f)))
               (AST:Fault "invalid-coll-kind" "coll kind must be bag, set, or vec")))
          ((lambda $hint $body)
           (case (ast-internal:val-opt-str "invalid-lambda-hint" $hint)
             ((AST:Valid (ast:validate $body)) ($f $f))))
          ((mlambda $k $ns $body)
           (if (not (langdef:host-value? "unsigned" $k))
               (AST:Fault "invalid-mlambda-arity" "mlambda arity must be a non-negative integer")
               (case (ast-internal:val-mlambda-hints $k $ns)
                 ((AST:Valid (ast:validate $body)) ($f $f)))))
          ((subst $b $v) (case (ast:validate $b) ((AST:Valid (ast:validate $v)) ($f $f))))
          ((spanned $t $sp) (case (ast:validate $t) ((AST:Valid (ast-internal:val-span $sp)) ($f $f))))
          ((lit-int $n) (if (langdef:host-value? "number" $n) AST:Valid (AST:Fault "invalid-lit-int" "lit-int expects an integer")))
          ((lit-string $s) (if (langdef:host-value? "string" $s) AST:Valid (AST:Fault "invalid-lit-string" "lit-string expects a string")))
          ((lit-symbol $s) (if (langdef:host-value? "string" $s) AST:Valid (AST:Fault "invalid-lit-symbol" "lit-symbol expects a string spelling")))
          ($other (ast-internal:malformed-fault $other))))))

(= (ast-internal:t2c-list $xs)
   (if (not (== (get-metatype $xs) Expression)) (ast-v1:terms-nil)
       (case $xs (((LCons $h $t) (ast-v1:terms-cons (ast-internal:t2c-go $h) (ast-internal:t2c-list $t)))))))

(= (ast-internal:t2c-strs $xs)
   (if (not (== (get-metatype $xs) Expression)) (ast-v1:strings-nil)
       (case $xs (((LCons $h $t) (ast-v1:strings-cons $h (ast-internal:t2c-strs $t)))))))

(= (ast-internal:t2c-opt $o)
   (if (not (== (get-metatype $o) Expression)) (ast-v1:opt-none)
       (case $o (((some $s) (ast-v1:opt-some $s))))))

(= (ast-internal:t2c-kind $k)
   (if (== $k bag) (ast-v1:kind-bag) (if (== $k set) (ast-v1:kind-set) (ast-v1:kind-vec))))

(= (ast-internal:t2c-label $l)
   (if (langdef:host-value? "string" $l) (ast-v1:label-string $l) (ast-v1:label-symbol (ast-internal:sym->str $l))))

(= (ast-internal:t2c-go $term)
   (if (not (== (get-metatype $term) Expression))
       (AST:Fault "malformed-ast" "AST node must be a non-empty expression")
       (case $term
         (((fvar $n) (ast-v1:fvar $n))
          ((bvar $i) (ast-v1:bvar $i))
          ((apply $l $args) (ast-v1:apply (ast-internal:t2c-label $l) (ast-internal:t2c-list $args)))
          ((coll $k $es $r) (ast-v1:coll (ast-internal:t2c-kind $k) (ast-internal:t2c-list $es) (ast-internal:t2c-opt $r)))
          ((lambda $o $b) (ast-v1:lambda (ast-internal:t2c-opt $o) (ast-internal:t2c-go $b)))
          ((mlambda $k $ns $b) (ast-v1:mlambda $k (ast-internal:t2c-strs $ns) (ast-internal:t2c-go $b)))
          ((subst $b $v) (ast-v1:subst (ast-internal:t2c-go $b) (ast-internal:t2c-go $v)))
          ((spanned $t (span $st $en)) (ast-v1:spanned (ast-internal:t2c-go $t) (ast-v1:span $st $en)))
          ((lit-int $n) (ast-v1:lit-int $n))
          ((lit-string $s) (ast-v1:lit-string $s))
          ((lit-symbol $s) (ast-v1:lit-symbol $s))))))

(= (ast-internal:arithmetic-node $_scope $node)
   (case $node
     (((bvar $i)
       (if (langdef:host-value? "unsigned" $i) AST:Valid
           (AST:Fault "invalid-bvar-index" "bvar index must be a non-negative integer")))
      ((lit-int $n)
       (if (langdef:host-value? "number" $n) AST:Valid
           (AST:Fault "invalid-lit-int" "lit-int expects an integer")))
      ($_other AST:Valid))))
(= (ast-internal:check-arith $term)
   (ast:fold-extended ast-internal:arithmetic-node ast:const-push ast-internal:invalid-node () $term))

(= (ast:term->core $term)
   (case (ast:validate $term) ((AST:Valid (ast-internal:t2c-go $term)) ($fault $fault))))

; Total fail-closed projection of AstCoreV1 to terms.
(= (ast-internal:c2t-bad $c)
   (if (or (not (== (get-metatype $c) Expression)) (== $c ()))
       (AST:Fault "malformed-core-ast" "core AST node must be a non-empty expression")
       (let $head (index-atom $c 0)
         (if (not (== (get-metatype $head) Symbol))
             (AST:Fault "malformed-core-ast" "non-symbol core AST head")
             (let $nm (ast-internal:sym->str $head)
               (AST:Fault "malformed-core-ast" $nm))))))

(= (ast-internal:c2t-list $xs)
   (if (not (== (get-metatype $xs) Expression))
       (AST:Fault "malformed-core-ast" "invalid core term list")
       (case $xs
         (((ast-v1:terms-nil) (AST:Ok LNil))
          ((ast-v1:terms-cons $h $t)
           (case (ast:core->term $h)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($h2 (case (ast-internal:c2t-list $t)
                     (((AST:Ok $t2) (AST:Ok (LCons $h2 $t2))) ($f $f)))))))
          ($_bad (AST:Fault "malformed-core-ast" "invalid core term list"))))))

(= (ast-internal:c2t-strs $xs)
   (if (not (== (get-metatype $xs) Expression))
       (AST:Fault "malformed-core-ast" "invalid core string list")
       (case $xs
         (((ast-v1:strings-nil) (AST:Ok LNil))
          ((ast-v1:strings-cons $h $t)
           (if (langdef:host-value? "string" $h)
               (case (ast-internal:c2t-strs $t)
                 (((AST:Ok $t2) (AST:Ok (LCons $h $t2))) ($f $f)))
               (AST:Fault "malformed-core-ast" "invalid core string list")))
          ($_bad (AST:Fault "malformed-core-ast" "invalid core string list"))))))

(= (ast-internal:c2t-opt $o)
   (if (not (== (get-metatype $o) Expression)) (AST:Fault "malformed-core-ast" "invalid core opt")
       (case $o
         (((ast-v1:opt-none) (AST:Ok none))
          ((ast-v1:opt-some $s)
           (if (langdef:host-value? "string" $s) (AST:Ok (some $s))
               (AST:Fault "malformed-core-ast" "invalid core opt")))
          ($_bad (AST:Fault "malformed-core-ast" "invalid core opt"))))))

(= (ast-internal:c2t-kind $k)
   (if (not (== (get-metatype $k) Expression)) (AST:Fault "malformed-core-ast" "invalid core kind")
       (case $k
         (((ast-v1:kind-bag) (AST:Ok bag))
          ((ast-v1:kind-set) (AST:Ok set))
          ((ast-v1:kind-vec) (AST:Ok vec))
          ($_bad (AST:Fault "malformed-core-ast" "invalid core kind"))))))

(= (ast-internal:c2t-label $l)
   (if (not (== (get-metatype $l) Expression)) (AST:Fault "malformed-core-ast" "invalid core label")
       (case $l
         (((ast-v1:label-string $s)
           (if (langdef:host-value? "string" $s) (AST:Ok $s)
               (AST:Fault "malformed-core-ast" "invalid core label")))
          ((ast-v1:label-symbol $s)
           (ast-internal:safe-str->sym $s "malformed-core-ast" "invalid core label"))
          ($_bad (AST:Fault "malformed-core-ast" "invalid core label"))))))

(= (ast:core->term $core)
   (if (not (== (get-metatype $core) Expression))
       (AST:Fault "malformed-core-ast" "core AST node must be a non-empty expression")
       (case $core
         (((ast-v1:fvar $n) (if (langdef:host-value? "string" $n) (fvar $n) (AST:Fault "invalid-fvar-name" "fvar name must be a string")))
          ((ast-v1:bvar $i) (if (langdef:host-value? "unsigned" $i) (bvar $i) (AST:Fault "invalid-bvar-index" "bvar index must be a non-negative integer")))
          ((ast-v1:lit-int $n) (if (langdef:host-value? "number" $n) (lit-int $n) (AST:Fault "invalid-lit-int" "lit-int expects an integer")))
          ((ast-v1:lit-string $s) (if (langdef:host-value? "string" $s) (lit-string $s) (AST:Fault "invalid-lit-string" "lit-string expects a string")))
          ((ast-v1:lit-symbol $s) (if (langdef:host-value? "string" $s) (lit-symbol $s) (AST:Fault "invalid-lit-symbol" "lit-symbol expects a string spelling")))
          ((ast-v1:apply $l $args)
           (case (ast-internal:c2t-label $l)
             (((AST:Ok $l2) (case (ast-internal:c2t-list $args) (((AST:Ok $a2) (apply $l2 $a2)) ($f $f))))
              ($f $f))))
          ((ast-v1:coll $k $elems $rest)
           (case (ast-internal:c2t-kind $k)
             (((AST:Ok $k2)
               (case (ast-internal:c2t-list $elems)
                 (((AST:Ok $e2) (case (ast-internal:c2t-opt $rest) (((AST:Ok $r2) (coll $k2 $e2 $r2)) ($f $f))))
                  ($f $f))))
              ($f $f))))
          ((ast-v1:lambda $o $b)
           (case (ast-internal:c2t-opt $o)
             (((AST:Ok $o2) (case (ast:core->term $b) (((AST:Fault $s $d) (AST:Fault $s $d)) ($b2 (lambda $o2 $b2)))))
              ($f $f))))
          ((ast-v1:mlambda $k $ns $b)
           (if (not (langdef:host-value? "unsigned" $k))
               (AST:Fault "invalid-mlambda-arity" "mlambda arity must be a non-negative integer")
               (case (ast-internal:c2t-strs $ns)
                 (((AST:Ok $ns2)
                   (case (ast-internal:val-mlambda-hints $k $ns2)
                     ((AST:Valid (case (ast:core->term $b) (((AST:Fault $s $d) (AST:Fault $s $d)) ($b2 (mlambda $k $ns2 $b2)))))
                      ($f $f))))
                  ($f $f)))))
          ((ast-v1:subst $b $v)
           (case (ast:core->term $b)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($b2 (case (ast:core->term $v) (((AST:Fault $s $d) (AST:Fault $s $d)) ($v2 (subst $b2 $v2))))))))
          ((ast-v1:spanned $t $sp)
           (case (ast:core->term $t)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($t2 (if (not (== (get-metatype $sp) Expression))
                       (AST:Fault "malformed-core-ast" "invalid core span")
                       (case $sp
                         (((ast-v1:span $st $en)
                           (case (ast-internal:val-span (span $st $en))
                             ((AST:Valid (spanned $t2 (span $st $en))) ($f $f))))
                          ($_bad (AST:Fault "malformed-core-ast" "invalid core span")))))))))
          ($other (ast-internal:c2t-bad $other))))))

; Hint erasure, span erasure and alpha-equivalence differ only in which
; metadata is retained. Alpha-equivalence additionally checks numeric leaves.
(= (ast-internal:norm-node $mode $node)
   (case $node
     (((lambda $_o $b) (if (== $mode spans) $node (lambda none $b)))
      ((mlambda $k $_names $b) (if (== $mode spans) $node (mlambda $k LNil $b)))
      ((spanned $t $_sp) (if (== $mode binders) $node $t))
      ($other (if (== $mode alpha)
                  (case (ast-internal:arithmetic-node () $node) ((AST:Valid $node) ($fault $fault)))
                  $node)))))

(= (ast-internal:norm-go $mode $term)
   (ast-internal:fold (== $mode alpha) ast-internal:norm-node ast:const-push
      ast-internal:same-field ast-internal:invalid-node $mode $term))

(= (ast:erase-binders $term) (ast-internal:norm-go binders $term))
(= (ast:strip-spans $term) (ast-internal:norm-go spans $term))

; Structural alpha-equality erases BOTH binder hints AND source spans.
(= (ast:alpha-eq? $left $right)
   (case (ast-internal:norm-go alpha $left)
     (((AST:Fault $s $d) (AST:Fault $s $d))
      ($l2 (case (ast-internal:norm-go alpha $right)
             (((AST:Fault $s $d) (AST:Fault $s $d)) ($r2 (== $l2 $r2))))))))

; Predicates visit every child, so an earlier negative result cannot
; suppress an ill-formed later operand.
(= (ast-internal:all LNil) True)
(= (ast-internal:all (LCons $p $ps)) (and $p (ast-internal:all $ps)))
(= (ast-internal:predicate $mode $node)
   (case $node
     (((apply $_label $ps) (ast-internal:all $ps))
      ((coll $_kind $ps $_tail) (ast-internal:all $ps))
      ((lambda $hint $p) (and $p (or (== $mode no-subst) (and (== $mode canonical) (== $hint none)))))
      ((mlambda $_arity $ns $p) (and $p (or (== $mode no-subst) (and (== $mode canonical) (== $ns LNil)))))
      ((subst $p $q) (and (== $mode canonical) (and $p $q)))
      ((spanned $p $_span) $p)
      ($_other True))))
(= (ast:canonical? $term) (ast-internal:inspect ast-internal:predicate canonical $term))
(= (ast:no-subst? $term) (ast-internal:inspect ast-internal:predicate no-subst $term))
(= (ast:binder-free? $term) (ast-internal:inspect ast-internal:predicate binder-free $term))

; Child order and multiplicity are significant. A remainder occurs after
; the collection members. No sorting or deduplication is implied.
(= (ast-internal:rest $mode $kind none) LNil)
(= (ast-internal:rest $mode $kind (some $x))
   (case $mode
     ((fvars LNil)
      (labels LNil)
      (names (LCons $x LNil))
      (with-hints (LCons $x LNil))
      (rests (LCons $x LNil))
      (vec-rests (if (== $kind vec) (LCons $x LNil) LNil))
      (bag-rests (if (== $kind vec) LNil (LCons (AST:KindedRest $x $kind) LNil)))
      (kinded-rests (LCons (AST:KindedRest $x $kind) LNil)))))
(= (ast:list-concat-onto LNil $tail) $tail)
(= (ast:list-concat-onto (LCons $xs $more) $tail)
   (ast:list-append $xs (ast:list-concat-onto $more $tail)))
(= (ast-internal:collect $mode $node)
   (case $node
     (((fvar $n) (if (or (== $mode with-hints) (or (== $mode names) (== $mode fvars))) (LCons $n LNil) LNil))
      ((apply $label $xs)
       (let $body (ast:list-concat-onto $xs LNil)
         (if (== $mode labels) (LCons $label $body) $body)))
      ((coll $k $xs $rest) (ast:list-concat-onto $xs (ast-internal:rest $mode $k $rest)))
      ((lambda (some $n) $xs) (if (== $mode with-hints) (LCons $n $xs) $xs))
      ((lambda none $xs) $xs)
      ((mlambda $arity $ns $xs)
       (if (== $mode with-hints)
           (case (ast-internal:val-mlambda-hints $arity $ns)
             ((AST:Valid (ast:list-append $ns $xs)) ($fault $fault)))
           $xs))
      ((subst $xs $ys) (ast:list-append $xs $ys))
      ((spanned $xs $_span) $xs)
      ($_other LNil))))
(= (ast:fvars $term) (ast-internal:inspect ast-internal:collect fvars $term))
(= (ast:labels $term) (ast-internal:inspect ast-internal:collect labels $term))
(= (ast:all-names $term) (ast-internal:inspect ast-internal:collect with-hints $term))
(= (ast:names $term) (ast-internal:inspect ast-internal:collect names $term))
(= (ast:rests $term) (ast-internal:inspect ast-internal:collect rests $term))
(= (ast:vector-rests $term) (ast-internal:inspect ast-internal:collect vec-rests $term))
(= (ast:bag-rests $term) (ast-internal:inspect ast-internal:collect bag-rests $term))
(= (ast:kinded-rests $term) (ast-internal:inspect ast-internal:collect kinded-rests $term))

; Select the first occurrence in the same order used for name collection.
(= (ast-internal:first-depth LNil $rest) $rest)
(= (ast-internal:first-depth (LCons none $more) $rest) (ast-internal:first-depth $more $rest))
(= (ast-internal:first-depth (LCons (some $d) $_more) $rest) (some $d))
(= (ast-internal:capture ($d $name) $node)
   (case $node
     (((fvar $x) (if (== $x $name) (some $d) none))
      ((apply $_label $ds) (ast-internal:first-depth $ds none))
      ((coll $_kind $ds $rest) (ast-internal:first-depth $ds (if (== $rest (some $name)) (some $d) none)))
      ((lambda $_hint $x) $x)
      ((mlambda $_arity $_hints $x) $x)
      ((subst $x $y) (if (== $x none) $y $x))
      ((spanned $x $_span) $x)
      ($_other (case (ast-internal:arithmetic-node () $node) ((AST:Valid none) ($fault $fault)))))))
(= (ast:capture-depth $name $d $term)
   (if (not (langdef:host-value? "number" $d))
       (AST:Fault "invalid-capture-depth" "capture depth must be an integer")
       (ast:fold-extended ast-internal:capture ast-internal:pair-depth-push
         ast-internal:invalid-node ($d $name) $term)))

; ---- Locally-Nameless Shift, Open, Close, Subst & Reduce-Subst ----

; Shared scope-depth pusher for ($depth $env) pairs used by shift/open/close/subst.
(= (ast-internal:pair-depth-push ($d $env) $kind $h) ((ast:depth-push $d $kind $h) $env))

; Shift with cutoff-aware capture & underflow protection: free bvar i >= c must
; stay >= c after shifting by delta (never cross into bound slots 0..c-1).
; Once the index and cutoff have been checked, a shift is legal exactly
; when the moved occurrence remains outside the local binders.
(= (ast:shift-index $cut $delta $i)
   (if (< $i $cut) (bvar $i)
       (let $next (+ $i $delta)
         (if (< $next $cut) (AST:Fault "shift-underflow" $i) (bvar $next)))))
(= (ast-internal:shift-leaf ($c $d) $leaf)
   (case $leaf (((bvar $i) (ast:shift-index $c $d $i)) ($other $other))))

(= (ast:shift $cutoff $delta $term)
   (if (not (langdef:host-value? "unsigned" $cutoff))
       (AST:Fault "invalid-shift-cutoff" "shift cutoff must be a non-negative integer")
       (if (not (langdef:host-value? "number" $delta))
           (AST:Fault "invalid-shift-delta" "shift delta must be an integer")
           (case (ast-internal:check-arith $term)
             ((AST:Valid (ast:map-scoped ast-internal:shift-leaf ast-internal:pair-depth-push ($cutoff $delta) $term))
              ($f $f))))))

; Binder opening (ambient depth-0 replacement convention).
(= (ast-internal:open-leaf ($k $val) $leaf)
   (if (not (== (get-metatype $leaf) Expression)) $leaf
       (case $leaf
         (((bvar $i)
           (if (< $i $k) (bvar $i)
               (if (== $i $k) (ast:shift 0 $k $val) (bvar (- $i 1)))))
          ($other $other)))))

(= (ast:open $depth $val $term)
   (if (not (langdef:host-value? "unsigned" $depth))
       (AST:Fault "invalid-open-depth" "open depth must be a non-negative integer")
       (case (ast-internal:check-arith $val)
         ((AST:Valid
           (case (ast-internal:check-arith $term)
             ((AST:Valid (ast:map-scoped ast-internal:open-leaf ast-internal:pair-depth-push ($depth $val) $term))
              ($f $f))))
          ($f $f)))))

; Binder closing (fail-closed if target name appears in a coll rest).
(= (ast-internal:close-leaf ($k $name) $leaf)
   (if (not (== (get-metatype $leaf) Expression)) $leaf
       (case $leaf
         (((fvar $x) (if (== $x $name) (bvar $k) (fvar $x)))
          ((bvar $i) (if (< $i $k) (bvar $i) (bvar (+ $i 1))))
          ($other $other)))))

(= (ast-internal:close-rest ($_k $name) $ck $elems (some $r))
   (if (== $r $name) (AST:Fault "cannot-close-rest" $r) (AST:Ok (coll $ck $elems (some $r)))))

(= (ast:close $depth $name $term)
   (if (not (langdef:host-value? "unsigned" $depth))
       (AST:Fault "invalid-close-depth" "close depth must be a non-negative integer")
       (if (not (langdef:host-value? "string" $name))
           (AST:Fault "invalid-close-name" "close name must be a string")
           (case (ast-internal:check-arith $term)
             ((AST:Valid
               (ast-internal:unwrap-res
                 (ast-internal:map-scoped-res ast-internal:close-leaf ast-internal:close-rest
                   ast-internal:pair-depth-push ($depth $name) $term)))
              ($f $f))))))

; Shared lawful collection-rest splice / rename / fail-closed refusal.
(= (ast-internal:splice-rest $ck $elems $r $shifted)
   (if (not (== (get-metatype $shifted) Expression))
       (AST:Fault "invalid-rest-subst" $r)
       (case $shifted
         (((AST:Fault $s $d) (AST:Fault $s $d))
          ((fvar $r2) (AST:Ok (coll $ck $elems (some $r2))))
          ((coll $ck2 $es2 $r2)
           (if (== $ck $ck2)
               (AST:Ok (coll $ck (ast:list-append $elems $es2) $r2))
               (AST:Fault "invalid-rest-subst" $r)))
          ($_other (AST:Fault "invalid-rest-subst" $r))))))

; Single capture-avoiding Kleisli substitution.
(= (ast-internal:subst-leaf ($d ($name $val)) $leaf)
   (if (not (== (get-metatype $leaf) Expression)) $leaf
       (case $leaf
         (((fvar $x) (if (== $x $name) (ast:shift 0 $d $val) (fvar $x)))
          ($other $other)))))

(= (ast-internal:subst-rest ($d ($name $val)) $ck $elems (some $r))
   (if (== $r $name)
       (ast-internal:splice-rest $ck $elems $r (ast:shift 0 $d $val))
       (AST:Ok (coll $ck $elems (some $r)))))

(= (ast:subst $name $val $term)
   (if (not (langdef:host-value? "string" $name))
       (AST:Fault "invalid-subst-name" "subst name must be a string")
       (case (ast-internal:check-arith $val)
         ((AST:Valid
           (case (ast-internal:check-arith $term)
             ((AST:Valid
               (ast-internal:unwrap-res
                 (ast-internal:map-scoped-res ast-internal:subst-leaf ast-internal:subst-rest
                   ast-internal:pair-depth-push (0 ($name $val)) $term)))
              ($f $f))))
          ($f $f)))))

; Simultaneous capture-avoiding substitution over AstStrMap.
(= (ast-internal:subst-many-leaf ($d $map) $leaf)
   (if (not (== (get-metatype $leaf) Expression)) $leaf
       (case $leaf
         (((fvar $x) (case (ast:str-map-get $map $x)
                       (((some $val) (ast:shift 0 $d $val))
                        (none (fvar $x))
                        ((AST:Fault $s $d2) (AST:Fault $s $d2))
                        ($bad (AST:Fault "invalid-str-map" $bad)))))
          ($other $other)))))

(= (ast-internal:subst-many-rest ($d $map) $ck $elems (some $r))
   (case (ast:str-map-get $map $r)
     (((some $val) (ast-internal:splice-rest $ck $elems $r (ast:shift 0 $d $val)))
      (none (AST:Ok (coll $ck $elems (some $r))))
      ((AST:Fault $s $d2) (AST:Fault $s $d2))
      ($bad (AST:Fault "invalid-str-map" $bad)))))

(= (ast:subst-many $str-map $term)
   (if (not (== (get-metatype $str-map) Expression))
       (AST:Fault "invalid-subst-map" $str-map)
       (case $str-map
         (((AstStrMap $cap $buckets)
           (if (ast-internal:valid-str-map? $cap $buckets)
               (case (ast-internal:check-arith $term)
                 ((AST:Valid
                   (ast-internal:unwrap-res
                     (ast-internal:map-scoped-res ast-internal:subst-many-leaf ast-internal:subst-many-rest
                       ast-internal:pair-depth-push (0 (AstStrMap $cap $buckets)) $term)))
                  ($f $f)))
               (AST:Fault "invalid-subst-map" $str-map)))
          ((AST:Fault $s $d) (AST:Fault $s $d))
          ($bad (AST:Fault "invalid-subst-map" $bad))))))

; Bottom-up explicit substitution elimination via ast:cata.
(= (ast-internal:rsub-alg $node)
   (if (not (== (get-metatype $node) Expression)) $node
       (case $node (((subst $b $v) (ast:open 0 $v $b)) ($other $other)))))

(= (ast:reduce-subst $term)
   (case (ast-internal:check-arith $term)
     ((AST:Valid (ast:cata ast-internal:rsub-alg $term)) ($f $f))))

; ---- Lossless Canonical BNF <-> AST Bridge ----
; (fvar "x") exports as (bnf ASTFVar "x") and imports back to (fvar "x"),
; preserving full round-trip bijectivity alongside (lit-string "x") <-> "x".

(= (ast-internal:from-bnf-seq $seq $i $n)
   (if (>= $i $n) (AST:Ok LNil)
       (case (ast:from-bnf (index-atom $seq $i))
         (((AST:Fault $s $d) (AST:Fault $s $d))
          ($h2 (case (ast-internal:from-bnf-seq $seq (+ $i 1) $n)
                 (((AST:Ok $t2) (AST:Ok (LCons $h2 $t2))) ($f $f))))))))

(= (ast:from-bnf $term)
   (if (list:is-list $term)
       (case (ast-internal:from-bnf-seq $term 0 (size-atom $term))
         (((AST:Ok $elems) (coll vec $elems none)) ($f $f)))
       (if (langdef:host-value? "string" $term) (lit-string $term)
           (if (langdef:host-value? "number" $term) (lit-int $term)
               (if (== (get-metatype $term) Symbol) (lit-symbol (ast-internal:sym->str $term))
                   (if (== (get-metatype $term) Expression)
                       (let $n (size-atom $term)
                         (if (== $n 0)
                             (AST:Fault "from-bnf-malformed" "empty expression is not a canonical BNF node")
                             (let $head (index-atom $term 0)
                               (if (not (== (get-metatype $head) Symbol))
                                   (AST:Fault "from-bnf-malformed" "expression head must be bnf")
                                   (if (< $n 2)
                                       (AST:Fault "from-bnf-malformed" "canonical BNF node expects (bnf NAME ...)")
                                       (if (not (== $head bnf))
                                           (AST:Fault "from-bnf-malformed" "expression head must be bnf")
                                           (let $name (index-atom $term 1)
                                             (if (or (== (get-metatype $name) Symbol) (langdef:host-value? "string" $name))
                                                 (let $is-fvar (if (== $name ASTFVar)
                                                                   (if (== $n 3) (langdef:host-value? "string" (index-atom $term 2)) False)
                                                                   False)
                                                   (if $is-fvar
                                                       (fvar (index-atom $term 2))
                                                       (case (ast-internal:from-bnf-seq $term 2 $n)
                                                         (((AST:Ok $args) (apply $name $args)) ($f $f)))))
                                                 (AST:Fault "from-bnf-malformed" "bnf constructor name must be symbol or string")))))))))
                       (AST:Fault "from-bnf-unsupported" "unsupported value for canonical BNF")))))))

(= (ast-internal:to-bnf-lv $xs)
   (if (not (== (get-metatype $xs) Expression))
       (if (== $xs LNil) (AST:Ok (list:from ())) (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))
       (case $xs
         (((LCons $h $t)
           (case (ast-internal:to-bnf-go $h)
             (((AST:Fault $s $d) (AST:Fault $s $d))
              ($h2 (case (ast-internal:to-bnf-lv $t)
                     (((AST:Ok $t2) (AST:Ok (ast-internal:lv-cons $h2 $t2))) ($f $f)))))))
          ($_bad (AST:Fault "invalid-term-list" "expected LCons/LNil term list"))))))

(= (ast-internal:to-bnf-go $term)
   (if (not (== (get-metatype $term) Expression))
       (AST:Fault "malformed-ast" "AST node must be a non-empty expression")
       (case $term
         (((apply $name $args)
           (let $sym-res (if (langdef:host-value? "string" $name)
                             (ast-internal:safe-str->sym $name "to-bnf-unsupported" "empty or NUL-containing symbol cannot be exported to canonical BNF")
                             (if (== (get-metatype $name) Symbol)
                                 (AST:Ok $name)
                                 (AST:Fault "invalid-label" "apply label must be string or symbol")))
             (case $sym-res
               (((AST:Ok $sym)
                 (case (ast-internal:to-bnf-lv $args)
                   (((AST:Ok $items)
                     (let $with-name (ast-internal:lv-cons $sym $items)
                       (ast-internal:lv->expr (ast-internal:lv-cons bnf $with-name))))
                    ($f $f))))
                ($f $f)))))
          ((coll vec $elems none)
           (case (ast-internal:to-bnf-lv $elems) (((AST:Ok $items) $items) ($f $f))))
          ((coll vec $_ (some $_r)) (AST:Fault "to-bnf-unsupported" "collection rest has no canonical BNF form"))
          ((coll bag $_ $__) (AST:Fault "to-bnf-unsupported" "bag collection has no canonical BNF form"))
          ((coll set $_ $__) (AST:Fault "to-bnf-unsupported" "set collection has no canonical BNF form"))
          ((coll $_k $_es $_r) (AST:Fault "invalid-coll-kind" "coll kind must be bag, set, or vec"))
          ((lit-string $s) $s)
          ((lit-int $n) $n)
          ((lit-symbol $s)
           (if (not (langdef:host-value? "string" $s))
               (AST:Fault "invalid-lit-symbol" "lit-symbol expects a string spelling")
               (case (ast-internal:safe-str->sym $s "to-bnf-unsupported" "empty or NUL-containing symbol cannot be exported to canonical BNF")
                 (((AST:Ok $sym) $sym) ($f $f)))))
          ((spanned $t $sp)
           (case $sp (((span $_s $_e) (ast-internal:to-bnf-go $t))
                      ($_bad (AST:Fault "invalid-span" "span expects (span start stop)")))))
          ((fvar $n) (if (langdef:host-value? "string" $n) (bnf ASTFVar $n)
                         (AST:Fault "invalid-fvar-name" "fvar name must be a string")))
          ((bvar $_i) (AST:Fault "to-bnf-unsupported" "de Bruijn bvar requires named lowering before BNF export"))
          ((lambda $_o $_b) (AST:Fault "to-bnf-unsupported" "lambda requires grammar binder lowering before BNF export"))
          ((mlambda $_k $_ns $_b) (AST:Fault "to-bnf-unsupported" "mlambda requires grammar binder lowering before BNF export"))
          ((subst $_b $_v) (AST:Fault "to-bnf-unsupported" "explicit subst must be reduced before BNF export"))
          ($other (ast-internal:malformed-fault $other))))))

(= (ast:to-bnf $term)
   (case (ast-internal:check-arith $term)
     ((AST:Valid (ast-internal:to-bnf-go $term)) ($f $f))))

; ---- Native ABT Named-Binding Bridge (CeTTa langdef:* C ABT Primitives) ----

(= (ast-internal:bnf-binding-list $binding)
   (if (not (== (get-metatype $binding) Expression))
       (AST:Fault "unknown-binding-kind" $binding)
       (case $binding
         (((BindTelescope $field $scopes $forms) (AST:Ok (BindTelescope (In $field 2) $scopes $forms)))
          ((BindPattern $field $scopes) (AST:Ok (BindPattern $field $scopes)))
          ($bad (AST:Fault "unknown-binding-kind" $bad))))))

(= (ast-internal:bnf-rule-arity $label $rules)
   (if (not (== (get-metatype $rules) Expression))
       (AST:Fault "no-such-constructor" $label)
       (case $rules
         (((LCons $rule $rest)
           (case $rule
             (((GrammarRule $name $_cat $params $_syn $_ev)
               (if (== $name $label) (ast:list-length $params) (ast-internal:bnf-rule-arity $label $rest)))
              ($bad (AST:Fault "malformed-grammar-rule" $bad)))))
          ($bad (AST:Fault "malformed-grammar-rules" $bad))))))

(= (ast-internal:bnf-fields-count $fields)
   (if (not (== (get-metatype $fields) Expression))
       (AST:Fault "malformed-binder-fields" $fields)
       (let $n (size-atom $fields)
         (if (> $n 0)
             (if (== (index-atom $fields 0) Fields)
                 (AST:Ok (- $n 1))
                 (AST:Fault "malformed-binder-fields" $fields))
             (AST:Fault "malformed-binder-fields" $fields)))))

(= (ast-internal:bnf-binding-decls-lv $rules $binders $i $n)
   (if (>= $i $n)
       (AST:Ok (list:from ()))
       (case (index-atom $binders $i)
         (((Binds $ctor $fields $binding)
           (if (not (== (get-metatype $ctor) Symbol))
               (AST:Fault "malformed-binder" $ctor)
               (let $label (ast-internal:sym->str $ctor)
                 (case (ast-internal:bnf-rule-arity $label $rules)
                   (((AST:Fault $s $d) (AST:Fault $s $d))
                    ($arity
                     (case (ast-internal:bnf-fields-count $fields)
                       (((AST:Ok $fcount)
                         (if (== $arity $fcount)
                             (case (ast-internal:bnf-binding-list $binding)
                               (((AST:Ok $b2)
                                 (let $decl (AbtSignature (Head bnf $ctor) $fields $b2)
                                   (case (ast-internal:bnf-binding-decls-lv $rules $binders (+ $i 1) $n)
                                     (((AST:Ok $tail) (AST:Ok (ast-internal:lv-cons $decl $tail)))
                                      ($f $f)))))
                                ($f $f)))
                             (AST:Fault "binder-fields-differ" ($ctor $arity $fields))))
                        ($f $f)))))))))
          ($other (AST:Fault "malformed-binder" $other))))))

(= (ast:bnf-binding-signature $language $names $binders)
   (if (not (== (get-metatype $language) Expression))
       (AST:Fault "invalid-canonical-language" $language)
       (case $language
         (((GSLTLanguageDefWireV1 $_name $_types $rules $_eqs $_rws)
           (if (or (== (get-metatype $binders) Expression) (list:is-list $binders))
               (case (ast-internal:bnf-binding-decls-lv $rules $binders 0 (size-atom $binders))
                 (((AST:Ok $decls)
                   (let $with-names (ast-internal:lv-cons $names $decls)
                     (ast-internal:lv->expr (ast-internal:lv-cons AbtSignatures $with-names))))
                  ($f $f)))
               (AST:Fault "malformed-binders" $binders)))
          ($fault (AST:Fault "invalid-canonical-language" $fault))))))

(= (ast:named-free-names $signature $term) (langdef:free-names $signature $term))
(= (ast:named-subst $signature $bindings $term) (langdef:substitute-names $signature $bindings $term))
(= (ast:named-rename-apart $signature $avoid $term) (langdef:rename-apart $signature $avoid $term))
(= (ast:named-alpha-eq? $signature $left $right) (langdef:alpha-equal $signature $left $right))
(= (ast:named-resolve-context $signature $context $term) (langdef:resolve-context $signature $context $term))
(= (ast:named-instantiate $signature $avoid $term) (langdef:instantiate-names $signature $avoid $term))

; ---- Direct Structured tcalc Form Construction (Atom-Sealed, Fail-Closed) ----

(= (ast-internal:tcalc-collect-seq $seq $i $n $acc)
   (if (>= $i $n) $acc
       (let $acc2 (ast-internal:tcalc-collect-vars (index-atom $seq $i) $acc)
         (ast-internal:tcalc-collect-seq $seq (+ $i 1) $n $acc2))))

(= (ast-internal:tcalc-collect-vars $t $acc)
   (if (not (or (== (get-metatype $t) Expression) (list:is-list $t))) $acc
       (case $t
         (((var $x) (case (ast-internal:list-index (var $x) $acc 0) ((none (LCons (var $x) $acc)) ($_found $acc))))
          ($other (ast-internal:tcalc-collect-seq $t 0 (size-atom $t) $acc))))))

(= (ast-internal:list-index $x LNil $i) none)
(= (ast-internal:list-index $x (LCons $h $t) $i)
   (if (== $x $h) (some $i) (ast-internal:list-index $x $t (+ $i 1))))

(= (ast-internal:tcalc-var-sym $v $vars)
   (case (ast-internal:list-index $v $vars 0)
     (((some $i) (str:string->symbol (format-args "$v{}" ($i))))
      (none (str:string->symbol "$v")))))

(= (ast-internal:tcalc-lower-seq $seq $i $n $vars)
   (if (>= $i $n) (list:from ())
       (let $t (ast-internal:tcalc-lower-seq $seq (+ $i 1) $n $vars)
         (case (ast-internal:tcalc-lower-expr-lv (index-atom $seq $i) $vars)
           (((AST:Leaf $x) (ast-internal:lv-cons $x $t))
            ((AST:List $lv) (ast-internal:lv-cons (ast-internal:lv->expr $lv) $t)))))))

(= (ast-internal:tcalc-lower-expr-lv $t $vars)
   (if (not (or (== (get-metatype $t) Expression) (list:is-list $t)))
       (AST:Leaf $t)
       (case $t
         (((var $x) (AST:Leaf (ast-internal:tcalc-var-sym (var $x) $vars)))
          ((smallerThan $a $b)
           (let $lt (str:string->symbol "<")
             (let $l1 (case (ast-internal:tcalc-lower-expr-lv $b $vars)
                        (((AST:Leaf $xb) (ast-internal:lv-cons $xb (list:from ())))
                         ((AST:List $lvb) (ast-internal:lv-cons (ast-internal:lv->expr $lvb) (list:from ())))))
               (let $l2 (case (ast-internal:tcalc-lower-expr-lv $a $vars)
                          (((AST:Leaf $xa) (ast-internal:lv-cons $xa $l1))
                           ((AST:List $lva) (ast-internal:lv-cons (ast-internal:lv->expr $lva) $l1))))
                 (AST:List (ast-internal:lv-cons $lt $l2))))))
          ($other (AST:List (ast-internal:tcalc-lower-seq $t 0 (size-atom $t) $vars)))))))

(= (ast-internal:tcalc-rule-ok $rule)
   (if (not (== (get-metatype $rule) Expression))
       (AST:Fault "malformed-tcalc-rule" $rule)
       (case $rule
         (((tcrule $name $clauses)
           (case (ast:list->listval $clauses)
             (((AST:Fault $s $d) (AST:Fault "malformed-tcalc-clauses" $d))
              ($clv
               (let $raw (ast-internal:lv-cons transform (ast-internal:lv-cons $name $clv))
                 (let $vars (ast:list-reverse (ast-internal:tcalc-collect-vars $raw LNil))
                   (AST:Ok (ast-internal:tcalc-lower-seq $raw 0 (size-atom $raw) $vars))))))))
          ($bad (AST:Fault "malformed-tcalc-rule" $bad))))))

(= (ast-internal:tcalc-rule-form-lv $rule)
   (case (ast-internal:tcalc-rule-ok $rule)
     (((AST:Ok $lv) $lv)
      ((AST:Fault $s $d) (ast-internal:fault-lv $s $d)))))

(= (ast:tcalc-rule-form $rule)
   (ast-internal:lv->expr (ast-internal:tcalc-rule-form-lv $rule)))

(= (ast-internal:tcalc-rules-lv $rules)
   (if (not (== (get-metatype $rules) Expression))
       (if (== $rules LNil) (AST:Ok (list:from ())) (AST:Fault "malformed-tcalc-rules" $rules))
       (case $rules
         (((LCons $r $rs)
           (case (ast-internal:tcalc-rule-ok $r)
             (((AST:Ok $rlv)
               (let $rf (ast-internal:lv->expr $rlv)
                 (case (ast-internal:tcalc-rules-lv $rs)
                   (((AST:Ok $tail) (AST:Ok (cons-atom $rf $tail))) ($f $f)))))
              ($fault $fault))))
          ($bad (AST:Fault "malformed-tcalc-rules" $bad))))))

(= (ast-internal:tcalc-program-forms-lv $headers $rules $facts)
   (case (ast:list->listval $headers)
     (((AST:Fault $s $d) (ast-internal:fault-lv "malformed-tcalc-headers" $d))
      ($hlv
       (case (ast-internal:tcalc-rules-lv $rules)
         (((AST:Ok $rlv)
           (case (ast:list->listval $facts)
             (((AST:Fault $s $d) (ast-internal:fault-lv "malformed-tcalc-facts" $d))
              ($flv (ast-internal:lv-append $hlv (ast-internal:lv-append $rlv $flv))))))
          ((AST:Fault $s $d) (ast-internal:fault-lv $s $d))))))))

(= (ast:tcalc-program-forms $headers $rules $facts)
   (ast-internal:lv->expr (ast-internal:tcalc-program-forms-lv $headers $rules $facts)))
