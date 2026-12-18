; Compile in a private immutable module, even when the caller edits
; its own equations between requests. Each record gets its own slots.
!(import! &self relay_image)

(= (build:compiler)
   (new $private
      (let $_ (in $private (import! &self relay_family_rebuild))
        (in $private
           (let* (($defs (answers:values (reify
                     (let $t (get-atoms &self) (scope:generalize $t)))))
                  ($rows (map-atom $defs $cut
                     (let $form (scope:fresh $cut) (quote (Record $form))))))
              (module:install (cons-atom Source $rows)))))))

(= (build:request $base $item)
   (case $item
      (((On $F $source)
        (case (module:query $base (quote (type:induction $F)))
           (((Answers ((Induction $id $shape)))
              (if (== (get-metatype $source) Expression)
                  (if (> (size-atom $source) 1)
                      (let ($tag $rows) (decons-atom $source)
                         (if (== $tag Source)
                            (let $cuts (map-atom $rows $r (scope:generalize $r))
                                (quote (Request $F $shape $cuts)))
                            MissingSignature))
                      MissingSignature)
                  MissingSignature))
            ($bad UnknownFamily))))
       ($bad ExpectedGroup))))

(= (build:reverse $xs) (foldl-atom $xs () $out $x (cons-atom $x $out)))
(= (build:records $base $groups)
    (let* (((Answers ($ds)) (module:query $base (quote (type:declarations))))
           ($basis (filter-atom (cdr-atom $ds) (: $x $v) (not (== $x Nat))))
           ($head (map-atom $basis $e (quote (Contextual 0 $e))))
           ($reversed (foldl-atom $groups (build:reverse $head) $rev
                         (Group $key $context $cells $ar $rows)
                         (foldl-atom $rows $rev $acc $row (cons-atom $row $acc)))))
       (build:reverse $reversed)))

; A successful translation isn't a signature or a proof. Recheck
; every definition and constructor law against the current basis.
(= (build:install $compiler $groups $report $base)
   (let* (($records (build:records $base $groups))
          ($rows (map-atom $records $r
                    (let $form (scope:fresh $r) (quote (Record $form)))))
          ($m (module:install (cons-atom Source $rows))))
     (case $m
       (((Unadmitted $reason) $m)
        ($module
          (if (== (module:scoped $m) (cons-atom ScopedRecords $records))
              (let $again (fn job (build:again $compiler $groups $base job))
                 (quote (Built $m $report $again)))
              (NotBuilt ScopeMismatch)))))))

(= (build:requests $base $items)
   (if (and (== (get-metatype $items) Expression) (not (== $items ())))
       (let* (($requests (map-atom $items $item (build:request $base $item)))
              ($ok (foldl-atom $requests Ready $st $r
                    (case $r (((Request $f $info $cuts) $st) ($why $why))))))
         (if (== $ok Ready) (quote (Inputs $requests)) (NotTranslated $ok)))
       (NotTranslated ExpectedGroup)))

; The previous inputs also serve as the key for an unchanged batch.
; With the same compiler, the prior arities are determined in order.
; Even a complete hit only avoids translation, never admission.
(= (build:inputs $groups)
   (map-atom $groups (Group (Input $prior $F $shape $records) $hdr $saved $ar $output)
       (quote (Request $F $shape $records))))

(= (build:run $compiler $old $base $items)
   (case (build:requests $base $items)
     (((Inputs $requests)
        (if (== $requests (build:inputs $old))
            (let $report (map-atom $old (Group $from $hdr $cells (Arity $name $n) $body)
                            (quote (Reused $name)))
              (build:install $compiler $old $report $base))
            (case (module:query $compiler
                   (quote (memo:translate (quote $requests) (quote $old))))
              (((Answers ((Translation $groups $report)))
                  (build:install $compiler $groups $report $base))
               ((Answers ((NotTranslated $why))) (NotTranslated $why))
               ($other (NotBuilt $other))))))
      ($other $other))))

(= (build:start $base $items) (build:run (build:compiler) () $base $items))
(= (build:again $compiler $groups $previous (Revise $base $items))
   (build:run $compiler $groups $base $items))
(= (build:revise $build $base $items)
   (case $build
      (((Built $m $report $again) (App $again (quote (Revise $base $items))))
       ($other $other))))
(= (build:report $build)
   (case $build (((Built $m $report $again) $report) ($other $other))))
(= (build:module $build)
   (case $build (((Built $m $report $again) $m) ($other $other))))

; A pin is a local expectation under the same runtime semantics, not
; a proof from the image. Keep the pin independently of the payload.
(= (build:key $compiler $base $requests)
   (let* (($code (image:scoped $compiler)) ($theory (build:records $base ()))
          ($source (quote (Source (Record (Equations 1 $code $theory $requests))))))
     (if (== (get-metatype $code) Grounded)
         (case (image:pack $source)
           (((RelayImage 1 $key $body) $key) ($other NoKey)))
         NoKey)))

(= (build:again $compiler $groups $previous SourceKey)
   (build:key $compiler $previous (build:inputs $groups)))

(= (build:pin $build)
   (case $build
     (((Built $m $report $again)
        (let* (($key (App $again SourceKey)) ($result (image:scoped $m)))
           (if (and (== (get-metatype $key) Grounded) (== (get-metatype $result) Grounded))
               (EquationImage 1 $key $result) NoKey)))
      ($other NoKey))))

; Installation checks the new module. Compare the entire scoped
; record sequence, including ordinary executable equations and laws.
; A restored module contains no cache or revision continuation.
(= (build:restore $pin $base $items $image)
   (case $pin
     (((EquationImage 1 $wanted $output)
       (case (build:requests $base $items)
         (((Inputs $requests)
            (let $key (build:key (build:compiler) $base $requests)
              (if (and (== (get-metatype $key) Grounded) (== $key $wanted))
                  (let $loaded (image:load $image)
                     (let $actual (image:scoped $loaded)
                       (if (and (== (get-metatype $actual) Grounded) (== $actual $output))
                           $loaded (NotRestored OutputChanged))))
                  (NotRestored InputChanged))))
          ($bad $bad))))
      ($bad (NotRestored ExpectedPin)))))
