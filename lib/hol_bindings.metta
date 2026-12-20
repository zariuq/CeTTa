; A binder place is (hol:binder ROOT PLACE). PLACE is root or (child PLACE PORT).
; (hol:binding-at ROOT (fn arg body ...)) resolves the variable at that use.
; (hol:redirect-binding SESSION ROOT PORTS OLD NEW) returns a term with just that
; use redirected. Both owners must belong to ROOT and NEW must be in scope.
; An intervening binder hiding the requested spelling requires alpha-renaming first.
!(import! &self holkernel)

(= (hol:binding-at $root $ports)
   (case (hol:binding-focus $root $ports)
     (((hol:focus $node $scope $frames) (hol:binding-find $root $node $scope))
      ($error $error))))

(= (hol:binding-focus $root $ports)
   (case (hol:graph-type-of $root)
     (((hol:refused $why) (hol:refused $why))
      ($type (hol:binding-walk $root root $ports () ())))))

(= (hol:binding-walk $node $place $ports $scope $frames)
   (if (== (get-metatype $ports) Expression)
       (if (== $ports ())
           (hol:focus $node $scope $frames)
           (let ($port $rest) (decons-atom $ports)
             (case $port
               ((body (case (hol:graph-dest-lam $node)
                        (((hol:refused $why) (hol:refused $why))
                         (($var $term) (hol:binding-walk $term (child $place body) $rest
                                         (push $var $place $scope) (abstract $var $frames))))))
                (fn (hol:binding-app $node $place fn $rest $scope $frames))
                (arg (hol:binding-app $node $place arg $rest $scope $frames))
                ($other (hol:refused "unknown binding port"))))))
       (hol:refused "expected a list of binding ports")))

(= (hol:binding-app $node $place $port $rest $scope $frames)
   (case (hol:graph-dest-app $node)
     (((hol:refused $why) (hol:refused $why))
      (($f $x) (if (== $port fn)
                   (hol:binding-walk $f (child $place fn) $rest $scope (apply-to $x $frames))
                   (hol:binding-walk $x (child $place arg) $rest $scope (apply $f $frames)))))))

(= (hol:binding-find $root $node ()) hol:no-binding)
(= (hol:binding-find $root $node (push $var $place $outer))
   (if (hol:graph-same $node $var) (hol:binder $root $place) (hol:binding-find $root $node $outer)))

(= (hol:same-binder $candidate $r $place)
   (case $candidate
     (((hol:binder $other $p) (if (== $place $p) (hol:graph-same $other $r) False))
      ($invalid False))))

(= (hol:redirect-binding $s $root $ports $old $new)
   (case (hol:binding-focus $root $ports)
     (((hol:focus $node $scope $frames)
       (case $new
         (((hol:binder $ownerRoot $place)
           (if (hol:graph-same $root $ownerRoot)
               (case (hol:binding-find $root $node $scope)
                 (((hol:binder $r $oldPlace)
                   (if (hol:same-binder $old $r $oldPlace)
                       (hol:binding-replace $s $root $node $place $scope $scope $frames)
                       (hol:refused "old binder differs")))
                  ($free (hol:refused "selected use has no binder"))))
               (hol:refused "binder belongs to another root")))
          ($other (hol:refused "expected a binder place")))))
      ($error $error))))

(= (hol:binding-replace $s $r $node $target () $scope $frames)
   (hol:refused "binder is outside this occurrence"))
(= (hol:binding-replace $s $r $node $target (push $var $place $outer) $scope $frames)
   (if (== $place $target)
       (if (hol:graph-same (hol:graph-type-of $var) (hol:graph-type-of $node))
           (if (hol:same-binder (hol:binding-find $r $var $scope) $r $target)
               (hol:binding-rebuild $s $var $frames)
               (hol:refused "binder is shadowed"))
           (hol:refused "binder type differs"))
       (hol:binding-replace $s $r $node $target $outer $scope $frames)))

(= (hol:binding-rebuild $s $t ()) $t)
(= (hol:binding-rebuild $s $t (abstract $v $rest))
   (hol:binding-rebuild $s (hol:graph-lam $s $v $t) $rest))
(= (hol:binding-rebuild $s $t (apply $f $rest))
   (hol:binding-rebuild $s (hol:graph-app $s $f $t) $rest))
(= (hol:binding-rebuild $s $t (apply-to $x $rest))
   (hol:binding-rebuild $s (hol:graph-app $s $t $x) $rest))
