; Present a selected, already checked family to the dependent rules.
; Keep a dictionary beside each table: indices into the table are local
; addresses, never persistent identities for constructors or proofs.
!(import! &self formation)
!(import-as! &self mathematics math)
!(import! &self judgment)
!(import! &self nat)
!(import! &self relay (reverse))
!(import-as! &self conversion conv)
!(import-as! &self equations eqs)
!(import! &self theory)

(= (family:find $names $name $site)
   (foldl-atom (reverse $names) Absent $slot $key
     (if (== $name $key) (eqs:symbol $site FirstRow)
        (if (== $slot Absent) Absent (eqs:node $site AfterRow (cons-atom $slot ()))))))

(= (family:fields $site $xs)
   (foldl-atom (reverse $xs) (eqs:symbol $site NoFields) $acc $x
     (eqs:node $site Field ($x $acc))))

(= (family:call $names $site $key $arg)
   (case (scope:view $key)
     (((Leaf $name)
        (case (family:find $names $name $site)
          ((Absent Unsupported)
           ($slot (eqs:node $site Invoke ($slot (family:index $names $arg)))))))
      ($bad Unsupported))))

; A lambda in a LetIndex is a scoped argument. The body of a
; definition is translated once in the preceding method context.
(= (family:application $names $site $fn $arg)
   (case (scope:view $fn)
     (((Children ($op $key))
       (case (scope:view $op)
         (((Leaf Ref) (family:call $names $site $key $arg))
          ((Leaf Lam) (eqs:node $site LetIndex
                       ((family:index $names $arg) (family:index $names $fn))))
          ($bad Unsupported))))
      ($bad Unsupported))))

(= (family:index $names $site)
   (case (scope:view $site)
     (((Bound $i) $site)
      ((Leaf $label) (case $label ((zero $site) (succ $site) (Nat $site) ($bad Unsupported))))
      ((Children $all)
       (case $all
         ((() Unsupported)
          ($nonempty
           (let ($head $args) (decons-atom $nonempty)
             (case (scope:view $head)
               (((Leaf Ref) (case $args
                 ((($key $arg) (family:call $names $site $key $arg)) ($bad Unsupported))))
                ((Leaf App) (case $args
                 ((($fn $arg) (family:application $names $site $fn $arg)) ($bad Unsupported))))
                ((Leaf $op)
                 (if (formation:selected (quote (succ Pair Fst Snd Lam Sigma IndG Params Cases Case Indices)) $op)
                     (eqs:node $site $op (map-atom $args $x (family:index $names $x)))
                     Unsupported))
                ($bad Unsupported))))))))
      ($bad Unsupported))))

(= (family:at $names $site $indices)
   (eqs:node $site Fibre (cons-atom
      (family:fields $site (map-atom $indices $x (family:index $names $x))) ())))

(= (family:fibre $names $name $site)
   (case (scope:view $site)
     (((Leaf $key) (if (== $key $name) (family:at $names $site ()) Unsupported))
      ((Children $xs)
       (if (== $xs ()) Unsupported
         (let ($op $args) (decons-atom $xs)
           (if (== (scope:view $op) (Leaf $name))
               (family:at $names $site $args) Unsupported))))
      ($bad Unsupported))))

(= (family:row $names $name $site)
   (case (scope:view $site)
     (((Children ($op $a $b))
       (if (== (scope:view $op) (Leaf Pi))
         (let $domain (if (== (scope:view $a) (Leaf Nat)) $a (family:fibre $names $name $a))
           (eqs:node $site Pi ($domain (family:row $names $name $b))))
         (family:fibre $names $name $site)))
      ($other (family:fibre $names $name $site)))))

(= (family:method $state $item)
   (case ($state $item)
     ((((Methods $names $methods) (: $key (Definition $type $body)))
       (case ((scope:view (Contextual 0 $type)) (family:index $names (Contextual 0 $body)))
          ((((Children ((Contextual 0 Pi) (Contextual 0 Nat) $out)) (Contextual 0 $fn))
             (case (scope:view (Contextual 0 $fn))
                (((Children ((Contextual 0 Lam) $inner))
                   (Methods (cons-atom $key $names) (quote (MethodBody $fn $methods))))
                 ($bad (Outside method)))))
           ($bad (Outside method)))))
      ($other (Outside method)))))

(= (family:append-row $method-names $name $state $ctor)
   (case $state
     (((Table $tags $rows)
       (let ($label $body) $ctor
          (case (family:row $method-names $name (Contextual 0 $body))
            (((Contextual 0 $row)
              (Table (cons-atom $label $tags) (quote (Row $row $rows))))
             ($bad (Outside constructor))))))
      ($bad $bad))))

(= (family:numeric $declarations)
   (case (reverse (cdr-atom $declarations))
     ((() (Outside empty))
      ($entries
        (let ($end $rest) (decons-atom $entries)
          (case $end
            (((: $name (Inductive 0 $kind $ctors))
               (case (foldl-atom (reverse $rest) (Methods () NoMethods) $s $d (family:method $s $d))
                 (((Methods $uses $defs)
                    (case (foldl-atom (reverse (cdr-atom $ctors)) (Table () EndRows) $s $c
                             (family:append-row $uses $name $s $c))
                      (((Table $keys $rows) (let $ids (reverse (cons-atom $name $uses))
                            (quote (Presentation $ids $keys $defs $rows))))
                       ($bad $bad))))
                  ($bad $bad))))
             ($bad (Outside family)))))))))

; Ground constructor expressions are not evaluated. Distinguish an
; unknown constructor from a numeral and keep argument order.
(= (family:natural $x)
   (case (scope:view $x)
     (((Leaf zero) True)
      ((Children ($op $n)) (if (== (scope:view $op) (Leaf succ)) (family:natural $n) False))
      ($bad False))))

(= (family:constructor $tags $site $head $args)
   (case (family:find $tags $head $site)
     ((Absent Unsupported)
      ($tag (eqs:node $site Build
             ($tag (family:fields $site (map-atom $args $x (family:word $tags $x)))))))))

(= (family:word $tags $site)
   (if (family:natural $site) $site
     (case (scope:view $site)
       (((Leaf $head) (family:constructor $tags $site $head ()))
        ((Children $all)
         (if (< (size-atom $all) 2) Unsupported
            (let ($op $args) (decons-atom $all)
              (case (scope:view $op)
                (((Leaf $head) (family:constructor $tags $site $head $args))
                 ($bad Unsupported))))))
        ($bad Unsupported)))))

(= (family:expected $name $site)
   (case (scope:view $site)
     (((Leaf $key) (if (== $key $name) (eqs:symbol $site NoFields) Unsupported))
      ((Children $xs)
       (if (< (size-atom $xs) 2) Unsupported
          (let ($op $args) (decons-atom $xs)
            (if (and (== (scope:view $op) (Leaf $name))
                     (foldl-atom $args True $ok $x (and $ok (family:natural $x))))
                (family:fields $site $args) Unsupported))))
      ($bad Unsupported))))

; A single family name asks for its reference closure. A list names
; an exact projection in declaration order. Inspect only the type
; declarations in the selected module, never equations in the caller.
(= (family:need $key $seen)
   (if (formation:selected $seen $key) $seen (cons-atom $key $seen)))
(= (family:directory $all)
   (foldl-atom (cdr-atom $all) () $known $item
      (case $item
        (((: $name (Inductive $n $h $rs))
           (if (== $name Nat) $known
             (let $tags (map-atom (cdr-atom $rs) ($tag $decl) $tag)
               (cons-atom (Heading $name $tags) $known))))
         ($other $known)))))
(= (family:include $directory $key $seen)
   (foldl-atom $directory $seen $names (Heading $name $tags)
      (if (or (== $key $name) (formation:selected $tags $key))
          (family:need $name $names) $names)))
(= (family:dependencies $directory $site $seen)
   (case (scope:view $site)
     (((Children $parts)
        (let $next (if (>= (size-atom $parts) 2)
                       (case ((scope:view (car-atom $parts)) (scope:view (index-atom $parts 1)))
                         ((((Leaf Ref) (Leaf $label)) (family:need $label $seen))
                          ($other $seen))) $seen)
           (foldl-atom $parts $next $acc $x (family:dependencies $directory $x $acc))))
      ((Leaf $key) (family:include $directory $key $seen))
      ($atom $seen))))
(= (family:closure $all $root $subject)
   (let* (($directory (family:directory $all))
          ($root-only (cons-atom $root ()))
          ($initial (if (formation:selected (map-atom $directory (Heading $key $tags) $key) $root)
                        (family:dependencies $directory (Contextual 0 $subject) $root-only)
                        $root-only)))
     (family:collect $all $directory $initial)))
(= (family:collect $all $directory $initial)
   (let (Need $keys $rows)
       (foldl-atom (reverse (cdr-atom $all)) (Need $initial ()) $state (: $key $body)
         (let (Need $wanted $chosen) $state
            (if (formation:selected $wanted $key)
                (Need (family:dependencies $directory (Contextual 0 $body) $wanted)
                      (cons-atom $key $chosen))
                $state)))
       (if (== (size-atom $rows) (size-atom $keys)) (Selection $rows)
           (NotSelected $keys $rows))))
(= (family:selection $all $given $subject)
   (case (get-metatype $given)
      ((Symbol (family:closure $all $given $subject))
       (Expression (if (== $given ()) (Outside empty) (Selection $given)))
       ($bad (Outside names)))))

; A candidate sublibrary contains whole families, their level schemes,
; and the types and bodies of every definition reached from the question.
; A receiver can install the returned source and ask the same question.
(= (family:row-key $id)
   (case $id (((Levels $F) $F) ($name $name))))
(= (family:basis-for $all $q)
   (let* (($dir (family:directory $all))
          ($initial (family:dependencies $dir (Contextual 0 $q) ())))
     (case (family:collect $all $dir $initial)
       (((Selection $keys)
          (let* (($rows (filter-atom (cdr-atom $all) (: $id $body)
                            (formation:selected $keys (family:row-key $id))))
                 ($records (map-atom $rows $row (quote (Record $row)))))
             (Basis $keys (cons-atom Source $records))))
        ($bad $bad)))))

(= (family:local-question $q)
   (case $q
     (((type:check $x $a) True) ((type:check $x $a (Levels $i $j $k)) True)
      ((type:equal $a $x $y) True) ((type:equal $a $x $y (Levels $i $j $k)) True)
      ((type:levels $x $a) True) ($other False))))
(= (family:basis $m $request)
   (case (scope:generalize $request)
     (((Contextual 0 $q)
       (if (family:local-question $q)
          (case (module:query $m (quote (type:declarations)))
            (((Answers ($all)) (family:basis-for $all $q))
             ($bad (NotRecorded $bad))))
          NotAJudgment))
      ($open OpenQuery))))

(= (family:changed-rows $left $right)
   (let $missing (filter-atom $left $r (not (formation:selected $right $r)))
     (map-atom $missing (Record (: $key $body)) $key)))
(= (family:difference $before $after)
   (case ($before $after)
     ((((Basis $ids $a) (Basis $other $b))
       (if (== $a $b) (SameBasis $ids)
          (let* (($xs (cdr-atom $a)) ($ys (cdr-atom $b))
                 ($gone (family:changed-rows $xs $ys))
                 ($new (family:changed-rows $ys $xs)))
            (if (and (== $gone ()) (== $new ())) (Reordered $ids $other)
              (Changes (Revised (filter-atom $gone $key (formation:selected $new $key)))
                       (Added (filter-atom $new $key (not (formation:selected $gone $key))))
                       (Dropped (filter-atom $gone $key (not (formation:selected $new $key)))))))))
      ($bad (IncompleteBasis $before $after)))))

; Preserve refutations as well as successes. A residual in either
; module leaves the comparison open, even when both residuals print alike.
(= (family:decided $answer)
   (case $answer
     (((Checked $A) True) ((Equal $A) True) ((Requires $ls $claim) True)
      ((Rejected $why $q) True) ($other False))))
(= (family:revisit $origin $target $record)
   (case (scope:generalize $record)
     (((Contextual 0 (Judged $key $q $old))
       (if (family:local-question $q)
         (case (math:recheck $origin $record)
           ((Replayed
              (let $fresh (math:review $target $q)
                (case $fresh
                  (((Judged $stamp $question $answer)
                    (let $delta (family:difference (family:basis $origin $q) (family:basis $target $q))
                      (Reviewed $delta
                        (if (and (family:decided $old) (family:decided $answer))
                          (if (== $old $answer) SameAnswer ChangedAnswer) Pending)
                        $fresh)))
                   ($bad (TargetRefused $bad))))))
            ($why (SourceRefused $why))))
         NotAJudgment))
      ((Contextual 0 $bad) InvalidRecord)
      ($open OpenQuery))))

; Select a theory for a judgment and the inputs that will accompany it.
; The old judgment is bound to the larger signature. Both judgments must
; check, and the declarations used by the question must be unchanged.
(= (family:excerpt $m $record $inputs)
   (case (scope:generalize (quote (Send $record $inputs)))
     (((Contextual 0 (Send (Judged $_s $q (Checked $_T)) $_data))
       (case (module:query $m (quote (type:declarations)))
         (((Answers ($all))
           (case (family:basis-for $all (quote (Use $q $inputs)))
             (((Basis $_names $source)
               (case (family:revisit $m (module:install $source) $record)
                 (((Reviewed (SameBasis $_kept) SameAnswer $fresh)
                   (quote (Excerpt $source $fresh)))
                  ($why (Withheld $why)))))
              ($bad $bad))))
          ($bad (NotRecorded $bad)))))
      ((Contextual 0 $_) NotACheck)
      ($_ OpenQuery))))

; A catalogue contains the actual headers and constructor types. Its
; names live beside the logical question. All translation under Pi and
; Sigma stays indexed by the context, including a type parameter used
; as a field type.
(= (family:label $heads $key $site)
   (let $ids (map-atom $heads (Heading $name $tags) $name)
      (foldl-atom $heads Absent $out (Heading $name $tags)
        (if (== $name $key)
            (Class (family:find $ids $name $site))
            (if (formation:selected $tags $key)
                (Constructor (family:find $ids $name $site) (family:find $tags $key $site))
                $out)))))

(= (family:resolved $heads $site $key $parts)
   (let $args (family:fields $site (map-atom $parts $x (family:translate Encode $heads $x)))
     (case (family:label $heads $key $site)
       (((Class $i) (eqs:node $site AppliedFamily ($i $args)))
        ((Constructor $i $k) (eqs:node $site Issued ($i (eqs:node $site Build ($k $args)))))
        ($bad Unsupported)))))

(= (family:translate $way $heads $site)
   (case (scope:view $site)
     (((Bound $i) $site)
      ((Leaf $key)
        (if (or (== $key Nat) (== $key zero)) $site
            (if (== $way Encode) (family:resolved $heads $site $key ()) Unsupported)))
      ((Children $xs)
        (if (< (size-atom $xs) 2) Unsupported
          (let ($op $args) (decons-atom $xs)
            (case (scope:view $op)
              (((Leaf Sort) (case $args
                ((($level) (if (== (scope:view $level) (Leaf 0)) $site Unsupported))
                 ($bad Unsupported))))
               ((Leaf $head)
                 (if (formation:selected (quote (Pair Sigma Pi succ)) $head)
                   (eqs:node $site $head (map-atom $args $part (family:translate $way $heads $part)))
                   (if (== $way Encode)
                       (family:resolved $heads $site $head $args)
                       (case $args
                         ((($i $body)
                            (if (or (== $head AppliedFamily) (== $head Issued))
                                (family:back $heads $site $head $i $body) Unsupported))
                          ($bad Unsupported))))))
               ($bad Unsupported))))))
      ($bad Unsupported))))

(= (family:bundle $heads $kind $constructors)
   (let* (($site (eqs:root))
          ($header (family:translate Encode $heads (Contextual 0 $kind)))
          ($rows (foldl-atom (reverse (cdr-atom $constructors))
                    (eqs:symbol $site EndRows) $tail ($label $body)
                    (eqs:node $site Row ((family:translate Encode $heads (Contextual 0 $body)) $tail)))))
     (eqs:node $site FamilyRows ($header $rows))))
(= (family:catalogue $root $ds)
   (let* (($site (eqs:root))
          ($heads (reverse (family:directory $ds)))
          ($ids (map-atom $heads (Heading $name $tags) $name))
          ($rows (cdr-atom $ds)))
     (if (== (size-atom $heads) (size-atom $rows))
       (case (foldl-atom (reverse $rows) (eqs:symbol $site EndRows) $tail
               (: $key (Inductive $n $h $rs))
               (eqs:node $site Row ((family:bundle $heads $h $rs) $tail)))
         (((Contextual 0 $table) (quote (Catalogue $root $ids $heads $table)))
          ($bad (Outside declaration))))
       (Outside family))))

(= (family:at-slot $entries $k)
   (if (== $entries ()) Missing
     (case (scope:view $k)
       (((Leaf FirstRow) (Found (car-atom $entries)))
        ((Children ($op $rest))
          (if (== (scope:view $op) (Leaf AfterRow)) (family:at-slot (cdr-atom $entries) $rest) Missing))
        ($bad Missing)))))
(= (family:arguments $heads $xs)
   (case (scope:view $xs)
     (((Leaf NoFields) ())
      ((Children ($field $arg $rest))
        (if (== (scope:view $field) (Leaf Field))
           (let $tail (family:arguments $heads $rest)
             (if (== $tail Unsupported) Unsupported
                (cons-atom (family:translate Decode $heads $arg) $tail))) Unsupported))
      ($bad Unsupported))))
(= (family:invoke $heads $site $name $fields)
   (case (family:arguments $heads $fields)
     ((Unsupported Unsupported)
      (() (eqs:symbol $site $name))
      ($args (eqs:node $site $name $args)))))
(= (family:back $heads $site $op $i $body)
   (case (family:at-slot $heads $i)
     (((Found (Heading $name $tags))
        (if (== $op AppliedFamily)
            (family:invoke $heads $site $name $body)
            (case (scope:view $body)
               (((Children ($build $tag $args))
                 (if (== (scope:view $build) (Leaf Build))
                     (case (family:at-slot $tags $tag)
                       (((Found $key) (family:invoke $heads $site $key $args))
                        ($none Unsupported))) Unsupported))
                ($bad Unsupported)))))
      ($other Unsupported))))

(= (family:present $root $declarations)
   (case (family:numeric $declarations)
     (((Outside $reason)
        (case (family:catalogue $root $declarations)
          (((Outside $why) (Outside $reason))
           ($table $table))))
      ($simple $simple))))

(= (family:selected-row $root $ids $i)
   (== (Contextual 0 $i) (family:find $ids $root (eqs:root))))
(= (family:question $book $term)
   (case $book
     (((Presentation $ids $tags $defs $rows)
        (case (family:word $tags (Contextual 0 $term))
          (((Contextual 0 $word) (quote (Query $ids (realizes $defs $rows $word))))
           ($bad (Outside ground)))))
      ((Catalogue $root $ids $heads $rows)
        (case (family:translate Encode $heads (Contextual 0 $term))
          (((Contextual 0 (Issued $i $w))
            (if (family:selected-row $root $ids $i)
              (quote (Query $ids (formedBy $rows (Issued $i $w)))) (Outside family)))
           ($bad (Outside ground)))))
      ($other $other))))
(= (family:target $book $T)
   (case $book
     (((Presentation $ids $tags $defs $rows)
        (family:expected (theory:last $ids) (Contextual 0 $T)))
      ((Catalogue $root $ids $heads $rows)
        (case (family:translate Encode $heads (Contextual 0 $T))
          (((Contextual 0 (AppliedFamily $i $xs))
             (if (family:selected-row $root $ids $i) (quote (Contextual 0 (AppliedFamily $i $xs))) Unsupported))
           ($bad Unsupported))))
      ($bad Unsupported))))
(= (family:goal $book $term $T)
   (case (family:question $book $term)
     (((Query $ids $inputs)
        (case (family:target $book $T)
          (((Contextual 0 $goal)
             (let $full (foldl-atom (reverse $inputs) (cons-atom $goal ()) $tail $x (cons-atom $x $tail))
                (quote (Query $ids $full))))
           ($bad (Outside ground)))))
      ($other $other))))

; Selection is not evidence that the rows passed formation.
(= (family:from $m $given) (family:book $m $given ()))
(= (family:book $m $given $word)
   (case (module:query $m (quote (type:declarations)))
     (((Answers ($all))
       (case (family:selection $all $given $word)
         (((Selection $names)
            (let $ds (formation:project $all $names)
              (if (== (car-atom $ds) Declarations)
                  (let $name (if (== (get-metatype $given) Symbol) $given (theory:last $names))
                    (case (module:query $m (quote (type:induction $name)))
                       (((Answers ((Induction $n $decl)))
                           (if (== $n $name) (family:present $name $ds) (Outside family)))
                        ($bad (Outside family)))))
                  $ds)))
          ($bad $bad))))
      ($bad (Outside module)))))

; The compiled question contains addresses. Retain the source request
; and the native reading in its own signature alongside the article.
(= (family:compare $m $names $word $T $budget)
    (family:read $m $names $word $T $budget Explain))

(= (family:shared $m $names $word $T $budget)
    (family:read $m $names $word $T $budget (Shared Explain)))

(= (family:replay $m $names $word $T $article $budget)
    (family:read $m $names $word $T $budget (quote (Instances $article))))

(= (family:finish $m $ids $word $T $budget $q $action)
   (let* (($live (judgment:use $m $word $T))
          ($derived (theory:request Dependent $q $budget $action)))
       (quote (FamilyRead $ids (Readings $q $derived $live)))))

(= (family:read $m $names $word $T $budget $action)
   (if (not (theory:closed (quote (Request $names $word $T $action)))) (Outside open)
     (case (family:goal (family:book $m $names $word) $word $T)
        (((Query $ids $q) (family:finish $m $ids $word $T $budget $q $action))
         ($other $other)))))

(= (family:tuple $xs)
   (case $xs
     ((NoFields ())
      ((Field $x $rest) (cons-atom $x (family:tuple $rest))))))

(= (family:answer $book $output)
   (case $book
     (((Presentation $ids $tags $defs $rows)
        (let* (($fields (family:tuple $output)) ($name (theory:last $ids))
               ($type (if (== $fields ()) $name (cons-atom $name $fields))))
           (quote (Contextual 0 $type))))
      ((Catalogue $root $ids $heads $rows)
        (family:translate Decode $heads (Contextual 0 $output)))
      ($bad Unsupported))))

; Hide the result indices. Let the authored rules synthesize them,
; recover the named family application, and check it in the module.
(= (family:infer $m $names $word $budget)
   (if (not (theory:closed (quote (Request $names $word)))) (Outside open)
     (let $book (family:book $m $names $word)
       (case (family:question $book $word)
         (((Query $ids $input)
            (case (theory:propose Dependent $input $budget)
              (((Derived Dependent $full $article)
                (case (family:answer $book (theory:last $full))
                  (((Contextual 0 $T)
                    (family:finish $m $ids $word $T $budget $full (quote (Instances $article))))
                   ($bad (Outside result)))))
               ($out $out))))
          ($other $other))))))

; A display is not a new judgment. Keep the FamilyRead for replay.
(= (family:render $term)
   (case (nat:read $term)
     ((Unresolved
       (case (scope:view (Contextual 0 $term))
         (((Children ()) "()")
          ((Children $parts)
             (let* ((($head $args) (decons-atom $parts))
                    ($xs (map-atom $args $part
                       (case $part (((Contextual 0 $x) (family:render $x))
                                    ($bound (theory:render $bound)))))))
                (theory:format (theory:render $head) $xs (theory:label 0))))
          ($other (theory:display $term)))))
      ($n (format-args "{}" ($n))))))
(= (family:show $reading)
   (case $reading
     (((FamilyRead $ids
        (Readings $q (Evidence Dependent $goal $proof $sub)
          (Judged $sig (type:check $term $T) (Checked $type))))
        (format-args "{} : {}" ((family:render $term) (family:render $T))))
      ((FamilyRead $ids (Readings $q $proof (Judged $sig $req $answer)))
        (Read (Native (car-atom $answer)) (Transform (car-atom $proof))))
      ($other $other))))

; The receiver chooses the signature and the named expression to
; check. A packet is inert data, not a local typing declaration.
(= (family:packet $m $given $word $T $reading)
   (if (not (theory:closed (quote (For $given $word $T $reading)))) (Outside open)
     (case (module:query $m (quote (type:declarations)))
       (((Answers ($all))
         (case (family:selection $all $given $word)
            (((Selection $ids)
              (let $ds (formation:project $all $ids)
                (if (== (car-atom $ds) Declarations)
                    (quote (Packet (Request $ds $ids $word $T) $reading))
                    $ds)))
             ($bad $bad))))
        ($bad (Outside module))))))

(= (family:submit $service $authority $budget $packets)
    (conv:audit $service $authority
      (map-atom $packets $row
        (case $row
          (((Packet $q $r) (quote (Constructor $budget $q $r)))
           ((ForCatalogue (Packet $q $r)) (quote (Catalogue $budget $q $r)))
           ((AtPosition $i (Packet $q $r)) (quote (Occurrence $budget $i $q $r)))
           ($bad (quote (NotSubmitted $bad))))))))
