; One general transform over spaces, written in ordinary MeTTa (HE).  It is the
; operation of lib/petta/lib_transform.metta, with HE's own evaluation:
;
;   (transform SPACE SOURCES TEMPLATE)              instances go to the caller
;   (transform SPACE SOURCES TEMPLATE DESTINATION)  instances are routed at the commit
;
; SOURCES is one conjunct, a conjunction (, c1 ... cn), or () for one empty match.
;
;   p                      read a stored atom matching p (one branch per match)
;   (read [S] p)           the same, explicitly; it also matches atoms headed by a mode word
;   (take [S] p)           consume the matched occurrence
;   (absent [S] p)         no stored atom matches p
;   (unique c)             exactly one match of c (a joint match, when c's pattern is
;                          a conjunction)
;   (collect c C)          every match of c, collected as one value matched against C;
;                          a take-mode c takes every member
;   (let P E)              E is evaluated before the commit and matched against P;
;                          no result means no match
;   (all c)                from here on every match: all of them fire in this one commit
;   (once c)               from here on the first match that holds: it alone fires
;
; S names the space of a conjunct; it defaults to SPACE.
;
; Firing starts with the stored prefix before let, once or all. At each
; visit, evaluate each question once and keep its bindings and value
; together. Earlier deliveries may change the next visit's collection.
; Each answer has its own continuation. Keep store dependencies visible
; as reads, absence, unique or collect so publication can check them.
; With reads alone a transform gives the answers of match. From the first
; `all` on, every extension of the branch's kernel match fires in the branch's one
; commit, so (, (all p) (all q)) is every pair; from the first `once` on, the first
; extension that holds fires alone.  A footprint validates when each taken atom is
; stored with at least the multiplicity the firing takes, plus one more copy when the
; firing also reads that atom.  A read-mode `collect` is a condition on the store before
; the commit and keeps nothing, so a rule may take what its condition counted.  The
; commit removes the takes and then routes the instances.  Nothing runs between
; validation and the commit.  Where a `let` runs code before the commit, the firing is
; validated against the store the code left: every atom it reads is still stored, and
; every absence, unique and collection it asked answers as it did.
;
; A firing commits its takes, and the atoms it makes in a destination space, together
; or not at all.  Each write is asked of the host before the first is made: a host
; that can say what add-atom or remove-atom would refuse without writing (CeTTa, by
; __cetta_lib_transform_admit) answers that Error, which is then the firing's answer,
; and the firing changes nothing, every occurrence in its position.  A host that
; decides a write only by making it leaves the question as it is.  There, and for a
; failure no question foresees, a removal or addition that answers an Error puts
; back what the commit took and removes what it made, the restored copies after the
; atoms that stayed, and the firing answers that Error.
;
; `,` is conjunction where a query is read and a constructor where data is.  A read
; or take of a pattern headed by `,` reads or takes each part, and absent, unique and
; collect of one range over its joint matches: reads may meet one occurrence twice,
; takes need distinct occurrences, and a take never makes an atom.  Templates, let
; patterns and stored atoms are data, so a stored atom headed by `,` is reached by a
; pattern that is not (a variable, say), as `match` reaches it.
;
; TEMPLATE is instantiated by each firing; a template (, t1 ... tn) gives n
; instances per firing.  DESTINATION is a space, which receives the instances and the
; transform answers how many it routed, or a function, applied to each instance after
; the commit.  Without one, each instance is the answer, evaluated as `match`
; evaluates its template: the values the sources bound are evaluated as HE evaluates
; them in a match template.  A kernel with no match that holds fires nothing and
; answers nothing; an `all` with no extension fires with no instances.
;
; HE's `remove-atom` removes one copy of an atom, so a firing removes exactly the copies
; it takes.
;
; Parts.  Where the module part is imported (lib/part.metta), a read or take of
; (part:match P) or (part:match P A) reads parts: P matched at every part of each
; stored atom, at every path, the atom itself first, in preorder, and A with the
; address (ATOM PATH).  The match is one way: a stored variable is never bound, so a
; part that holds a variable is not met, and with A given no part of an atom that
; holds one is.  Its footprint entry is (tf:part-read S (ATOM PATH)) or
; (tf:part-take S (ATOM PATH)).  A read of a part reads its atom.  A take of a part
; replaces it where it stands by an atom the firing makes: the atoms the firing makes
; fill its takes of parts one each, in footprint order, and a firing whose numbers
; differ, or that has a destination, answers an Error.  The parts taken from equal
; atoms are parts of as few occurrences as their paths allow, each joining the first
; whose parts are all apart from it; each occurrence is one take of its atom, and is
; edited at the commit, after the takes, its write asked first as a take of the atom
; and a make of its new version.

;; ---- the operation ----------------------------------------------------------------

(: transform (-> Atom Atom Atom %Undefined%))
(: transform (-> Atom Atom Atom Atom %Undefined%))
(= (transform $space $sources $template) (tf:run $space $sources $template tf:caller))
(= (transform $space $sources $template $destination)
   (tf:run $space $sources $template $destination))

; Sources, templates and the conjuncts taken from them are syntax: HE evaluates the
; arguments of a function without a declaration, so the functions they pass through
; take them as atoms.
; The library's own data: proposals, candidates, firings, footprint entries and fired
; instances hold syntax and instances that run only once routed.
(: tf:cand (-> Atom TfData))
(: tf:inst (-> Atom Atom %Undefined%))
(: tf:locate-in (-> Atom %Undefined%))
(: tf:as-conj (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:split (-> Atom Atom %Undefined%))
(: tf:route (-> Atom Atom Atom %Undefined%))
(: tf:batch (-> Atom Atom TfData))
(: tf:firing (-> Atom Atom TfData))
(: tf:ok (-> Atom Atom Atom TfData))
(: tf:fired (-> Atom TfData))
(: tf:at (-> Atom Atom Atom TfData))
(: tf:p3 (-> Atom Atom Atom TfData))
; A list of conjuncts: HE evaluates a returned list element by element, and a `let`
; conjunct is a call.
(: tf:cs (-> Atom TfData))
(: tf:splice (-> Atom Atom %Undefined%))
(: tf:normalize (-> Atom %Undefined%))
(: tf:normal-conjunct (-> Atom %Undefined%))
(: tf:accesses (-> Atom Atom %Undefined%))
(: tf:take-guide (-> Atom Atom Atom %Undefined%))
(: tf:taken (-> Atom Atom TfData))
(: tf:entries-onto (-> Atom Atom Atom Atom Atom %Undefined%))
(: tf:each-onto (-> Atom Atom Atom Atom %Undefined%))
(: tf:takes-onto (-> Atom Atom Atom Atom %Undefined%))
(: tf:participants (-> Atom Atom %Undefined%))
(: tf:add-new (-> Atom Atom %Undefined%))
(: tf:every-copy-onto (-> Atom Atom Atom %Undefined%))
(: tf:copies-onto (-> Atom Atom Atom Atom %Undefined%))
(: tf:distinct-tuples (-> Atom Atom %Undefined%))
(: tf:fits (-> Atom Atom Atom %Undefined%))
(: tf:occurrences (-> Atom Atom %Undefined%))
(: tf:run (-> Atom Atom Atom Atom %Undefined%))
(: tf:propose (-> Atom Atom Atom %Undefined%))
(: tf:fire (-> Atom Atom Atom %Undefined%))
(: tf:fire-into (-> Atom Atom Atom Atom %Undefined%))
(: tf:has-let (-> Atom %Undefined%))
(: tf:comma (-> Atom %Undefined%))
(: tf:conjuncts (-> Atom %Undefined%))
(: tf:inner (-> Atom %Undefined%))
(: tf:mode (-> Atom %Undefined%))
(: tf:mode-word (-> Atom %Undefined%))
(: tf:locate (-> Atom Atom %Undefined%))
(: tf:parts (-> Atom %Undefined%))
(: tf:triple (-> Atom Atom Atom %Undefined%))
(: tf:append (-> Atom Atom %Undefined%))
(: tf:walk (-> Atom Atom Atom Atom Atom %Undefined%))
(: tf:finish (-> Atom Atom Atom %Undefined%))
(: tf:conjunct (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:once (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:all (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:pending (-> Atom Atom Atom TfData))
(: tf:extensions (-> Atom Atom Atom Atom %Undefined%))
(: tf:inst-let (-> Atom Atom Atom %Undefined%))
(: tf:answered (-> Atom Atom TfData))
(: tf:choice (-> Atom Atom Atom TfData))
(: tf:held (-> Atom TfData))
(: tf:answers (-> Atom %Undefined%))
(: tf:restore-call (-> Atom Atom Atom %Undefined%))
(: tf:rank-answers (-> Atom Atom Atom %Undefined%))
(: tf:propose-let (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:replay-let (-> Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:selected (-> Atom Atom Atom %Undefined%))
(: tf:answer-at (-> Atom Atom Atom %Undefined%))
(: tf:data (-> Atom Atom))
(: tf:alpha-member (-> Atom Atom %Undefined%))
(: tf:count (-> Atom Atom %Undefined%))
(: tf:distinct-ground (-> Atom %Undefined%))
(: tf:entry-valid (-> Atom Atom %Undefined%))
(: tf:firing-instances (-> Atom %Undefined%))
(: tf:footprint (-> Atom Atom %Undefined%))
(: tf:keys (-> Atom %Undefined%))
(: tf:parts-of (-> Atom %Undefined%))
(: tf:proposal (-> Atom %Undefined%))
(: tf:rev-onto (-> Atom Atom %Undefined%))
(: tf:stored (-> Atom Atom %Undefined%))
(: tf:valid (-> Atom Atom %Undefined%))
(: tf:let (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:unique (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:collect (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:absent (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:into (-> Atom Atom TfData))
(: tf:select (-> Atom Atom Atom %Undefined%))
(: tf:commit (-> Atom Atom Atom %Undefined%))
(: tf:asked (-> Atom Atom Atom Atom Atom %Undefined%))
(: tf:collected (-> Atom Atom Atom %Undefined%))
(: tf:valid-now (-> Atom Atom %Undefined%))
(: tf:entry-valid-now (-> Atom Atom %Undefined%))
(: tf:takes-of (-> Atom %Undefined%))
(: tf:copies-taken (-> Atom Atom Atom %Undefined%))
(: tf:repeat-onto (-> Atom Atom Atom %Undefined%))
(: tf:admit (-> Atom Atom Atom %Undefined%))
(: tf:admit-makes (-> Atom Atom %Undefined%))
(: tf:admit-takes (-> Atom %Undefined%))
(: tf:admit-together (-> Atom Atom Atom %Undefined%))
(: tf:taken-from (-> Atom %Undefined%))
(: __cetta_lib_transform_admit (-> Atom Atom Atom Atom))
(: tf:take-all (-> Atom Atom %Undefined%))
(: tf:add-each (-> Atom %Undefined%))
(: tf:make-all (-> Atom Atom Atom Atom %Undefined%))
(: tf:makes (-> Atom Atom %Undefined%))
(: tf:makes-of (-> Atom %Undefined%))
(: tf:make-each (-> Atom Atom Atom Atom Atom %Undefined%))
(: tf:next-make (-> Atom %Undefined%))
(: tf:unmake-each (-> Atom Atom %Undefined%))
(: tf:unmake (-> Atom Atom Atom %Undefined%))
(: tf:match (-> Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:part-pattern (-> Atom %Undefined%))
(: tf:part-operands (-> Atom %Undefined%))
(: tf:part-value (-> Atom Bool))
(: tf:addressable (-> Atom Atom Bool))
; A part listed with its path, (tf:pp PATH PART): parts are data, which superpose would
; evaluate, and a part of an equation may be a call.
(: tf:pp (-> Atom Atom TfData))
(: tf:part-access (-> Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:part-walk (-> Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:part-guided (-> Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:part-step (-> Atom Atom Atom Atom Atom Atom Atom Atom Atom %Undefined%))
(: tf:inst-part (-> Atom Atom Atom Atom %Undefined%))
(: tf:copies-valid (-> Atom Atom Atom %Undefined%))
(: tf:all-kept (-> Atom Atom %Undefined%))
(: tf:none-taken (-> Atom Atom %Undefined%))
(: tf:is-taken (-> Atom Atom Atom %Undefined%))
(: tf:edit-paths (-> Atom Atom Atom Atom %Undefined%))
(: tf:occurrences-of (-> Atom Atom %Undefined%))
(: tf:part-reads (-> Atom Atom Atom %Undefined%))
(: tf:apart (-> Atom Atom %Undefined%))
(: tf:all-apart (-> Atom Atom %Undefined%))
(: tf:edits (-> Atom Atom Atom Atom %Undefined%))
(: tf:part-takes (-> Atom %Undefined%))
(: tf:edit-groups (-> Atom Atom Atom %Undefined%))
(: tf:edit-join (-> Atom Atom Atom Atom Atom %Undefined%))
(: tf:edited (-> Atom Atom %Undefined%))
(: tf:admit-edits (-> Atom Atom %Undefined%))
(: tf:admit-each-edit (-> Atom %Undefined%))
(: tf:edit-list (-> Atom Atom %Undefined%))
(: tf:unchanged-before (-> Atom Atom Atom %Undefined%))
(: tf:edit-all (-> Atom Atom Atom %Undefined%))
(: tf:pair (-> Atom Atom %Undefined%))

; Only the stored prefix is listed at entry. The first call and all
; dependent patterns run when this prefix is visited. Each complete
; match before once/all supplies its own group of alternatives.
(: tf:prefix (-> Atom %Undefined%))
(: tf:groups (-> Atom Atom Atom Atom %Undefined%))
(: tf:choices (-> Atom TfData))
(= (tf:prefix $cs)
   (if (tf:nil $cs) (tf:cs ())
     (let ($c $rest) (decons-atom $cs)
       (let $mode (tf:mode $c)
         (if (if (== $mode tf:m-let) True (if (== $mode tf:m-once) True (== $mode tf:m-all)))
             (tf:cs ())
             (let (tf:cs $more) (tf:prefix $rest)
               (let $parts (cons-atom $c $more) (tf:cs $parts))))))))

(= (tf:groups $space $cs $fp $template)
   (if (if (tf:nil $cs) True
         (let ($first $_rest) (decons-atom $cs)
           (let $mode (tf:mode $first)
             (if (== $mode tf:m-once) True (== $mode tf:m-all)))))
       (let $rows (collapse (tf:walk $space $cs $fp $template tf:kernel))
         (tf:choices $rows))
       (let ($c $rest) (decons-atom $cs)
         (tf:conjunct $space $c $rest $fp $template tf:branches))))

(= (tf:run $space $sources $template $destination)
   (let (tf:cs $raw) (tf:conjuncts $sources)
    (let (tf:cs $conjuncts) (tf:normalize $raw)
     (let (tf:cs $prefix) (tf:prefix $conjuncts)
     (let $matches (tf:propose $space $prefix $template)
       (let (tf:cand $guide) (superpose $matches)
         (let (tf:cs $kc) (tf:inst $conjuncts $guide)
           (let $comma (tf:comma $template)
             (let $into (if (tf:is-space $destination) (tf:into $comma $destination) tf:caller)
               (let $groups (collapse (tf:walk $space $kc () $template tf:branches))
                 (let $group (superpose $groups)
                   (if-error $group $group
                     (let (tf:choices $rows) $group
                       (let $ok (tf:first-ok $rows)
                         (let $fired (tf:commit $ok $into $template)
                           (case $fired
                             (((tf:fired $instances) (tf:route $comma $instances $destination))
                              ($other $other))))))))))))))))))

; The explicit proposal operation lists the matches for its input, each
; as (tf:cand GUIDE). A guide records the matched atoms and the chosen
; let answers in conjunct order. Each becomes one branch.
(= (tf:propose $space $conjuncts $template)
   (collapse (tf:walk $space $conjuncts () $template tf:propose)))

; A proposal: its kernel footprint in conjunct order.
(= (tf:proposal $fp) (let $guide (tf:rev-onto $fp ()) (tf:cand $guide)))

; A branch's sources: the original conjuncts, each kernel read or take of a pattern
; P whose proposal matched the atom A becoming that access of A with (tf:as P A), and
; a kernel unique followed by (tf:as P A).  So the branch fires the match it stands
; for if those atoms are still there, and its other conditions are evaluated when it
; fires, each with its own variables free. A guided let has one extra
; field, its choice. The original expression is evaluated again.
(= (tf:inst $cs $guide)
   (if (tf:nil $cs) (tf:cs ())
     (let ($c $rest) (decons-atom $cs)
       (let $mode (tf:mode $c)
         (if (if (== $mode tf:m-all) True (== $mode tf:m-once)) (tf:cs $cs)
           (if (== $mode tf:m-let) (if (tf:nil $guide) (tf:cs $cs) (tf:inst-let $c $rest $guide))
           (if (if (== $mode tf:m-absent) True (== $mode tf:m-collect))
               (let (tf:cs $more) (tf:inst $rest $guide)
                 (let $cs2 (cons-atom $c $more) (tf:cs $cs2)))
               (let (tf:at $_m $_s $p) (tf:locate-in $c)
                 (if (if (== $mode tf:m-unique) False (tf:part-pattern $p))
                     (tf:inst-part $c $p $rest $guide)
                 (if (if (== $mode tf:m-unique) (tf:comma $p) False)
                     ; a unique joint match: one guide entry per part, bound as the tuple
                     (let $n (- (size-atom $p) 1)
                       (let (tf:taken $atoms $guide2) (tf:take-guide $n $guide ())
                         (let $tuple (cons-atom , $atoms)
                           (let $as (tf:triple tf:as $p $tuple)
                             (let (tf:cs $more) (tf:inst $rest $guide2)
                               (let $tail (cons-atom $as $more)
                                 (let $cs2 (cons-atom $c $tail) (tf:cs $cs2))))))))
                     (let ($e $guide2) (decons-atom $guide)
                       (let (tf:p3 $use $s $a) (tf:parts $e)
                         (let $as (tf:triple tf:as $p $a)
                           (let (tf:cs $more) (tf:inst $rest $guide2)
                             (let $tail (cons-atom $as $more)
                               (if (== $mode tf:m-unique)
                                   (let $cs2 (cons-atom $c $tail) (tf:cs $cs2))
                                   (let $access (tf:triple $use $s $a)
                                     (let $cs2 (cons-atom $access $tail) (tf:cs $cs2)))))))))))))))))))

(= (tf:inst-let $c $rest $guide)
   (let ($entry $more) (decons-atom $guide)
     (let ($head $fields) (decons-atom $c)
       (let $selected (cons-atom $entry $fields)
         (let $again (cons-atom $head $selected)
           (let (tf:cs $tail) (tf:inst $rest $more)
             (let $cs (cons-atom $again $tail) (tf:cs $cs))))))))

; A branch's read or take of a part: the stored atom and the path its proposal
; met, (MODE S (tf:part-at ATOM PATH (part:match P [A]))), matched again there.
(= (tf:inst-part $c $p $rest $guide)
   (let ($e $guide2) (decons-atom $guide)
     (let (tf:p3 $use $s $at) (tf:parts $e)
       (let ($w $path) $at
         (let $word (if (== $use tf:part-take) take read)
           (let $t1 (cons-atom $p ())
             (let $t2 (cons-atom $path $t1)
               (let $t3 (cons-atom $w $t2)
                 (let $guided (cons-atom tf:part-at $t3)
                   (let $access (tf:triple $word $s $guided)
                     (let (tf:cs $more) (tf:inst $rest $guide2)
                       (let $cs2 (cons-atom $access $more) (tf:cs $cs2)))))))))))))

; The atoms of the next N guide entries, and the guide after them.
(= (tf:take-guide $n $guide $acc)
   (if (== $n 0)
       (let $atoms (tf:rev-onto $acc ()) (tf:taken $atoms $guide))
       (let ($e $more) (decons-atom $guide)
         (let (tf:p3 $_use $_s $a) (tf:parts $e)
           (let $acc2 (cons-atom $a $acc) (tf:take-guide (- $n 1) $more $acc2))))))

; The pattern of a read, take or unique conjunct, without resolving its space.
(= (tf:locate-in $c)
   (let $tag (tf:mode $c)
     (if (== $tag tf:plain) (tf:at read none $c)
       (let ($_m $args) (decons-atom $c)
         (if (== $tag tf:m-unique)
             (let ($inner $_none) (decons-atom $args) (tf:locate-in $inner))
             (let $mode (tf:access $tag)
               (if (== (size-atom $c) 3)
                   (let ($_s $rest) (decons-atom $args)
                     (let ($p $_none) (decons-atom $rest) (tf:at $mode none $p)))
                   (let ($p $_none) (decons-atom $args) (tf:at $mode none $p)))))))))

; One firing: commit the first candidate whose footprint validates and answer
; (tf:fired INSTANCES), one instance per firing, in firing order; nothing when none
; validates; the Error a refused take answers, with nothing taken.
(= (tf:fire $space $conjuncts $template)
   (let $ok (tf:select $space $conjuncts $template)
     (tf:commit $ok tf:caller $template)))

; The same firing into a destination space: its instances are added in the commit
; and the answer is how many, or the Error of a refused take or addition, with
; nothing taken and nothing added.
(= (tf:fire-into $space $conjuncts $template $destination)
   (let $comma (tf:comma $template)
     (let $ok (tf:select $space $conjuncts $template)
       (let $into (tf:into $comma $destination) (tf:commit $ok $into $template)))))

; (tf:ok DISTINCT FOOTPRINT FIRINGS) of the candidate the firing commits.  Without a
; `let`, nothing runs between the walk and the commit, and the first candidate that
; validates is taken as the walk finds it.  With one, every candidate is proposed
; first, its code running, and the first that validates against the store the code
; left is committed.
(= (tf:select $space $conjuncts $template)
   (if (tf:has-let $conjuncts)
       (let $candidates (collapse (tf:walk $space $conjuncts () $template tf:kernel))
         (tf:first-ok $candidates))
       (tf:first (collapse (tf:try (tf:walk $space $conjuncts () $template tf:kernel))))))

(= (tf:has-let $cs)
   (if (tf:nil $cs) False
     (let ($c $more) (decons-atom $cs)
       (let $mode (tf:mode $c)
         (if (== $mode tf:m-let) True
           (if (if (== $mode tf:m-all) True (== $mode tf:m-once))
               (let (tf:cs $inner) (tf:inner $c)
                 (if (tf:has-let $inner) True (tf:has-let $more)))
               (tf:has-let $more)))))))

;; ---- helpers -----------------------------------------------------------------------

; Returning a list directly evaluates its elements in HE. Return syntax
; through an Atom result until the route explicitly evaluates an instance.
(= (tf:data $x) $x)

(: tf:nil (-> Atom Bool))
(= (tf:nil $x) (=alpha $x ()))

; A ground term is unchanged by freshening all variables. Hold both
; copies during identity comparison. In particular inspecting a source
; containing an Error must neither run it nor report the Error.
(: tf:ground (-> Atom Bool))
(= (tf:ground $term)
   (let $other (sealed () (tf:held $term)) (== (tf:held $term) $other)))

; The first result, or none.
(= (tf:first $results)
   (if (tf:nil $results) (empty) (let ($first $_more) (decons-atom $results) $first)))

(= (tf:alpha-member $x $xs)
   (if (tf:nil $xs) False
     (let ($y $more) (decons-atom $xs)
       (if (=alpha $x $y) True (tf:alpha-member $x $more)))))

; A destination that is a space; a function destination is a symbol.
(= (tf:is-space $d) (== (get-metatype $d) Grounded))

;; ---- conjuncts --------------------------------------------------------------------

; ',' is conjunction where a query is read and a constructor where data is.  Reading
; the sources splices a conjunction nested in the conjunction, and a read or take of
; a pattern headed by ',' (an access of each part, in the conjunct's space), into the
; conjunction they sit in; all and once bodies are read the same way.  absent,
; unique and collect read a pattern headed by ',' as a query over its joint matches.
; Templates, let patterns and values, and the atoms a branch accesses exactly are data.
(= (tf:normalize $cs)
   (if (tf:nil $cs) (tf:cs ())
     (let ($c $more) (decons-atom $cs)
       (let (tf:cs $head) (tf:normal-conjunct $c)
         (let (tf:cs $tail) (tf:normalize $more)
           (tf:splice $head $tail))))))

(= (tf:normal-conjunct $c)
   (if (tf:comma $c)
       (let ($_comma $parts) (decons-atom $c) (tf:normalize $parts))
       (let $mode (tf:mode $c)
         (if (if (== $mode tf:m-read) True (== $mode tf:m-take))
             (let (tf:at $_m $_s $p) (tf:locate-in $c)
               (if (tf:comma $p)
                   (let ($_comma $parts) (decons-atom $p)
                     (let (tf:cs $accesses) (tf:accesses $c $parts) (tf:normalize $accesses)))
                   (let $one (cons-atom $c ()) (tf:cs $one))))
             (if (if (== $mode tf:m-all) True (== $mode tf:m-once))
                 (let (tf:cs $inner) (tf:inner $c)
                   (let (tf:cs $body) (tf:normalize $inner)
                     (let ($word $_args) (decons-atom $c)
                       (let $wrapped (if (tf:nil $body) () (cons-atom , $body))
                         (let $t1 (cons-atom $wrapped ())
                           (let $again (cons-atom $word $t1)
                             (let $one (cons-atom $again ()) (tf:cs $one))))))))
                 (let $one (cons-atom $c ()) (tf:cs $one)))))))

; The conjunct's access of each part: (read p1) ..., or (read S p1) ...
(= (tf:accesses $c $parts)
   (if (tf:nil $parts) (tf:cs ())
     (let ($p $more) (decons-atom $parts)
       (let ($word $args) (decons-atom $c)
         (let $one (if (== (size-atom $c) 3)
                       (let ($sp $_rest) (decons-atom $args) (tf:triple $word $sp $p))
                       (let $t (cons-atom $p ()) (cons-atom $word $t)))
           (let (tf:cs $tail) (tf:accesses $c $more)
             (let $all (cons-atom $one $tail) (tf:cs $all))))))))

(= (tf:comma $x)
   (if (== (get-metatype $x) Expression)
       (if (tf:nil $x) False (let ($head $_args) (decons-atom $x) (=alpha $head ,)))
       False))

(= (tf:conjuncts $sources)
   (if (tf:nil $sources) (tf:cs ())
     (if (tf:comma $sources)
         (let ($_comma $cs) (decons-atom $sources) (tf:cs $cs))
         (let $cs (cons-atom $sources ()) (tf:cs $cs)))))

; Two conjunct lists joined.
(= (tf:splice $xs $ys)
   (if (tf:nil $xs) (tf:cs $ys)
     (let ($x $more) (decons-atom $xs)
       (let (tf:cs $tail) (tf:splice $more $ys)
         (let $cs (cons-atom $x $tail) (tf:cs $cs))))))

; The conjuncts of an (all c) or (once c).
(= (tf:inner $c)
   (let ($_mode $args) (decons-atom $c)
     (let ($inner $_none) (decons-atom $args) (tf:conjuncts $inner))))

(= (tf:mode $c)
   (if (== (get-metatype $c) Expression)
       (if (tf:nil $c) tf:plain
         (let ($head $_args) (decons-atom $c)
           (if (== (get-metatype $head) Variable) tf:plain
             (tf:mode-word $head))))
       tf:plain))

; The mode words, by pattern, as the library's own tags: `unique` and `let` are
; operations, which HE's typed comparison refuses to compare with a symbol.
(= (tf:mode-word $head)
   (case $head
     ((read tf:m-read) (take tf:m-take) (absent tf:m-absent) (unique tf:m-unique)
      (collect tf:m-collect) (all tf:m-all) (once tf:m-once) (let tf:m-let)
      (tf:as tf:m-as)
      ($_other tf:plain))))

; The use of a matched atom in a footprint entry: read or take.
(= (tf:access $tag) (if (== $tag tf:m-take) take read))

(= (tf:locate $space $c)
   (let $tag (tf:mode $c)
     (if (== $tag tf:plain) (tf:at read $space $c)
       (let $mode (tf:access $tag)
         (if (== (size-atom $c) 3)
             (let (tf:p3 $_m $s $p) (tf:parts $c) (tf:at $mode $s $p))
             (let ($_m $args) (decons-atom $c)
               (let ($p $_none) (decons-atom $args) (tf:at $mode $space $p))))))))

; A three-part conjunct's parts, as data: the bare triple of a `let` conjunct would
; be a call.
(= (tf:parts $c)
   (let ($head $args) (decons-atom $c)
     (let ($a $more) (decons-atom $args)
       (let ($b $_none) (decons-atom $more) (tf:p3 $head $a $b)))))

(= (tf:triple $a $b $c)
   (let $t1 (cons-atom $c ())
     (let $t2 (cons-atom $b $t1) (cons-atom $a $t2))))

(= (tf:append $xs $ys)
   (if (tf:nil $xs) (tf:data $ys)
     (let ($x $more) (decons-atom $xs)
       (let $tail (tf:append $more $ys) (cons-atom $x $tail)))))

; $xs reversed onto $acc.
(= (tf:rev-onto $xs $acc)
   (if (tf:nil $xs) (tf:data $acc)
     (let ($x $more) (decons-atom $xs)
       (let $acc2 (cons-atom $x $acc) (tf:rev-onto $more $acc2)))))

;; ---- proposing firings ------------------------------------------------------------
; Footprints are kept newest first while a firing is proposed.  The kernel phase yields
; candidates (tf:batch KERNEL-FOOTPRINT FIRINGS) and an extension yields firings
; (tf:firing FOOTPRINT INSTANCE).

(= (tf:walk $space $cs $fp $template $phase)
   (if (== $phase tf:branches)
       (tf:groups $space $cs $fp $template)
     (if (tf:nil $cs)
         (tf:finish $fp $template $phase)
         (if (== $phase tf:extension)
             (tf:pending $cs $fp $template)
             (let ($c $rest) (decons-atom $cs)
               (tf:conjunct $space $c $rest $fp $template $phase))))))

(= (tf:finish $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (if (== $phase tf:kernel)
         (let $firing (tf:firing () $template)
           (let $firings (cons-atom $firing ()) (tf:batch $fp $firings)))
         (tf:firing $fp $template))))

(= (tf:conjunct $space $c $rest $fp $template $phase)
   (let $mode (tf:mode $c)
     (case $mode
       ((tf:m-as (tf:as-conj $space $c $rest $fp $template $phase))
        (tf:m-all (tf:all $space $c $rest $fp $template $phase))
        (tf:m-once (tf:once $space $c $rest $fp $template $phase))
        (tf:m-let (tf:let $space $c $rest $fp $template $phase))
        (tf:m-unique (tf:unique $space $c $rest $fp $template $phase))
        (tf:m-collect (tf:collect $space $c $rest $fp $template $phase))
        (tf:m-absent (tf:absent $space $c $rest $fp $template $phase))
        ($_other (tf:match $space $c $rest $fp $template $phase))))))

; `once` scopes to the right like `all`: the matches before it are branches, and
; within a branch its inner conjuncts and everything after it are plain conjuncts of
; the branch's one firing, which commits the first candidate that validates.
(= (tf:once $space $c $rest $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (let (tf:cs $inner) (tf:inner $c)
       (let (tf:cs $cs) (tf:splice $inner $rest)
         (tf:walk $space $cs $fp $template $phase)))))

(= (tf:all $space $c $rest $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (let (tf:cs $inner) (tf:inner $c)
       (let (tf:cs $cs) (tf:splice $inner $rest)
         (if (== $phase tf:kernel)
             (let $start (tf:walk $space $cs () $template tf:extension)
               (let $todo (cons-atom $start ())
                 (tf:extensions $space $fp $todo ())))
             (tf:walk $space $cs $fp $template $phase))))))

; All extensions share one commit. Keep a depth-first list of suspended
; walks. Only alternatives of the current conjunct compete under HE's
; ordinary error filter. The first failed extension aborts the batch
; before any later extension can run code.
(= (tf:extensions $space $kernel $todo $done)
   (if (tf:nil $todo)
       (let $firings (tf:rev-onto $done ()) (tf:batch $kernel $firings))
       (let ($job $more) (decons-atom $todo)
         (case $job
           (((tf:firing $_fp $_instance)
             (let $ready (cons-atom $job $done)
               (tf:extensions $space $kernel $more $ready)))
            ((tf:pending $cs $fp $template)
             (let ($c $rest) (decons-atom $cs)
               (let $rows (collapse (tf:conjunct $space $c $rest $fp $template tf:extension))
                 (let $next (tf:append $rows $more)
                   (tf:extensions $space $kernel $next $done)))))
            ($bad $bad))))))

; (tf:as P A): the branch's pattern P is the atom A its proposal matched.
(= (tf:as-conj $space $c $rest $fp $template $phase)
   (let (tf:p3 $_as $p $a) (tf:parts $c)
     (unify $p $a (tf:walk $space $rest $fp $template $phase) (empty))))

(= (tf:let $space $c $rest $fp $template $phase)
   (if (== (size-atom $c) 4)
       (let ($_head $fields) (decons-atom $c)
         (let (tf:p3 $choice $pattern $expression) (tf:parts $fields)
           (tf:replay-let $space $choice $pattern $expression $rest $fp $template $phase)))
       (let (tf:p3 $_l $pattern $expression) (tf:parts $c)
         (if (== $phase tf:propose)
             (tf:propose-let $space $pattern $expression $rest $fp $template)
             (let $value $expression
               (if-error $value $value
                 (unify $pattern $value (tf:walk $space $rest $fp $template $phase) (empty))))))))

; Evaluate in the caller's context. Naming &self inside this imported
; library would hide the caller's equations. A written Error follows
; the same path as a computed Error. Seal value and call together, so
; their sharing survives renaming and later pattern constraints.
(= (tf:answers $expression)
   (collapse (let $value $expression
               (if-error $value $value (sealed () (tf:answered $value $expression))))))

; Restore the substitution made by a call. A closed operand is already
; data. Matching two Spaces would instead enumerate their contents,
; changing the multiplicity of the answer even for the same Space.
(= (tf:restore-call $call $instance $then)
   (if (tf:ground $call)
       (if (=alpha $call $instance) $then (empty))
       (if (== (get-metatype $call) Variable)
           (unify $call $instance $then (empty))
           (let ($x $xs) (decons-atom $call)
             (let ($y $ys) (decons-atom $instance)
               (tf:restore-call $x $y (tf:restore-call $xs $ys $then)))))))

; Assign ranks before matching the let pattern. Only earlier variants
; of the same joint answer count, separately for each invocation.
(= (tf:rank-answers $kind $answers $seen)
   (if (tf:nil $answers) ()
     (let ($answer $more) (decons-atom $answers)
       (let $rank (tf:occurrences $answer $seen)
         (let $entry (tf:choice $kind $rank $answer)
           (let $prior (cons-atom $answer $seen)
             (let $next (tf:rank-answers $kind $more $prior) (cons-atom $entry $next))))))))

; HE evaluates the source before visiting the continuations. If no
; ordinary result survived, propagate its errors in their original order.
; Match a fresh copy so the selected packet stays as it was at the call.
(= (tf:propose-let $space $pattern $expression $rest $fp $template)
   (let $answers (tf:answers $expression)
     (if (tf:nil $answers) (empty)
       (let ($first $_tail) (decons-atom $answers)
         (if-error $first (superpose $answers)
           (let $kind (if (tf:ground $expression)
                          (if (== (size-atom $answers) 1) tf:single tf:several) tf:fixed)
             (let $ranked (tf:rank-answers $kind $answers ())
               (let $entry (superpose $ranked)
                 (let (tf:choice $_kind $_rank $selection) $entry
                   (let $own (sealed () $selection)
                     (let (tf:answered $value $instance) $own
                       (tf:restore-call $expression $instance
                         (unify $pattern $value
                           (let $fp2 (cons-atom $entry $fp)
                             (tf:walk $space $rest $fp2 $template tf:propose))
                           (empty))))))))))))))

(= (tf:replay-let $space $choice $pattern $expression $rest $fp $template $phase)
   (let $answers (tf:answers $expression)
     (if (tf:nil $answers) (empty)
       (let ($first $_tail) (decons-atom $answers)
         (if-error $first (superpose $answers)
           (let (tf:answered $value $instance) (tf:selected $choice $expression $answers)
             (tf:restore-call $expression $instance
               (unify $pattern $value (tf:walk $space $rest $fp $template $phase) (empty)))))))))

; A new closed input may change the result of a function, for example
; the size of a shrinking collection. This requires a singleton at
; both calls. For choices, retain the result and its original rank.
(= (tf:selected (tf:choice $kind $rank $old) $source $answers)
   (let (tf:answered $first $input) $old
     (if (if (== $kind tf:fixed) False
           (if (=alpha $input $source) False (tf:ground $source)))
         (if (if (== $kind tf:single) (== (size-atom $answers) 1) False)
             (tf:first $answers)
             (let $wanted (tf:answered $first $source)
               (tf:answer-at $rank $wanted $answers)))
         (tf:answer-at $rank $old $answers))))

(= (tf:answer-at $rank $wanted $answers)
   (if (tf:nil $answers) (empty)
     (let ($one $rest) (decons-atom $answers)
       (if (=alpha $one $wanted)
           (if (== $rank 0) $one
               (let $next (- $rank 1) (tf:answer-at $next $wanted $rest)))
           (tf:answer-at $rank $wanted $rest)))))

(= (tf:unique $space $c $rest $fp $template $phase)
   (let ($_u $args) (decons-atom $c)
     (let ($inner $_none) (decons-atom $args)
       (let (tf:at $mode $s $p) (tf:locate $space $inner)
         (let $joint (tf:comma $p)
           (let $found (collapse (match $s $p $p))
             (if (== (size-atom $found) 1)
                 (let $asked (tf:asked tf:asked-unique $s $p $phase $fp)
                   (let ($one $_none) (decons-atom $found)
                     (let $p $one
                       (let $fp2 (tf:entries-onto $mode $s $one $joint $asked)
                         (tf:walk $space $rest $fp2 $template $phase)))))
                 (empty))))))))

; The footprint FP, with the condition KIND (tf:asked-absent, tf:asked-unique,
; tf:asked-collect) asked of S as A, for a firing validated later than its walk
; (tf:valid-now): A with variables of its own, which nothing the walk binds after it
; reaches.  A proposal keeps no condition.
(= (tf:asked $kind $s $a $phase $fp)
   (if (== $phase tf:propose) $fp
     (let $own (sealed () $a)
       (let $entry (tf:triple $kind $s $own) (cons-atom $entry $fp)))))

; The matches a collect of P in S collects: a take-mode joint one keeps the tuples
; whose take positions are distinct occurrences.
(= (tf:collected $s $p $mode)
   (let $all (collapse (match $s $p $p))
     (if (if (== $mode take) (tf:comma $p) False) (tf:distinct-tuples $s $all) $all)))

; A match of a pattern headed by ',' is a joint match: its footprint is each atom of
; the tuple, pushed in order onto the (newest-first) footprint.
(= (tf:entries-onto $mode $s $match $joint $fp)
   (if $joint
       (let ($_comma $atoms) (decons-atom $match) (tf:each-onto $mode $s $atoms $fp))
       (let $entry (tf:triple $mode $s $match) (cons-atom $entry $fp))))

(= (tf:each-onto $mode $s $atoms $fp)
   (if (tf:nil $atoms) $fp
     (let ($a $more) (decons-atom $atoms)
       (let $entry (tf:triple $mode $s $a)
         (let $fp2 (cons-atom $entry $fp) (tf:each-onto $mode $s $more $fp2))))))

(= (tf:collect $space $c $rest $fp $template $phase)
   (let (tf:p3 $_a $inner $collection) (tf:parts $c)
     (let (tf:at $mode $s $p) (tf:locate $space $inner)
       (let $joint (tf:comma $p)
         (let $found (tf:collected $s $p $mode)
           (let $question (tf:p3 $p $mode $found)
             (let $asked (tf:asked tf:asked-collect $s $question $phase $fp)
               (let $collection $found
                 (let $fp2 (if (if (== $mode take) (not (== $phase tf:propose)) False)
                               (tf:takes-onto $s $found $joint $asked) $asked)
                   (tf:walk $space $rest $fp2 $template $phase))))))))))

; A take-mode collect's footprint: for one pattern, each matched occurrence; over a
; conjunction, the occurrences that take part in some joint match, each taken once,
; that is every stored copy of each participating atom.
(= (tf:takes-onto $s $matches $joint $fp)
   (if $joint
       (let $atoms (tf:participants $matches ()) (tf:every-copy-onto $s $atoms $fp))
       (if (tf:nil $matches) $fp
         (let ($a $more) (decons-atom $matches)
           (let $entry (tf:triple take $s $a)
             (let $fp2 (cons-atom $entry $fp) (tf:takes-onto $s $more $joint $fp2)))))))

; The distinct atoms of the tuples, in order of first appearance.
(= (tf:participants $tuples $seen)
   (if (tf:nil $tuples) (tf:rev-onto $seen ())
     (let ($t $more) (decons-atom $tuples)
       (let ($_comma $atoms) (decons-atom $t)
         (let $seen2 (tf:add-new $atoms $seen) (tf:participants $more $seen2))))))

(= (tf:add-new $atoms $seen)
   (if (tf:nil $atoms) $seen
     (let ($a $more) (decons-atom $atoms)
       (let $seen2 (if (tf:alpha-member $a $seen) $seen (cons-atom $a $seen))
         (tf:add-new $more $seen2)))))

(= (tf:every-copy-onto $s $atoms $fp)
   (if (tf:nil $atoms) $fp
     (let ($a $more) (decons-atom $atoms)
       (let $n (tf:stored $s $a)
         (let $fp2 (tf:copies-onto $s $a $n $fp) (tf:every-copy-onto $s $more $fp2))))))

(= (tf:copies-onto $s $a $n $fp)
   (if (<= $n 0) $fp
     (let $entry (tf:triple take $s $a)
       (let $fp2 (cons-atom $entry $fp) (tf:copies-onto $s $a (- $n 1) $fp2)))))

; The joint matches whose take positions are distinct occurrences: no atom more
; often in the tuple than it is stored.
(= (tf:distinct-tuples $s $tuples)
   (if (tf:nil $tuples) ()
     (let ($t $more) (decons-atom $tuples)
       (let $tail (tf:distinct-tuples $s $more)
         (let ($_comma $atoms) (decons-atom $t)
           (if (tf:fits $s $atoms $atoms) (cons-atom $t $tail) $tail))))))

(= (tf:fits $s $atoms $all)
   (if (tf:nil $atoms) True
     (let ($a $more) (decons-atom $atoms)
       (if (<= (tf:occurrences $a $all) (tf:stored $s $a)) (tf:fits $s $more $all) False))))

(= (tf:occurrences $a $xs)
   (if (tf:nil $xs) 0
     (let ($x $more) (decons-atom $xs)
       (let $n (tf:occurrences $a $more) (if (=alpha $x $a) (+ $n 1) $n)))))

(= (tf:absent $space $c $rest $fp $template $phase)
   (let (tf:at $_m $s $p) (tf:locate $space $c)
     (let $found (collapse (match $s $p found))
       (if (tf:nil $found)
           (let $asked (tf:asked tf:asked-absent $s $p $phase $fp)
             (tf:walk $space $rest $asked $template $phase))
           (empty)))))

; Read sources hold no pattern headed by ',' here, so one is an atom a branch
; accesses exactly, which is data: matched as ($h a1 ... an) with $h then ','.
(= (tf:match $space $c $rest $fp $template $phase)
   (let (tf:at $mode $s $p) (tf:locate $space $c)
     (if (tf:part-pattern $p)
         (tf:part-access $space $mode $s $p $rest $fp $template $phase)
     ; The entry guide already counts duplicate rows. A guided
     ; access checks presence once before running its continuation.
     (if (if (tf:nil $rest) False
           (let ($next $_tail) (decons-atom $rest)
             (let $tag (tf:mode $next) (== $tag tf:m-as))))
         (if (> (tf:stored $s $p) 0)
             (let $entry (tf:triple $mode $s $p)
               (let $fp2 (cons-atom $entry $fp)
                 (tf:walk $space $rest $fp2 $template $phase)))
             (empty))
     (if (tf:comma $p)
         (let ($_comma $args) (decons-atom $p)
           (let $q (cons-atom $h $args)
             (match $s $q
               (if (=alpha $h ,)
                   (let $entry (tf:triple $mode $s $p)
                     (let $fp2 (cons-atom $entry $fp)
                       (tf:walk $space $rest $fp2 $template $phase)))
                   (empty)))))
         (match $s $p
           (let $entry (tf:triple $mode $s $p)
             (let $fp2 (cons-atom $entry $fp)
               (tf:walk $space $rest $fp2 $template $phase)))))))))

;; ---- parts ------------------------------------------------------------------------

; A pattern of parts: (part:match P) or (part:match P A) where the module part is
; imported, or a branch's (tf:part-at ATOM PATH M).
(= (tf:part-pattern $p)
   (if (== (get-metatype $p) Expression)
       (if (tf:nil $p) False
         (let ($head $_args) (decons-atom $p)
           (if (=alpha $head part:match)
               (if (if (== (size-atom $p) 2) True (== (size-atom $p) 3))
                   (== (__cetta_lib_part on) True)
                   False)
               (=alpha $head tf:part-at))))
       False))

; (tf:p3 P A ADDRESSED) of (part:match P [A]): A, where it is not given, a variable of
; its own, and whether it is given.
(= (tf:part-operands $m)
   (let ($_h $args) (decons-atom $m)
     (let ($p $rest) (decons-atom $args)
       (if (tf:nil $rest)
           (tf:p3 $p $_address False)
           (let ($a $_none) (decons-atom $rest) (tf:p3 $p $a True))))))

; Whether a part holds no variable, asked of the host: a walk of the part here would
; take a subterm headed by Error for an error.
(= (tf:part-value $x) (__cetta_lib_part ground $x))

; Where A is given, the address binds the stored atom, which then holds no variable.
(= (tf:addressable $addressed $w) (if $addressed (tf:part-value $w) True))

(= (tf:part-access $space $mode $s $p $rest $fp $template $phase)
   (let ($head $_args) (decons-atom $p)
     (if (=alpha $head tf:part-at)
         (tf:part-guided $space $mode $s $p $rest $fp $template $phase)
         (tf:part-walk $space $mode $s $p $rest $fp $template $phase))))

; Each part of each stored atom of S: P matched against the part, A against its
; address, one way: a part that holds a variable is not met (matching it would bind
; the variable), its own parts that hold none are, and with A given no part of an
; atom that holds one is.
(= (tf:part-walk $space $mode $s $m $rest $fp $template $phase)
   (let (tf:p3 $p $a $addressed) (tf:part-operands $m)
     (match $s $w
       (if (tf:addressable $addressed $w)
           (let $parts (__cetta_lib_part parts $w tf:pp)
             (let (tf:pp $path $part) (superpose $parts)
               (if (tf:part-value $part)
                   (unify $p $part
                     (unify $a ($w $path)
                       (tf:part-step $space $mode $s $w $path $rest $fp $template $phase)
                       (empty))
                     (empty))
                   (empty))))
           (empty)))))

; The part its proposal met, in each stored atom that is that atom: alpha-equal to it,
; never one the atom would narrow by binding a variable it holds.
(= (tf:part-guided $space $mode $s $g $rest $fp $template $phase)
   (let ($_h $args) (decons-atom $g)
     (let ($w0 $args2) (decons-atom $args)
       (let ($path $args3) (decons-atom $args2)
         (let ($m $_none) (decons-atom $args3)
           (let (tf:p3 $p $a $addressed) (tf:part-operands $m)
             (match $s $w
               (if (if (=alpha $w $w0) (tf:addressable $addressed $w0) False)
                   (let $part (__cetta_lib_part at $w0 $path)
                     (if (tf:part-value $part)
                         (unify $p $part
                           (unify $a ($w0 $path)
                             (tf:part-step $space $mode $s $w0 $path $rest $fp $template $phase)
                             (empty))
                           (empty))
                         (empty)))
                   (empty)))))))))

(= (tf:part-step $space $mode $s $w $path $rest $fp $template $phase)
   (let $use (if (== $mode take) tf:part-take tf:part-read)
     (let $at (tf:pair $w $path)
       (let $entry (tf:triple $use $s $at)
         (let $fp2 (cons-atom $entry $fp)
           (tf:walk $space $rest $fp2 $template $phase))))))

(= (tf:pair $a $b)
   (let $t (cons-atom $b ()) (cons-atom $a $t)))

;; ---- validation -------------------------------------------------------------------
; The footprint of a candidate is its kernel's, then each firing's in firing order.

(= (tf:footprint $firings $acc)
   (if (tf:nil $firings) (tf:rev-onto $acc ())
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $fp $_i) $firing
         (let $acc2 (tf:append $fp $acc) (tf:footprint $more $acc2))))))

; (tf:ok DISTINCT FOOTPRINT FIRINGS) when the candidate's footprint validates.
(= (tf:try $candidate)
   (let (tf:batch $kernel $firings) $candidate
     (let $fp (tf:footprint $firings $kernel)
       (if (tf:distinct-ground $fp)
           (tf:ok True $fp $firings)
           (if (tf:all-kept $firings $fp)
               (if (tf:valid $fp $fp) (tf:ok False $fp $firings) (empty))
               (empty))))))

; A candidate validated against the store as it is now, code having run since its
; walk: every atom it reads is still stored, each taken atom is stored with the
; multiplicity the firing takes, and every condition it asked answers as it did.
(= (tf:try-now $candidate)
   (let (tf:batch $kernel $firings) $candidate
     (let $fp (tf:footprint $firings $kernel)
       (if (tf:all-kept $firings $fp)
           (if (tf:valid-now $fp $fp) (tf:ok False $fp $firings) (empty))
           (empty)))))

(= (tf:first-ok $candidates)
   (if (tf:nil $candidates) (empty)
     (let ($candidate $more) (decons-atom $candidates)
       (let $ok (collapse (tf:try-now $candidate))
         (if (tf:nil $ok) (tf:first-ok $more) (let ($first $_none) (decons-atom $ok) $first))))))

; Ground footprint atoms that are pairwise distinct, each in its space.
(= (tf:distinct-ground $fp)
   (if (tf:ground $fp)
       (let $keys (tf:keys $fp)
         (let $once (unique-atom $keys)
           (== (size-atom $once) (size-atom $keys))))
       False))

(= (tf:keys $fp)
   (if (tf:nil $fp) ()
     (let ($e $more) (decons-atom $fp)
       (let (tf:p3 $_mode $s $a) (tf:parts $e)
         (let $tail (tf:keys $more) (cons-atom ($a $s) $tail))))))

; The count, for footprints that repeat an atom or hold variables.
(= (tf:count $entry $fp)
   (if (tf:nil $fp) 0
     (let ($e $more) (decons-atom $fp)
       (let $n (tf:count $entry $more)
         (if (=alpha $e $entry) (+ $n 1) $n)))))

(= (tf:stored $s $a)
   (if (tf:comma $a)
       (let ($_comma $args) (decons-atom $a)
         (let $q (cons-atom $h $args)
           (let $found (collapse (match $s $q (if (=alpha $h ,) found (empty)))) (size-atom $found))))
       (let $found (collapse (match $s $a found)) (size-atom $found))))

(= (tf:valid $all $todo)
   (if (tf:nil $todo) True
     (let ($e $more) (decons-atom $todo)
       (if (tf:entry-valid $e $all) (tf:valid $all $more) False))))

(= (tf:entry-valid $e $all)
   (let (tf:p3 $mode $s $a) (tf:parts $e)
     (if (== $mode take)
         (tf:copies-valid $s $a $all)
         (if (== $mode tf:part-take)
             (let ($w $_path) $a (tf:copies-valid $s $w $all))
             True))))

; W is stored in S with the copies ALL takes of it, whole and in the occurrences
; whose parts it takes, plus one where ALL also reads it, whole or a part of it.
(= (tf:copies-valid $s $w $all)
   (let $take (tf:triple take $s $w)
     (let $takes (tf:count $take $all)
       (let $paths (tf:edit-paths $s $w $all ())
         (let $edits (tf:occurrences-of $paths ())
           (let $read (tf:triple read $s $w)
             (let $reads (+ (tf:count $read $all) (tf:part-reads $s $w $all))
               (>= (tf:stored $s $w) (+ (+ $takes $edits) (if (> $reads 0) 1 0))))))))))

; An all reads every copy there is: of an atom that one of its firings reads, whole or
; a part of it, none is taken, however many are stored.
(= (tf:all-kept $firings $fp)
   (if (tf:nil $firings) True
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $reads $_i) $firing
         (if (tf:none-taken $reads $fp) (tf:all-kept $more $fp) False)))))

(= (tf:none-taken $reads $fp)
   (if (tf:nil $reads) True
     (let ($e $more) (decons-atom $reads)
       (let (tf:p3 $mode $s $a) (tf:parts $e)
         (let $taken (if (== $mode read) (tf:is-taken $s $a $fp)
                       (if (== $mode tf:part-read)
                           (let ($w $_path) $a (tf:is-taken $s $w $fp))
                           False))
           (if $taken False (tf:none-taken $more $fp)))))))

(= (tf:is-taken $s $w $fp)
   (let $take (tf:triple take $s $w)
     (if (> (tf:count $take $fp) 0) True
         (let $paths (tf:edit-paths $s $w $fp ())
           (if (tf:nil $paths) False True)))))

; The paths of ALL's takes of parts of W in S, in footprint order.
(= (tf:edit-paths $s $w $all $acc)
   (if (tf:nil $all) (tf:rev-onto $acc ())
     (let ($e $more) (decons-atom $all)
       (let (tf:p3 $mode $es $at) (tf:parts $e)
         (if (if (== $mode tf:part-take) (=alpha $es $s) False)
             (let ($ew $path) $at
               (if (=alpha $ew $w)
                   (let $acc2 (cons-atom $path $acc) (tf:edit-paths $s $w $more $acc2))
                   (tf:edit-paths $s $w $more $acc)))
             (tf:edit-paths $s $w $more $acc))))))

; How many occurrences the PATHS are parts of: each joins the first group whose
; paths are all apart from it, GROUPS so far.
(= (tf:occurrences-of $paths $groups)
   (if (tf:nil $paths) (size-atom $groups)
     (let ($path $more) (decons-atom $paths)
       (let $pairs-of (tf:edit-join $groups none none $path none)
         (tf:occurrences-of $more $pairs-of)))))

(= (tf:part-reads $s $w $all)
   (if (tf:nil $all) 0
     (let ($e $more) (decons-atom $all)
       (let (tf:p3 $mode $es $at) (tf:parts $e)
         (let $n (tf:part-reads $s $w $more)
           (if (if (== $mode tf:part-read) (=alpha $es $s) False)
               (let ($ew $_path) $at (if (=alpha $ew $w) (+ $n 1) $n))
               $n))))))

; Whether two paths are apart: neither begins the other.
(= (tf:apart $p $q)
   (if (tf:nil $p) False
     (if (tf:nil $q) False
       (let ($x $ps) (decons-atom $p)
         (let ($y $qs) (decons-atom $q)
           (if (== $x $y) (tf:apart $ps $qs) True))))))

(= (tf:all-apart $pairs $path)
   (if (tf:nil $pairs) True
     (let ($pair $more) (decons-atom $pairs)
       (let ($p $_m) $pair
         (if (tf:apart $p $path) (tf:all-apart $more $path) False)))))

(= (tf:valid-now $all $todo)
   (if (tf:nil $todo) True
     (let ($e $more) (decons-atom $todo)
       (if (tf:entry-valid-now $e $all) (tf:valid-now $all $more) False))))

(= (tf:entry-valid-now $e $all)
   (let (tf:p3 $mode $s $a) (tf:parts $e)
     (case $mode
       ((take (tf:entry-valid $e $all))
        (tf:part-take (tf:entry-valid $e $all))
        (read (> (tf:stored $s $a) 0))
        (tf:part-read (let ($w $_path) $a (> (tf:stored $s $w) 0)))
        (tf:asked-absent (let $found (collapse (match $s $a found)) (tf:nil $found)))
        (tf:asked-unique (let $found (collapse (match $s $a found)) (== (size-atom $found) 1)))
        (tf:asked-collect
          (let (tf:p3 $p $m $found) $a
            (let $now (tf:collected $s $p $m) (=alpha $now $found))))
        ($_other True)))))

;; ---- the commit -------------------------------------------------------------------

; The commit: the takes, then, for a firing into a space, the atoms it makes there.
; INTO is tf:caller or (tf:into COMMA DESTINATION).  The takes and the makes commit
; together or not at all.  Every write is asked of the host first (tf:admit): an
; Error it answers is the firing's answer, and nothing has been written.  A removal
; or an addition that still answers an Error puts back every copy the commit took,
; in the order they left, removes every atom it made, newest first, and the firing
; answers that Error.  HE's remove-atom removes one copy, so a firing removes
; exactly the copies it takes.
(= (tf:commit $ok $into $template)
   (let (tf:ok $distinct $fp $firings) $ok
     (let $takes (if $distinct (tf:takes-of $fp) (tf:copies-taken $fp $fp ()))
       (let $instances (tf:firing-instances $firings)
         (let $edits (tf:edits $fp $instances $into $template)
           (if-error $edits $edits
             (let $edit-refusal (tf:admit-edits $edits $template)
               (if-error $edit-refusal $edit-refusal
                 (let $refusal (tf:admit $takes $instances $into)
                   (if-error $refusal $refusal
                     (let $taken (tf:take-all $takes ())
                       (if-error $taken $taken
                         (let $edited (tf:edit-all $edits $takes $template)
                           (if-error $edited $edited
                             (if (== $into tf:caller) (tf:fired $instances)
                               (let (tf:into $comma $destination) $into
                                 (let $made (tf:split $comma $instances)
                                   (tf:make-all $destination $made () $takes))))))))))))))))))

; The firing's edits, (S W PAIRS) each: its takes of parts, in footprint order, filled
; one each by the atoms it makes, PAIRS each part's (PATH MADE), grouped into the
; occurrences they are in.  An Error where the atoms it makes do not fill them, or it
; has a destination.
(= (tf:edits $fp $instances $into $template)
   (let $parts (tf:part-takes $fp)
     (if (tf:nil $parts) ()
       (if (== $into tf:caller)
           (let $comma (tf:comma $template)
             (let $made (tf:split $comma $instances)
               (let $k (size-atom $parts)
                 (let $n (size-atom $made)
                   (if (== $n $k)
                       (tf:edit-groups $parts $made ())
                       (Error $template (PartTakesMakes $k $n)))))))
           (Error $template PartTakeIntoDestination)))))

(= (tf:part-takes $fp)
   (if (tf:nil $fp) ()
     (let ($e $more) (decons-atom $fp)
       (let (tf:p3 $mode $_s $_a) (tf:parts $e)
         (let $tail (tf:part-takes $more)
           (if (== $mode tf:part-take) (cons-atom $e $tail) $tail))))))

; PARTS, each (tf:part-take S (W PATH)), paired in order with MADE and joined to
; GROUPS.
(= (tf:edit-groups $parts $made $groups)
   (if (tf:nil $parts) $groups
     (let ($e $more) (decons-atom $parts)
       (let ($m $made2) (decons-atom $made)
         (let (tf:p3 $_use $s $at) (tf:parts $e)
           (let ($w $path) $at
             (let $groups2 (tf:edit-join $groups $s $w $path $m)
               (tf:edit-groups $more $made2 $groups2))))))))

; GROUPS, each (S W PAIRS), with (PATH M) joined to the first group of W in S whose
; paths are all apart from PATH, or to a new group last.
(= (tf:edit-join $groups $s $w $path $m)
   (let $pair (tf:pair $path $m)
     (if (tf:nil $groups)
         (let $pairs (cons-atom $pair ())
           (let $g (tf:triple $s $w $pairs) (cons-atom $g ())))
         (let ($g $rest) (decons-atom $groups)
           (let ($gs $gw $pairs) $g
             (if (if (=alpha $gs $s) (if (=alpha $gw $w) (tf:all-apart $pairs $path) False) False)
                 (let $last (cons-atom $pair ())
                   (let $pairs2 (tf:append $pairs $last)
                     (let $g2 (tf:triple $gs $gw $pairs2) (cons-atom $g2 $rest))))
                 (let $rest2 (tf:edit-join $rest $s $w $path $m) (cons-atom $g $rest2))))))))

; W with each (PATH MADE) of PAIRS made, the paths being apart.
(= (tf:edited $w $pairs)
   (if (tf:nil $pairs) $w
     (let ($pair $more) (decons-atom $pairs)
       (let ($path $m) $pair
         (let $w2 (__cetta_lib_part replace $w $path $m)
           (tf:edited $w2 $more))))))

; Each edit's writes asked first: the take of its atom and the make of its version,
; alone and as the space will hold it; then whether each has an occurrence of its
; own space to be written in, and its batch applies there.
(= (tf:admit-edits $groups $template)
   (let $each (tf:admit-each-edit $groups)
     (if-error $each $each
       (if (tf:nil $groups) tf:admitted
         (let $listed (tf:edit-list $groups ())
           (let ($where) (collapse (__cetta_lib_part admit-edits $listed))
             (if (tf:nil $where) tf:admitted (Error $template $where))))))))

(= (tf:admit-each-edit $groups)
   (if (tf:nil $groups) tf:admitted
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tf:edited $w $pairs)
           (let ($taken) (collapse (__cetta_lib_transform_admit remove-atom $s $w))
             (if-error $taken $taken
               (let ($made) (collapse (__cetta_lib_transform_admit add-atom $s $v))
                 (if-error $made $made
                   (let $take (tf:pair $s $w)
                     (let $takes (cons-atom $take ())
                       (let $versions (cons-atom $v ())
                         (let $question (tf:pair $versions $takes)
                           (let ($together) (collapse (__cetta_lib_transform_admit add-atoms $s $question))
                             (if-error $together $together (tf:admit-each-edit $more))))))))))))))))

; The edits written, after the takes: each (S W SKIP PAIRS), SKIP the edits of W in S
; before it that left W as it was, whose occurrences the write passes over.  One the
; space refuses undoes the edits before it and puts back what the takes took, and the
; firing answers the refusal as the native transform names it.
(= (tf:edit-all $groups $takes $template)
   (if (tf:nil $groups) tf:edited-all
     (let $listed (tf:edit-list $groups ())
       (let ($answer) (collapse (__cetta_lib_part edit-all $listed))
         (if (tf:nil $answer) tf:edited-all
           (let $_back (tf:add-each $takes) (__cetta_lib_part refuse $template $answer)))))))

(= (tf:edit-list $groups $done)
   (if (tf:nil $groups) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tf:edited $w $pairs)
           (let $skip (tf:unchanged-before $done $s $w)
             (let $t1 (cons-atom $pairs ())
               (let $t2 (cons-atom $skip $t1)
                 (let $t3 (cons-atom $w $t2)
                   (let $item (cons-atom $s $t3)
                     (let $seen (tf:triple $s $w $v)
                       (let $done2 (cons-atom $seen $done)
                         (let $tail (tf:edit-list $more $done2) (cons-atom $item $tail))))))))))))))

(= (tf:unchanged-before $done $s $w)
   (if (tf:nil $done) 0
     (let ($d $more) (decons-atom $done)
       (let ($ds $dw $dv) $d
         (let $n (tf:unchanged-before $more $s $w)
           (if (if (=alpha $ds $s) (if (=alpha $dw $w) (=alpha $dv $w) False) False)
               (+ $n 1) $n))))))

; The first Error among the commit's writes, asked before any is made: each atom it
; makes in a destination space, in the order it makes them, then those atoms
; together, as the destination will hold them when each is made (a map refuses a key
; another atom then holds), then each copy it takes, in the order it takes them;
; tf:admitted when the host refuses none.  The host answers () for a write it admits
; and the Error the write would answer for one it refuses; a host without the
; question leaves the call as it is, which is no Error.  Each answer is collected,
; so an Error is a value here.
(= (tf:admit $takes $instances $into)
   (if (== $into tf:caller) (tf:admit-takes $takes)
     (let (tf:into $comma $destination) $into
       (let $made (tf:split $comma $instances)
         (let $refusal (tf:admit-makes $destination $made)
           (if-error $refusal $refusal
             (let $together (tf:admit-together $destination $made $takes)
               (if-error $together $together (tf:admit-takes $takes)))))))))

; The makes together, the takes' atoms with the spaces they leave, each (FROM ATOM).
(= (tf:admit-together $d $made $takes)
   (let $taken (tf:taken-from $takes)
     (let $tail (cons-atom $taken ())
       (let $question (cons-atom $made $tail)
         (let ($answer) (collapse (__cetta_lib_transform_admit add-atoms $d $question))
           (if-error $answer $answer tf:admitted))))))

(= (tf:taken-from $takes)
   (if (tf:nil $takes) ()
     (let ($e $more) (decons-atom $takes)
       (let (tf:p3 $_m $s $a) (tf:parts $e)
         (let $last (cons-atom $a ())
           (let $pair (cons-atom $s $last)
             (let $tail (tf:taken-from $more) (cons-atom $pair $tail))))))))

(= (tf:admit-makes $d $atoms)
   (if (tf:nil $atoms) tf:admitted
     (let ($i $more) (decons-atom $atoms)
       (let ($answer) (collapse (__cetta_lib_transform_admit add-atom $d $i))
         (if-error $answer $answer (tf:admit-makes $d $more))))))

(= (tf:admit-takes $takes)
   (if (tf:nil $takes) tf:admitted
     (let ($e $more) (decons-atom $takes)
       (let (tf:p3 $_m $s $a) (tf:parts $e)
         (let ($answer) (collapse (__cetta_lib_transform_admit remove-atom $s $a))
           (if-error $answer $answer (tf:admit-takes $more)))))))

; The take entries of a distinct footprint, in footprint order: one copy each.
(= (tf:takes-of $fp)
   (if (tf:nil $fp) ()
     (let ($e $more) (decons-atom $fp)
       (let (tf:p3 $mode $s $a) (tf:parts $e)
         (let $tail (tf:takes-of $more)
           (if (== $mode take) (cons-atom $e $tail) $tail))))))

; The copies any other footprint takes: each distinct take entry, in footprint
; order, as many times as the footprint holds it.
(= (tf:copies-taken $all $todo $done)
   (if (tf:nil $todo) ()
     (let ($e $more) (decons-atom $todo)
       (let (tf:p3 $mode $s $a) (tf:parts $e)
         (if (and (== $mode take) (not (tf:alpha-member $e $done)))
             (let* (($n (tf:count $e $all))
                    ($done2 (cons-atom $e $done))
                    ($tail (tf:copies-taken $all $more $done2)))
               (tf:repeat-onto $e $n $tail))
             (tf:copies-taken $all $more $done))))))

(= (tf:repeat-onto $e $n $tail)
   (if (<= $n 0) (tf:data $tail)
     (let $tail2 (tf:repeat-onto $e (- $n 1) $tail) (cons-atom $e $tail2))))

; Each copy of TAKES removed in turn; DONE the copies removed, newest first.  A
; removal that answers an Error puts them back and answers the Error.  The answer
; is collected, so an Error is a value here rather than the answer of the let.
(= (tf:take-all $takes $done)
   (if (tf:nil $takes) tf:took
     (let ($e $more) (decons-atom $takes)
       (let (tf:p3 $_m $s $a) (tf:parts $e)
         (let ($removed) (collapse (remove-atom $s $a))
           (if-error $removed
             (let $order (tf:rev-onto $done ())
               (let $_back (tf:add-each $order) $removed))
             (let $done2 (cons-atom $e $done) (tf:take-all $more $done2))))))))

; Each entry's atom added back to its space, in order.
(= (tf:add-each $entries)
   (if (tf:nil $entries) ()
     (let ($e $more) (decons-atom $entries)
       (let (tf:p3 $_m $s $a) (tf:parts $e)
         (let $_x (add-atom $s $a) (tf:add-each $more))))))

; Each of ATOMS added to D in turn, the host asked first what each addition does in D
; (tf:makes): an Error it answers puts back the copies TAKES took and is the answer,
; nothing added.  MADE those added, newest first, each with what its addition does.
; An addition that answers an Error takes back exactly what the additions before it
; did, newest first, puts back the copies TAKES took, and answers the Error; otherwise
; the answer is how many were added.
(= (tf:make-all $d $atoms $made $takes)
   (let $effects (tf:makes $d $atoms)
     (if-error $effects
       (let $_back (tf:add-each $takes) $effects)
       (tf:make-each $d $atoms $effects $made $takes))))

; What adding ATOMS to D in turn does with each, (EFFECT ...): adds, holds (D, a map or
; a set, holds it already), or (displaces ATOM) (a map's replace puts it in the place
; of ATOM); () where each adds, and where the host leaves the question unanswered; the
; Error the host answers where it refuses one.
(= (tf:makes $d $atoms)
   (let $question (tf:pair $atoms ())
     (let ($answer) (collapse (__cetta_lib_transform_admit add-atoms $d $question))
       (tf:makes-of $answer))))

(= (tf:makes-of $answer)
   (if-error $answer $answer
     (if (== (get-metatype $answer) Expression)
         (if (tf:nil $answer) ()
           (let ($head $effects) (decons-atom $answer)
             (if (== $head makes) $effects ())))
         ())))

(= (tf:make-each $d $atoms $effects $made $takes)
   (if (tf:nil $atoms) (size-atom $made)
     (let ($i $more) (decons-atom $atoms)
       (let ($e $later) (tf:next-make $effects)
         (let ($added) (collapse (add-atom $d $i))
           (if-error $added
             (let $_unmade (tf:unmake-each $d $made)
               (let $_back (tf:add-each $takes) $added))
             (let $m (tf:pair $i $e)
               (let $made2 (cons-atom $m $made)
                 (tf:make-each $d $more $later $made2 $takes)))))))))

(= (tf:next-make $effects)
   (if (tf:nil $effects) (tf:pair adds ()) (decons-atom $effects)))

; Each (ATOM EFFECT) of MADE taken back from D: an atom the addition added is removed,
; one D held already is kept, and the atom it displaced is put back, which takes its
; place again.
(= (tf:unmake-each $d $made)
   (if (tf:nil $made) ()
     (let ($m $more) (decons-atom $made)
       (let ($i $e) $m
         (let $_x (tf:unmake $d $i $e) (tf:unmake-each $d $more))))))

(= (tf:unmake $d $i $e)
   (case $e
     ((holds ())
      ((displaces $x) (add-atom $d $x))
      ($_adds (remove-atom $d $i)))))

(= (tf:firing-instances $firings)
   (if (tf:nil $firings) ()
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $_f $instance) $firing
         (let $tail (tf:firing-instances $more) (cons-atom $instance $tail))))))

;; ---- routing ----------------------------------------------------------------------

; The instances of a firing: a template (, t1 ... tn) gives the n parts of each, any
; other template its instances whole, by the template's own syntax, read before the
; firing binds its variables.  COMMA is that reading.
(= (tf:split $comma $instances)
   (if $comma (tf:parts-of $instances) (tf:data $instances)))

(= (tf:parts-of $instances)
   (if (tf:nil $instances) ()
     (let ($i $more) (decons-atom $instances)
       (let $tail (tf:parts-of $more)
         (let ($_comma $items) (decons-atom $i) (tf:append $items $tail))))))

(= (tf:route $comma $instances $destination)
   (let $all (tf:split $comma $instances)
     (if (== $destination tf:caller)
         (let $instance (superpose $all) $instance)
         (let $instance (superpose $all) ($destination $instance)))))
