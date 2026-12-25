; One general transform over spaces, written in ordinary MeTTa.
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
; With reads alone a transform gives the answers of match. From the first `all` on, every extension of the branch's
; kernel match fires in the branch's one commit, so (, (all p) (all q)) is every
; pair, and a `once` after it is part of that extension.  From a `once` before any
; `all`, the first extension that holds fires alone.  (once (transform ...)) gives
; the first answer, and a firing without instances gives none, so it may fire more
; than one branch; a `once` among the sources fires one extension in each branch.
; A footprint
; validates when each taken atom is stored with at least the multiplicity the firing
; takes, plus one more copy when the firing also reads that atom.  A read-mode
; `collect` is a condition on the store before the commit and keeps nothing, so a
; rule may take what its condition counted.  The commit removes the takes and then
; routes the instances.  Nothing runs between validation and the commit.  Where a
; `let` runs code before the commit, the firing is validated against the store the
; code left: every atom it reads is still stored, and every absence, unique and
; collection it asked answers as it did.  A firing commits its takes, and the atoms it
; makes in a destination space, together or not at all.  Each write is asked of the
; host before the first is made: a host that can say what add-atom or remove-atom
; would refuse without writing (CeTTa, by __cetta_lib_transform_admit) answers or
; raises that refusal, and the firing then changes nothing, every occurrence in its
; position. If the host refuses a write after admission, the takes roll
; back together or the destination restores the rows the firing took.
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
; differ, or that has a destination, raises an Error.  The parts taken from equal
; atoms are parts of as few occurrences as their paths allow, each joining the first
; whose parts are all apart from it; each occurrence is one take of its atom, and is
; edited at the commit, after the takes, its write asked first as a take of the atom
; and a make of its new version.
;
; `,` is conjunction where a query is read and a constructor where data is.  A read
; or take of a pattern headed by `,` reads or takes each part, and absent, unique and
; collect of one range over its joint matches: reads may meet one occurrence twice,
; takes need distinct occurrences, and a take never makes an atom.  Templates, let
; patterns and stored atoms are data, so a stored atom headed by `,` is reached by a
; pattern that is not (a variable, say), as `match` reaches it.
;
; TEMPLATE is instantiated as data by each firing, as add-atom stores its argument;
; a template (, t1 ... tn) gives n instances per firing, by its own syntax: a value a
; source bound to a comma expression is one instance.  DESTINATION is a space, which
; receives the instances and the transform answers how many it routed, or a function,
; applied to each instance after the commit.  Without one, each instance is evaluated
; after the commit, as `match` evaluates its template.  A kernel with no match that
; holds fires nothing and answers nothing; an `all` with no extension fires with no
; instances.
;
; Code keeps its source variables as parameters. Matching supplies their
; values at the argument boundary, without inserting quote syntax into raw
; data arguments inside the body.
;
; A proposal remembers the stored row before unification. Public removal
; may also remove other unifying rows. Keep their original values and
; restore their multiplicities. Restored rows may change position.
;
; Hosts whose branches run in parallel.  "Nothing runs between validation and the
; commit" holds by itself where branches run one after another.  Where hyperpose
; runs its branches in threads (SWI-PeTTa), !(tf:atomic!) makes a firing a critical
; section of the host.  A firing without a `let` is one as a whole: its conditions,
; its takes and its routing into a destination space.  A firing with a `let` runs
; code, so its candidates are computed first and the critical section is the commit:
; reads, takes and conditions validated against the store as it is then, the takes,
; the routing.

; How the firing is computed.  lib_transform_specs defines the same operation directly
; from this description; this library gives the same answers and leaves the same store.
;
; - A guide selects the prefix atoms. Each counted copy gets one visit,
;   including when several stored rows have the same value.
; - The remainder of a visit groups candidates at once and all. Each
;   group can commit at most one candidate with a valid footprint.
; - Footprints are built front first and reversed once, so a candidate of n firings
;   costs its length rather than its square.
; - A footprint whose atoms are ground and pairwise distinct validates without
;   counting: each taken atom was matched in its space and is taken once.  Sorting
;   the footprint finds the distinct case; any other footprint is counted.
; - When every taken atom is distinct, the commit takes each once, in footprint
;   order, without the list of atoms already taken.

;; ---- the operation ----------------------------------------------------------------

(: transform (-> Atom Atom Atom %Undefined%))
(: transform (-> Atom Atom Atom Atom %Undefined%))
(= (transform $space $sources $template) (tf:run $space $sources $template tf:caller))
(= (transform $space $sources $template $destination)
   (tf:run $space $sources $template $destination))

; Only the stored prefix is listed at entry. The first call and all
; dependent patterns run when this prefix is visited. Each complete
; match before once/all supplies its own group of alternatives.
(= (tf:prefix $cs)
   (if (== $cs ()) ()
     (let ($c $rest) (decons-atom $cs)
       (if (is-member (tf:mode $c) (all once let)) ()
           (cons-atom $c (tf:prefix $rest))))))

(= (tf:groups $space $cs $fp $template)
   (if (if (== $cs ()) True (is-member (tf:mode (car-atom $cs)) (all once)))
       (let $rows (collapse (tf:walk $space $cs $fp $template tf:kernel))
         (tf:choices $rows))
       (let ($c $rest) (decons-atom $cs)
         (tf:conjunct $space $c $rest $fp $template tf:branches))))

(= (tf:visit $space $cs $template $destination)
   (let $into (if (is-space $destination) (tf:into (tf:comma $template) $destination) tf:caller)
     (let $groups (collapse (tf:walk $space $cs () $template tf:branches))
       (let (tf:choices $rows) (superpose $groups)
         (if (tf:atomic?)
             (with_mutex tf:commit (tf:commit (tf:first-ok $rows) $into $template))
             (tf:commit (tf:first-ok $rows) $into $template))))))

(= (tf:run $space $sources $template $destination)
   (let $plain (tf:normalize (tf:conjuncts $sources))
     (let $vars (tf:source-vars $plain ())
       (let $conjuncts (tf:protect-lets $vars $plain)
         (let $instance (if (and (== $destination tf:caller) (not (tf:takes-parts $plain)))
                            (tf:protect-template $vars $template) $template)
           (let $matches (tf:propose $space (tf:prefix $conjuncts) $instance)
             (let (tf:cand $guide) (superpose $matches)
               (let $kc (tf:inst $conjuncts $guide)
                 (if (is-space $destination)
                     (tf:visit $space $kc $instance $destination)
                     (let $comma (tf:comma $instance)
                       (let (tf:fired $instances) (tf:visit $space $kc $instance $destination)
                         (tf:route $comma $instances $destination))))))))))))

; The explicit proposal operation lists the matches for its input, each
; as (tf:cand GUIDE). The guide records matched atoms and the selected
; let answers in conjunct order. Each becomes one branch.
(= (tf:propose $space $conjuncts $template)
   (collapse (tf:walk $space $conjuncts () $template tf:propose)))

; A branch's sources: the original conjuncts, each kernel read or take of a pattern
; P whose proposal matched the atom A becoming that access of A with (tf:as P A), and
; a kernel unique followed by (tf:as P A).  So the branch fires the match it stands
; for if those atoms are still there, and its other conditions (absence, unique's
; count and collections) are evaluated when it fires, each with its own variables
; free. A kernel let becomes (tf:let-first CHOICE P CODE SOURCE), carrying
; its selection to the live evaluation of CODE.
(= (tf:inst $cs $guide)
   (if (== $cs ()) ()
     (let ($c $rest) (decons-atom $cs)
       (let $mode (tf:mode $c)
         (if (is-member $mode (all once)) $cs
           (if (is-member $mode (absent collect))
               (let $more (tf:inst $rest $guide) (cons-atom $c $more))
             (if (and (== $mode let) (== $guide ())) $cs
             (if (== $mode let)
               (let ($e $guide2) (decons-atom $guide)
                 (let ($_l $pattern $expression) (tf:parts $c)
                   (let $source (tf:let-source $c $expression)
                     (let $again (cons-atom tf:let-first
                                   (cons-atom $e (tf:triple $pattern $expression $source)))
                       (let $more (tf:inst $rest $guide2) (cons-atom $again $more))))))
               (let (tf:at $_m $_s $p) (tf:locate-in $c)
                 (if (and (not (== $mode unique)) (tf:part-pattern $p))
                     ; a part: the stored atom and the path its proposal met
                     (let ($e $guide2) (decons-atom $guide)
                       (let ($use $s ($w $path)) $e
                         (let $word (if (== $use tf:part-take) take read)
                           (let $guided (cons-atom tf:part-at (cons-atom $w (cons-atom $path (cons-atom $p ()))))
                             (let $more (tf:inst $rest $guide2)
                               (cons-atom (tf:triple $word $s $guided) $more))))))
                 (if (and (== $mode unique) (tf:comma $p))
                     ; a unique joint match: one guide entry per part, bound as the tuple
                     (let (tf:taken $atoms $guide2) (tf:take-guide (- (size-atom $p) 1) $guide ())
                       (let $as (tf:triple tf:as $p (cons-atom , $atoms))
                         (let $more (tf:inst $rest $guide2) (cons-atom $c (cons-atom $as $more)))))
                     (let ($e $guide2) (decons-atom $guide)
                       (let ($use $s $a) $e
                         (let $as (tf:triple tf:as $p $a)
                           (let $more (tf:inst $rest $guide2)
                             (if (== $mode unique)
                                 (cons-atom $c (cons-atom $as $more))
                                 (let $access (tf:triple $use $s $a)
                                   (cons-atom $access (cons-atom $as $more)))))))))))))))))))

; The atoms of the next N guide entries, and the guide after them.
(= (tf:take-guide $n $guide $acc)
   (if (== $n 0) (tf:taken (tf:rev-onto $acc ()) $guide)
     (let ($e $more) (decons-atom $guide)
       (let ($_use $_s $a) $e
         (tf:take-guide (- $n 1) $more (cons-atom $a $acc))))))

; The pattern of a read, take or unique conjunct, without resolving its space.
(= (tf:locate-in $c)
   (let $mode (tf:mode $c)
     (if (== $mode tf:plain) (tf:at read none $c)
       (if (== $mode unique) (tf:locate-in (car-atom (cdr-atom $c)))
         (if (== (size-atom $c) 3)
             (let ($_m $_s $p) (tf:parts $c) (tf:at $mode none $p))
             (tf:at $mode none (car-atom (cdr-atom $c))))))))

; One firing: commit the first candidate whose footprint validates and answer
; (tf:fired INSTANCES), one instance per firing, in firing order; nothing when none
; validates.
(= (tf:fire $space $conjuncts $template)
   (tf:fire-as $space $conjuncts $template tf:caller))

; The same firing into a destination space: its instances are added in the commit
; and the answer is how many.
(= (tf:fire-into $space $conjuncts $template $destination)
   (tf:fire-as $space $conjuncts $template (tf:into (tf:comma $template) $destination)))

; INTO is tf:caller, or (tf:into COMMA DESTINATION).
(= (tf:fire-as $space $conjuncts $template $into)
   (if (tf:atomic?)
       (if (tf:has-let $conjuncts)
           (let $candidates (collapse (tf:walk $space $conjuncts () $template tf:kernel))
             (with_mutex tf:commit (tf:commit (tf:first-ok $candidates) $into $template)))
           (with_mutex tf:commit (tf:commit (tf:select $space $conjuncts $template) $into $template)))
       (tf:commit (tf:select $space $conjuncts $template) $into $template)))

(= (tf:atomic!) (add-atom &self (tf:atomic)))
(= (tf:atomic?) (not (== (collapse (match &self (tf:atomic) on)) ())))

; (tf:ok DISTINCT FOOTPRINT FIRINGS) of the candidate the firing commits.  Without a
; `let`, nothing runs between the walk and the commit, and the first candidate that
; validates is taken as the walk finds it.  With one, every candidate is proposed
; first, its code running, and the first that validates against the store the code
; left is committed.
(= (tf:select $space $conjuncts $template)
   (if (tf:has-let $conjuncts)
       (tf:first-ok (collapse (tf:walk $space $conjuncts () $template tf:kernel)))
       (once (tf:try (tf:walk $space $conjuncts () $template tf:kernel)))))

(= (tf:has-let $cs)
   (if (== $cs ()) False
     (let ($c $more) (decons-atom $cs)
       (case (tf:mode $c)
         ((let True)
          (tf:let-first True)
          (all (if (tf:has-let (tf:conjuncts (car-atom (cdr-atom $c)))) True
                   (tf:has-let $more)))
          (once (if (tf:has-let (tf:conjuncts (car-atom (cdr-atom $c)))) True
                  (tf:has-let $more)))
          ($_other (tf:has-let $more)))))))

;; ---- code and data ----------------------------------------------------------------

(= (tf:source-vars $cs $acc)
   (if (== $cs ()) $acc
     (let ($c $more) (decons-atom $cs)
       (tf:source-vars $more (tf:conjunct-vars $c $acc)))))

(= (tf:conjunct-vars $c $acc)
   (case (tf:mode $c)
     ((let (let ($l $pattern $expression) (tf:parts $c) (tf:vars $pattern $acc)))
      (all (tf:source-vars (tf:conjuncts (car-atom (cdr-atom $c))) $acc))
      (once (tf:source-vars (tf:conjuncts (car-atom (cdr-atom $c))) $acc))
      ($_other (tf:vars $c $acc)))))

; The kind of a term.  A value the host holds that is no atom of the data
; model, such as the partial application (+ 1) once evaluated, has no metatype;
; it is a leaf: it holds no variable to bind and no part to match.
(= (tf:kind $term)
   (case (get-metatype $term) (($kind $kind) (Empty tf:opaque))))

(= (tf:vars $e $acc)
   (case (tf:kind $e)
     ((Variable (if (tf:holds $acc $e) $acc (cons-atom $e $acc)))
      (Expression (tf:vars-each $e $acc))
      (Empty $acc)
      ($_other $acc))))

(= (tf:vars-each $xs $acc)
   (if (== $xs ()) $acc
     (let ($x $more) (decons-atom $xs)
       (tf:vars-each $more (tf:vars $x $acc)))))

(= (tf:holds $vars $v)
   (if (== $vars ()) False
     (let ($w $more) (decons-atom $vars)
       (if (== $w $v) True (tf:holds $more $v)))))

(= (tf:code-uses $vars $e)
   ; A compiled callable may have no metatype answer. It is a held value,
   ; not expression syntax whose internals the library may rename.
   (case (tf:kind $e)
     ((Variable (tf:holds $vars $e))
      (Expression (tf:code-uses-each $vars $e))
      (Empty False)
      ($_other False))))

(= (tf:code-uses-each $vars $xs)
   (if (== $xs ()) False
     (let ($x $more) (decons-atom $xs)
       (if (tf:code-uses $vars $x) True (tf:code-uses-each $vars $more)))))

; A private variable is created by an ordinary clause activation.
(= (tf:fresh-variable) (tf:fresh $private))
(= (tf:private-mapping $vars)
   (if (== $vars ()) ()
     (let ($source $more) (decons-atom $vars)
       (let (tf:fresh $private) (tf:fresh-variable)
         (let $entry (tf:triple tf:renaming $source $private)
           (cons-atom $entry (tf:private-mapping $more)))))))
(= (tf:renamed-variable $mapping $variable)
   (if (== $mapping ()) $variable
     (let ($entry $more) (decons-atom $mapping)
       (let ($_tag $source $private) (tf:parts $entry)
         (if (== $source $variable) $private
             (tf:renamed-variable $more $variable))))))
(= (tf:rename-code $mapping $expression)
   (case (tf:kind $expression)
     ((Variable (tf:renamed-variable $mapping $expression))
      (Expression (tf:rename-code-each $mapping $expression))
      (Empty $expression)
      ($_other $expression))))
(= (tf:rename-code-each $mapping $expressions)
   (if (== $expressions ()) ()
     (let ($one $more) (decons-atom $expressions)
       (let $renamed (tf:rename-code $mapping $one)
         (cons-atom $renamed (tf:rename-code-each $mapping $more))))))
(= (tf:bind-code $mapping $body)
   (if (== $mapping ()) $body
     (let ($entry $more) (decons-atom $mapping)
       (let ($_tag $source $private) (tf:parts $entry)
         (let $tail (tf:bind-code $more $body)
           (let $value (cons-atom quote (cons-atom $source ()))
             (cons-atom let (cons-atom $private
               (cons-atom $value (cons-atom $tail ()))))))))))
(= (tf:protect-code $vars $expression)
   (if (tf:code-uses $vars $expression)
       (let $mapping (tf:private-mapping $vars)
         (let $body (tf:rename-code $mapping $expression)
           (tf:bind-code $mapping $body)))
       $expression))

(= (tf:protect-template $vars $template)
   (if (tf:comma $template)
       (cons-atom , (tf:protect-templates $vars (cdr-atom $template)))
       (tf:protect-code $vars $template)))

(= (tf:protect-templates $vars $templates)
   (if (== $templates ()) ()
     (let ($one $more) (decons-atom $templates)
       (let $code (tf:protect-code $vars $one)
         (cons-atom $code (tf:protect-templates $vars $more))))))

(= (tf:protect-lets $vars $cs)
   (if (== $cs ()) ()
     (let ($c $more) (decons-atom $cs)
       (let $pc (tf:protect-conjunct $vars $c)
         (let $pmore (tf:protect-lets $vars $more) (cons-atom $pc $pmore))))))

; A compound left operand can be a question with several solutions.
; Ask the ordinary PeTTa let for the joint bindings of both operands.
(= (tf:prepare-let $vars $l $p $e)
   (if (and (== (tf:kind $p) Expression) (not (== $p ())))
       (tf:protect-let $vars $l True (cons-atom $l (tf:triple $p $e True)))
       (tf:protect-let $vars $l $p $e)))

(= (tf:protect-let $vars $l $p $e)
   (let $pe (tf:protect-code $vars $e)
     (if (== $pe $e) (tf:triple $l $p $pe)
         (cons-atom $l (tf:triple $p $pe $e)))))

(= (tf:protect-conjunct $vars $c)
   (case (tf:mode $c)
     ((let (let ($l $pattern $expression) (tf:parts $c)
             (tf:prepare-let $vars $l $pattern $expression)))
      (all (let $inner (tf:protect-lets $vars (tf:conjuncts (car-atom (cdr-atom $c))))
               (let $wrapped (cons-atom , $inner) (cons-atom all (cons-atom $wrapped ())))))
      (once (let $inner (tf:protect-lets $vars (tf:conjuncts (car-atom (cdr-atom $c))))
                (let $wrapped (cons-atom , $inner) (cons-atom once (cons-atom $wrapped ())))))
      ($_other $c))))

;; ---- conjuncts --------------------------------------------------------------------

; ',' is conjunction where a query is read and a constructor where data is.  Reading
; the sources splices a conjunction nested in the conjunction, and a read or take of
; a pattern headed by ',' (an access of each part, in the conjunct's space), into the
; conjunction they sit in; all and once bodies are read the same way.  absent,
; unique and collect read a pattern headed by ',' as a query over its joint matches.
; Templates, let patterns and values, and the atoms a branch accesses exactly are data.
(= (tf:normalize $cs)
   (if (== $cs ()) ()
     (let ($c $more) (decons-atom $cs)
       (let $head (tf:normal-conjunct $c)
         (let $tail (tf:normalize $more) (tf:append $head $tail))))))

(= (tf:normal-conjunct $c)
   (if (tf:comma $c) (tf:normalize (cdr-atom $c))
     (let $mode (tf:mode $c)
       (if (is-member $mode (read take))
           (let (tf:at $_m $_s $p) (tf:locate-in $c)
             (if (tf:comma $p)
                 (tf:normalize (tf:accesses $c (cdr-atom $p)))
                 (cons-atom $c ())))
           (if (is-member $mode (all once))
               (let $body (tf:normalize (tf:conjuncts (car-atom (cdr-atom $c))))
                 (let $wrapped (if (== $body ()) () (cons-atom , $body))
                   (cons-atom (cons-atom $mode (cons-atom $wrapped ())) ())))
               (cons-atom $c ()))))))

; The conjunct's access of each part: (read p1) ..., or (read S p1) ...
(= (tf:accesses $c $parts)
   (if (== $parts ()) ()
     (let ($p $more) (decons-atom $parts)
       (let $one (if (== (size-atom $c) 3)
                     (tf:triple (car-atom $c) (car-atom (cdr-atom $c)) $p)
                     (cons-atom (car-atom $c) (cons-atom $p ())))
         (let $tail (tf:accesses $c $more) (cons-atom $one $tail))))))

(= (tf:comma $x)
   (if (== (tf:kind $x) Expression)
       (if (== $x ()) False (== (car-atom $x) ,))
       False))

(= (tf:conjuncts $sources)
   (if (== $sources ()) ()
     (if (tf:comma $sources) (cdr-atom $sources) (cons-atom $sources ()))))

(= (tf:mode $c)
   (if (== (tf:kind $c) Expression)
       (if (== $c ()) tf:plain
         (let $head (car-atom $c)
           (if (== (tf:kind $head) Variable) tf:plain
             (if (is-member $head (read take absent unique collect all once let tf:as tf:let-first)) $head tf:plain))))
       tf:plain))

(= (tf:locate $space $c)
   (let $mode (tf:mode $c)
     (if (== $mode tf:plain) (tf:at read $space $c)
       (if (== (size-atom $c) 3)
           (let ($_m $s $p) (tf:parts $c) (tf:at $mode $s $p))
           (tf:at $mode $space (car-atom (cdr-atom $c)))))))

(= (tf:parts $c)
   (let ($head $args) (decons-atom $c)
     (let ($a $more) (decons-atom $args)
       (let $b (car-atom $more) (tf:triple $head $a $b)))))

(= (tf:triple $a $b $c) (cons-atom $a (cons-atom $b (cons-atom $c ()))))

(= (tf:append $xs $ys)
   (if (== $xs ()) $ys
     (let ($x $more) (decons-atom $xs)
       (let $tail (tf:append $more $ys) (cons-atom $x $tail)))))

; $xs reversed onto $acc.
(= (tf:rev-onto $xs $acc)
   (if (== $xs ()) $acc
     (let ($x $more) (decons-atom $xs)
       (tf:rev-onto $more (cons-atom $x $acc)))))

;; ---- proposing firings ------------------------------------------------------------
; Footprints are kept newest first while a firing is proposed.  The kernel phase yields
; candidates (tf:batch KERNEL-FOOTPRINT FIRINGS) and an extension yields firings
; (tf:firing FOOTPRINT INSTANCE).

(= (tf:walk $space $cs $fp $template $phase)
   (if (== $phase tf:branches)
       (tf:groups $space $cs $fp $template)
     (if (== $cs ())
         (tf:finish $fp $template $phase)
         (let ($c $rest) (decons-atom $cs)
           (tf:conjunct $space $c $rest $fp $template $phase)))))

(= (tf:finish $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (if (== $phase tf:kernel)
         (let $firing (tf:firing () $template) (tf:batch $fp (cons-atom $firing ())))
         (tf:firing $fp $template))))

(= (tf:conjunct $space $c $rest $fp $template $phase)
   (let $mode (tf:mode $c)
     (case $mode
       ((tf:as (tf:as-conj $space $c $rest $fp $template $phase))
        (all (tf:all $space $c $rest $fp $template $phase))
        (once (tf:once $space $c $rest $fp $template $phase))
        (let (tf:let $space $c $rest $fp $template $phase))
        (tf:let-first (tf:let-first $space $c $rest $fp $template $phase))
        (unique (tf:unique $space $c $rest $fp $template $phase))
        (collect (tf:collect $space $c $rest $fp $template $phase))
        (absent (tf:absent $space $c $rest $fp $template $phase))
        ($_other (tf:match $space $c $rest $fp $template $phase))))))

; A proposal: its kernel footprint in conjunct order.
(= (tf:proposal $fp) (let $guide (tf:rev-onto $fp ()) (tf:cand $guide)))

; `once` scopes to the right like `all`: the matches before it are branches, and
; within a branch its inner conjuncts and everything after it are plain conjuncts of
; the branch's one firing, which commits the first candidate that validates.
(= (tf:once $space $c $rest $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (let $cs (tf:append (tf:conjuncts (car-atom (cdr-atom $c))) $rest)
       (tf:walk $space $cs $fp $template $phase))))

(= (tf:all $space $c $rest $fp $template $phase)
   (if (== $phase tf:propose) (tf:proposal $fp)
     (let $inner (car-atom (cdr-atom $c))
       (let $cs (tf:append (tf:conjuncts $inner) $rest)
         (if (== $phase tf:kernel)
             (let $firings (collapse (tf:walk $space $cs () $template tf:extension))
               (tf:batch $fp $firings))
             (tf:walk $space $cs $fp $template $phase))))))

; (tf:as P A): the branch's pattern P is the atom A its proposal matched.
(= (tf:as-conj $space $c $rest $fp $template $phase)
   (let ($_as $p $a) (tf:parts $c)
     (let $p $a (tf:walk $space $rest $fp $template $phase))))

; A protected let has an extra field holding the authored call. Compare
; that call, since the protective bindings also mention unrelated inputs.
(= (tf:let-source $c $expression)
   (if (== (size-atom $c) 3) $expression
       (car-atom (cdr-atom (cdr-atom (cdr-atom $c))))))

; Only a closed call supplied with source values may observe different
; inputs on replay. An open call selects its instantiated arguments too.
(= (tf:let $space $c $rest $fp $template $phase)
   (let ($_l $pattern $expression) (tf:parts $c)
     (if (== $phase tf:propose)
         (let $source (tf:let-source $c $expression)
           (let $closed (and (== (size-atom $c) 4) (== (tf:vars $source ()) ()))
             (tf:observe $space $pattern $expression $source $closed $rest $fp $template)))
         (let $value (eval $expression)
           (let $pattern $value (tf:walk $space $rest $fp $template $phase))))))

; Capture value and call together, before the pattern can refine either.
; Keep one group per answer, even when a later guard rejects it. Walk
; that answer's continuation before asking for the next answer, so code
; in the two conjuncts has its ordinary interleaving of effects.
(= (tf:observe $space $pattern $expression $source $closed $rest $fp $template)
   (let $groups
       (collapse
         (let $value (eval $expression)
           (let $answer (copy_term (tf:answered $value $source))
             (let $tails (collapse
                           (let $pattern $value (tf:walk $space $rest () $template tf:propose)))
               (tf:group $answer $tails)))))
     (let $kind (if $closed (if (== (size-atom $groups) 1) tf:single tf:several) tf:fixed)
       (let $ranked (tf:rank-answers $kind $groups ())
         (let (tf:group $entry $tails) (superpose $ranked)
           (let (tf:cand $tail) (superpose $tails)
             (tf:cand (tf:rev-onto $fp (cons-atom $entry $tail)))))))))

; Count only preceding variants of this same joint answer. Other answers
; can disappear or move without changing its ordinal in the class.
(= (tf:rank-answers $kind $groups $seen)
   (if (== $groups ()) ()
     (let ((tf:group $answer $tails) $more) (decons-atom $groups)
       (let $entry (tf:choice $kind (tf:occurrences $answer $seen) $answer)
         (let $next (tf:rank-answers $kind $more (cons-atom $answer $seen))
           (cons-atom (tf:group $entry $tails) $next))))))

; Replay only the selected occurrence. Reunite the fresh call with its
; source to restore variable sharing, then apply the pattern as usual.
(= (tf:let-first $space $c $rest $fp $template $phase)
   (if (== (size-atom $c) 5)
       (let ($_h $entry $pattern $expression $source) $c
         (let $answers (collapse (let $value (eval $expression) (tf:answered $value $source)))
           (let (tf:answered $value $instance) (tf:selected $entry $source $answers)
             (let $source $instance
               (let $pattern $value (tf:walk $space $rest $fp $template $phase))))))
       (tf:let-value $space $c $rest $fp $template $phase)))

; Changed closed inputs may change the result of a function. This requires
; a single answer at each cut. A choice still needs its selected value.
(= (tf:selected (tf:choice $kind $rank $old) $source $answers)
   (let (tf:answered $first $input) $old
     (if (and (not (== $kind tf:fixed))
              (and (not (=alpha $input $source)) (== (tf:vars $source ()) ())))
         (if (and (== $kind tf:single) (== (size-atom $answers) 1))
             (car-atom $answers)
             (tf:answer-at $rank (tf:answered $first $source) $answers))
         (tf:answer-at $rank $old $answers))))

(= (tf:answer-at $rank $wanted $answers)
   (if (== $answers ()) (empty)
     (let ($one $rest) (decons-atom $answers)
       (if (=alpha $one $wanted)
           (if (== $rank 0) $one (tf:answer-at (- $rank 1) $wanted $rest))
           (tf:answer-at $rank $wanted $rest)))))

; An explicit (tf:let-first V P E) requests the original preference
; by value alone. A guided kernel let always carries a choice instead.
(= (tf:let-value $space $c $rest $fp $template $phase)
   (let ($_h $first $pattern $expression) $c
     (let $answers (collapse (let $value (eval $expression) (tf:answered $value $expression)))
       (let $ordered (tf:append (tf:answers-like True $first $answers)
                                  (tf:answers-like False $first $answers))
         (let (tf:answered $value $instance) (superpose $ordered)
           (let $expression $instance
             (let $pattern $value (tf:walk $space $rest $fp $template $phase))))))))

(= (tf:answers-like $wanted $first $answers)
   (if (== $answers ()) ()
     (let ($a $more) (decons-atom $answers)
       (let (tf:answered $value $_instance) $a
         (let $tail (tf:answers-like $wanted $first $more)
           (if (== (=alpha $value $first) $wanted) (cons-atom $a $tail) $tail))))))

; Match a fresh copy. The store still contains the original row, including
; variables bound by this pattern or another member of the conjunction.
(= (tf:row $s $p)
   (match $s $row (let $p (copy_term $row) $row)))

(= (tf:rows $s $ps)
   (if (== $ps ()) ()
     (let ($p $more) (decons-atom $ps)
       (let $row (tf:row $s $p)
         (let $tail (tf:rows $s $more) (cons-atom $row $tail))))))

(= (tf:matched $s $p)
   (if (tf:comma $p)
       (let $rows (tf:rows $s (cdr-atom $p)) (cons-atom , $rows))
       (tf:row $s $p)))

(= (tf:unique $space $c $rest $fp $template $phase)
   (let (tf:at $mode $s $p) (tf:locate $space (car-atom (cdr-atom $c)))
     (let $found (collapse (tf:matched $s $p))
       (if (== (size-atom $found) 1)
           (let $asked (tf:asked tf:asked-unique $s $p $phase $fp)
             (let $one (car-atom $found)
               (let $fp2 (tf:entries-onto $mode $s $one (tf:comma $p) $asked)
                 (let $p (copy_term $one)
                   (tf:walk $space $rest $fp2 $template $phase)))))
           (empty)))))

(= (tf:collect $space $c $rest $fp $template $phase)
   (let ($_a $inner $collection) (tf:parts $c)
     (let (tf:at $mode $s $p) (tf:locate $space $inner)
       (let $joint (tf:comma $p)
         (let (tf:collection $found $rows) (tf:collected $s $p $mode)
           (let $asked (tf:asked tf:asked-collect $s (tf:triple $p $mode $found) $phase $fp)
             (let $collection $found
               (let $fp2 (if (and (== $mode take) (not (== $phase tf:propose)))
                             (tf:takes-onto $s $rows $joint $asked) $asked)
                 (tf:walk $space $rest $fp2 $template $phase)))))))))

; The footprint FP, with the condition KIND (tf:asked-absent, tf:asked-unique,
; tf:asked-collect) asked of S as A, for a firing validated later than its walk
; (tf:valid-now): A with variables of its own, which nothing the walk binds after it
; reaches.  A proposal keeps no condition.
(= (tf:asked $kind $s $a $phase $fp)
   (if (== $phase tf:propose) $fp
     (cons-atom (tf:triple $kind $s (copy_term $a)) $fp)))

; A collection observes the answers. Only a take also needs their stored
; rows, with distinct occurrences in each joint match.
(= (tf:collected $s $p $mode)
   (if (== $mode take)
       (let $all (collapse (tf:matched $s $p))
         (let $rows (if (tf:comma $p) (tf:distinct-tuples $s $all) $all)
           (let $values (collapse (let $row (superpose $rows) (let $p (copy_term $row) $p)))
             (tf:triple tf:collection $values $rows))))
       (tf:triple tf:collection (collapse (match $s $p $p)) ())))

; A match of a pattern headed by ',' is a joint match: its footprint is each atom of
; the tuple, pushed in order onto the (reversed) footprint.
(= (tf:entries-onto $mode $s $match $joint $fp)
   (if $joint (tf:each-onto $mode $s (cdr-atom $match) $fp) (cons-atom (tf:triple $mode $s $match) $fp)))

(= (tf:each-onto $mode $s $atoms $fp)
   (if (== $atoms ()) $fp
     (let ($a $more) (decons-atom $atoms)
       (tf:each-onto $mode $s $more (cons-atom (tf:triple $mode $s $a) $fp)))))

; A take-mode collect's footprint: for one pattern, each matched occurrence; over a
; conjunction, the occurrences that take part in some joint match, each taken once,
; that is every stored copy of each participating atom.
(= (tf:takes-onto $s $matches $joint $fp)
   (if $joint
       (tf:every-copy-onto $s (tf:participants $matches ()) $fp)
       (if (== $matches ()) $fp
         (let ($a $more) (decons-atom $matches)
           (tf:takes-onto $s $more $joint (cons-atom (tf:triple take $s $a) $fp))))))

; The distinct atoms of the tuples, in order of first appearance.
(= (tf:participants $tuples $seen)
   (if (== $tuples ()) (tf:rev-onto $seen ())
     (let ($t $more) (decons-atom $tuples)
       (tf:participants $more (tf:add-new (cdr-atom $t) $seen)))))

(= (tf:add-new $atoms $seen)
   (if (== $atoms ()) $seen
     (let ($a $more) (decons-atom $atoms)
       (tf:add-new $more (if (> (tf:occurrences $a $seen) 0) $seen (cons-atom $a $seen))))))

(= (tf:every-copy-onto $s $atoms $fp)
   (if (== $atoms ()) $fp
     (let ($a $more) (decons-atom $atoms)
       (tf:every-copy-onto $s $more (tf:copies-onto $s $a (tf:stored $s $a) $fp)))))

(= (tf:copies-onto $s $a $n $fp)
   (if (<= $n 0) $fp
     (tf:copies-onto $s $a (- $n 1) (cons-atom (tf:triple take $s $a) $fp))))

; The joint matches whose take positions are distinct occurrences: no atom more
; often in the tuple than it is stored.
(= (tf:distinct-tuples $s $tuples)
   (if (== $tuples ()) ()
     (let ($t $more) (decons-atom $tuples)
       (let $tail (tf:distinct-tuples $s $more)
         (if (tf:fits $s (cdr-atom $t) (cdr-atom $t)) (cons-atom $t $tail) $tail)))))

(= (tf:fits $s $atoms $all)
   (if (== $atoms ()) True
     (let ($a $more) (decons-atom $atoms)
       (if (<= (tf:occurrences $a $all) (tf:stored $s $a)) (tf:fits $s $more $all) False))))

(= (tf:occurrences $a $xs)
   (if (== $xs ()) 0
     (let ($x $more) (decons-atom $xs)
       (let $n (tf:occurrences $a $more) (if (=alpha $x $a) (+ $n 1) $n)))))

(= (tf:absent $space $c $rest $fp $template $phase)
   (let (tf:at $_m $s $p) (tf:locate $space $c)
     (if (== (collapse (once (match $s $p found))) ())
         (tf:walk $space $rest (tf:asked tf:asked-absent $s $p $phase $fp) $template $phase)
         (empty))))

; The following tf:as identifies a guided access. Replay only a variant
; of the proposed row. Bind a copy so later matches cannot change the row.
(= (tf:match $space $c $rest $fp $template $phase)
   (let (tf:at $mode $s $p) (tf:locate $space $c)
     (if (tf:part-pattern $p)
         (tf:part-access $space $mode $s $p $rest $fp $template $phase)
       (let $guided (if (== $rest ()) False (== (tf:mode (car-atom $rest)) tf:as))
         (let $row (if $guided
                       (once (match $s $r (if (=alpha $r $p) $r (empty))))
                       (tf:row $s $p))
           (let $fp2 (cons-atom (tf:triple $mode $s $row) $fp)
             (tf:walk $space $rest $fp2 $template $phase)))))))

;; ---- parts ------------------------------------------------------------------------

; Whether the conjuncts take a part.  Such a firing makes its instances, as data, into
; the parts it takes, as a destination receives its atoms: its template is not
; protected for the caller.
(= (tf:takes-parts $cs)
   (if (== $cs ()) False
     (let ($c $more) (decons-atom $cs)
       (if (tf:takes-part $c) True (tf:takes-parts $more)))))

(= (tf:takes-part $c)
   (case (tf:mode $c)
     ((take (let (tf:at $_m $_s $p) (tf:locate-in $c) (tf:part-pattern $p)))
      (all (tf:takes-parts (tf:conjuncts (car-atom (cdr-atom $c)))))
      (once (tf:takes-parts (tf:conjuncts (car-atom (cdr-atom $c)))))
      ($_other False))))

; A pattern of parts: (part:match P) or (part:match P A) where the module part is
; imported, or a branch's (tf:part-at ATOM PATH M).
(= (tf:part-pattern $p)
   (if (== (tf:kind $p) Expression)
       (if (== $p ()) False
         (let $head (car-atom $p)
           (if (== (tf:kind $head) Symbol)
               (if (== $head part:match)
                   (if (is-member (size-atom $p) (2 3)) (== (__cetta_lib_part on) True) False)
                   (== $head tf:part-at))
               False)))
       False))

; (tf:at P A ADDRESSED) of (part:match P [A]): A, where it is not given, a variable of
; its own, and whether it is given.
(= (tf:part-operands $m)
   (if (== (size-atom $m) 3)
       (tf:at (car-atom (cdr-atom $m)) (car-atom (cdr-atom (cdr-atom $m))) True)
       (tf:at (car-atom (cdr-atom $m)) $_address False)))

; Whether a part holds no variable, asked of the host: a walk of the part here would
; evaluate a part that is a call, such as an equation's.
(= (tf:part-value $x) (__cetta_lib_part ground $x))

; Where A is given, the address binds the stored atom, which then holds no variable.
(= (tf:addressable $addressed $w) (if $addressed (tf:part-value $w) True))

(= (tf:part-access $space $mode $s $p $rest $fp $template $phase)
   (if (== (car-atom $p) tf:part-at)
       (tf:part-guided $space $mode $s $p $rest $fp $template $phase)
       (tf:part-walk $space $mode $s $p $rest $fp $template $phase)))

; Each part of each stored atom of S: P matched against the part, A against its
; address, one way: a part that holds a variable is not met (matching it would bind
; the variable), its own parts that hold none are, and with A given no part of an
; atom that holds one is.
(= (tf:part-walk $space $mode $s $m $rest $fp $template $phase)
   (let (tf:at $p $a $addressed) (tf:part-operands $m)
     (match $s $w
       (if (tf:addressable $addressed $w)
           (let $parts (__cetta_lib_part parts $w)
             (let ($path $part) (superpose $parts)
               (if (tf:part-value $part)
                   (let $p $part
                     (let $a ($w $path)
                       (tf:part-step $space $mode $s $w $path $rest $fp $template $phase)))
                   (empty))))
           (empty)))))

; The part its proposal met, in each stored atom that is that atom: alpha-equal to it,
; never one the atom would narrow by binding a variable it holds.
(= (tf:part-guided $space $mode $s $g $rest $fp $template $phase)
   (let ($_h $w0 $path $m) $g
     (let (tf:at $p $a $addressed) (tf:part-operands $m)
       (match $s $w
         (if (and (=alpha $w $w0) (tf:addressable $addressed $w0))
             (let $part (__cetta_lib_part at $w0 $path)
               (if (tf:part-value $part)
                   (let $p $part
                     (let $a ($w0 $path)
                       (tf:part-step $space $mode $s $w0 $path $rest $fp $template $phase)))
                   (empty)))
             (empty))))))

(= (tf:part-step $space $mode $s $w $path $rest $fp $template $phase)
   (let $use (if (== $mode take) tf:part-take tf:part-read)
     (tf:walk $space $rest (cons-atom (tf:triple $use $s ($w $path)) $fp) $template $phase)))

;; ---- validation -------------------------------------------------------------------
; The footprint of a candidate is its kernel's, then each firing's in firing order.

(= (tf:footprint $firings $acc)
   (if (== $firings ()) (tf:rev-onto $acc ())
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $fp $_i) $firing
         (tf:footprint $more (tf:append $fp $acc))))))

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
   (if (== $candidates ()) (empty)
     (let ($candidate $more) (decons-atom $candidates)
       (let $ok (collapse (tf:try-now $candidate))
         (if (== $ok ()) (tf:first-ok $more) (car-atom $ok))))))

; Ground footprint atoms that are pairwise distinct, each in its space.
(= (tf:distinct-ground $fp)
   (if (== (tf:vars $fp ()) ())
       (tf:no-adjacent-equal (sort-atom (tf:keys $fp)))
       False))

(= (tf:keys $fp)
   (if (== $fp ()) ()
     (let ($e $more) (decons-atom $fp)
       (let ($_mode $s $a) $e
         (let $tail (tf:keys $more) (cons-atom ($a $s) $tail))))))

(= (tf:no-adjacent-equal $xs)
   (if (== $xs ()) True
     (let ($x $more) (decons-atom $xs) (tf:no-adjacent-from $x $more))))

(= (tf:no-adjacent-from $x $xs)
   (if (== $xs ()) True
     (let ($y $more) (decons-atom $xs)
       (if (== $x $y) False (tf:no-adjacent-from $y $more)))))

; The count, for footprints that repeat an atom or hold variables.
(= (tf:count $entry $fp)
   (if (== $fp ()) 0
     (let ($e $more) (decons-atom $fp)
       (let $n (tf:count $entry $more)
         (if (=alpha $e $entry) (+ $n 1) $n)))))

(= (tf:stored $s $a)
   (size-atom (collapse (match $s $row (if (=alpha $a $row) found (empty))))))

(= (tf:valid $all $todo)
   (if (== $todo ()) True
     (let ($e $more) (decons-atom $todo)
       (if (tf:entry-valid $e $all) (tf:valid $all $more) False))))

(= (tf:entry-valid $e $all)
   (let ($mode $s $a) $e
     (if (== $mode take)
         (tf:copies-valid $s $a $all)
         (if (== $mode tf:part-take)
             (let ($w $_path) $a (tf:copies-valid $s $w $all))
             True))))

; W is stored in S with the copies ALL takes of it, whole and in the occurrences
; whose parts it takes, plus one where ALL also reads it, whole or a part of it.
(= (tf:copies-valid $s $w $all)
   (let $takes (tf:count (tf:triple take $s $w) $all)
     (let $edits (tf:occurrences-of (tf:edit-paths $s $w $all ()) ())
       (let $reads (+ (tf:count (tf:triple read $s $w) $all) (tf:part-reads $s $w $all))
         (>= (tf:stored $s $w) (+ (+ $takes $edits) (if (> $reads 0) 1 0)))))))

; An all reads every copy there is: of an atom that one of its firings reads, whole or
; a part of it, none is taken, however many are stored.
(= (tf:all-kept $firings $fp)
   (if (== $firings ()) True
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $reads $_i) $firing
         (if (tf:none-taken $reads $fp) (tf:all-kept $more $fp) False)))))

(= (tf:none-taken $reads $fp)
   (if (== $reads ()) True
     (let ($e $more) (decons-atom $reads)
       (let ($mode $s $a) $e
         (let $taken (case $mode
                       ((read (tf:is-taken $s $a $fp))
                        (tf:part-read (let ($w $_path) $a (tf:is-taken $s $w $fp)))
                        ($_other False)))
           (if $taken False (tf:none-taken $more $fp)))))))

(= (tf:is-taken $s $w $fp)
   (if (> (tf:count (tf:triple take $s $w) $fp) 0) True
       (not (== (tf:edit-paths $s $w $fp ()) ()))))

; The paths of ALL's takes of parts of W in S, in footprint order.
(= (tf:edit-paths $s $w $all $acc)
   (if (== $all ()) (tf:rev-onto $acc ())
     (let ($e $more) (decons-atom $all)
       (let ($mode $es $at) $e
         (if (and (== $mode tf:part-take) (=alpha $es $s))
             (let ($ew $path) $at
               (if (=alpha $ew $w)
                   (tf:edit-paths $s $w $more (cons-atom $path $acc))
                   (tf:edit-paths $s $w $more $acc)))
             (tf:edit-paths $s $w $more $acc))))))

; How many occurrences the PATHS are parts of: each joins the first group whose
; paths are all apart from it, GROUPS so far.
(= (tf:occurrences-of $paths $groups)
   (if (== $paths ()) (size-atom $groups)
     (let ($path $more) (decons-atom $paths)
       (tf:occurrences-of $more (tf:edit-join $groups none none $path none)))))

(= (tf:part-reads $s $w $all)
   (if (== $all ()) 0
     (let ($e $more) (decons-atom $all)
       (let ($mode $es $at) $e
         (let $n (tf:part-reads $s $w $more)
           (if (and (== $mode tf:part-read) (=alpha $es $s))
               (let ($ew $_path) $at (if (=alpha $ew $w) (+ $n 1) $n))
               $n))))))

; Whether two paths are apart: neither begins the other.
(= (tf:apart $p $q)
   (if (== $p ()) False
     (if (== $q ()) False
       (if (== (car-atom $p) (car-atom $q)) (tf:apart (cdr-atom $p) (cdr-atom $q)) True))))

(= (tf:all-apart $pairs $path)
   (if (== $pairs ()) True
     (let ($pair $more) (decons-atom $pairs)
       (let ($p $_m) $pair
         (if (tf:apart $p $path) (tf:all-apart $more $path) False)))))

(= (tf:valid-now $all $todo)
   (if (== $todo ()) True
     (let ($e $more) (decons-atom $todo)
       (if (tf:entry-valid-now $e $all) (tf:valid-now $all $more) False))))

(= (tf:entry-valid-now $e $all)
   (let ($mode $s $a) $e
     (case $mode
       ((take (tf:entry-valid $e $all))
        (tf:part-take (tf:entry-valid $e $all))
        (read (> (tf:stored $s $a) 0))
        (tf:part-read (let ($w $_path) $a (> (tf:stored $s $w) 0)))
        (tf:asked-absent (== (collapse (once (match $s $a found))) ()))
        (tf:asked-unique (== (size-atom (collapse (match $s $a found))) 1))
        (tf:asked-collect (let ($p $m $found) $a
            (let (tf:collection $now $_rows) (tf:collected $s $p $m) (=alpha $now $found))))
        ($_other True)))))

;; ---- the commit -------------------------------------------------------------------

; The commit: the takes, then, for a firing into a space, the atoms it makes there.
; INTO is tf:caller or (tf:into COMMA DESTINATION).  A take clears its atom's
; matching occurrences and stores back the copies the firing keeps.  The takes and the
; makes commit together or not at all.  Every write is asked of the host first
; (tf:admit): a refusal it answers is the firing's answer, one it raises is raised,
; and nothing has been written.
(= (tf:commit (tf:ok $distinct $fp $firings) $into $template)
   (let $groups (if $distinct (tf:takes-of $fp) (tf:groups-of $fp $fp ()))
     (let $instances (tf:firing-instances $firings)
       (let $edits (tf:edits $fp $instances $into $template)
         (let $edit-refusal (tf:admit-edits $edits $template)
           (if (tf:refused $edit-refusal) $edit-refusal
             (let $refusal (tf:admit $groups $instances $into)
               (if (tf:refused $refusal) $refusal
                   (tf:apply $groups $instances $into $edits $template)))))))))

; The firing's edits, (S W PAIRS) each: its takes of parts, in footprint order, filled
; one each by the atoms it makes, PAIRS each part's (PATH MADE), grouped into the
; occurrences they are in.  The firing is refused where the atoms it makes do not fill
; them, or it has a destination.
(= (tf:edits $fp $instances $into $template)
   (let $parts (tf:part-takes $fp)
     (if (== $parts ()) ()
       (if (== $into tf:caller)
           (let $made (tf:split (tf:comma $template) $instances)
             (let $k (size-atom $parts)
               (let $n (size-atom $made)
                 (if (== $n $k)
                     (tf:edit-groups $parts $made ())
                     (__cetta_lib_part refuse $template (PartTakesMakes $k $n))))))
           (__cetta_lib_part refuse $template PartTakeIntoDestination)))))

(= (tf:part-takes $fp)
   (if (== $fp ()) ()
     (let ($e $more) (decons-atom $fp)
       (let ($mode $_s $_a) $e
         (let $tail (tf:part-takes $more)
           (if (== $mode tf:part-take) (cons-atom $e $tail) $tail))))))

; PARTS, each (tf:part-take S (W PATH)), paired in order with MADE and joined to
; GROUPS.
(= (tf:edit-groups $parts $made $groups)
   (if (== $parts ()) $groups
     (let ($e $more) (decons-atom $parts)
       (let ($m $made2) (decons-atom $made)
         (let ($_use $s ($w $path)) $e
           (tf:edit-groups $more $made2 (tf:edit-join $groups $s $w $path $m)))))))

; GROUPS, each (S W PAIRS), with (PATH M) joined to the first group of W in S whose
; paths are all apart from PATH, or to a new group last.
(= (tf:edit-join $groups $s $w $path $m)
   (if (== $groups ())
       (cons-atom (tf:triple $s $w (cons-atom ($path $m) ())) ())
       (let ($g $rest) (decons-atom $groups)
         (let ($gs $gw $pairs) $g
           (if (and (=alpha $gs $s) (and (=alpha $gw $w) (tf:all-apart $pairs $path)))
               (cons-atom (tf:triple $gs $gw (tf:append $pairs (cons-atom ($path $m) ()))) $rest)
               (cons-atom $g (tf:edit-join $rest $s $w $path $m)))))))

; W with each (PATH MADE) of PAIRS made, the paths being apart.
(= (tf:edited $w $pairs)
   (if (== $pairs ()) $w
     (let ($pair $more) (decons-atom $pairs)
       (let ($path $m) $pair
         (tf:edited (__cetta_lib_part replace $w $path $m) $more)))))

; Each edit's writes asked first: the take of its atom and the make of its version,
; alone and as the space will hold it; then whether each has an occurrence of its
; own space to be written in, and its batch applies there.
(= (tf:admit-edits $groups $template)
   (let $each (tf:admit-each-edit $groups)
     (if (tf:refused $each) $each
       (if (== $groups ()) ()
         (let $where (__cetta_lib_part admit-edits (tf:edit-list $groups ()))
           (if (== $where ()) () (__cetta_lib_part refuse $template $where)))))))

(= (tf:admit-each-edit $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tf:edited $w $pairs)
           (let $taken (__cetta_lib_transform_admit remove-atom $s $w)
             (if (tf:refused $taken) $taken
               (let $made (__cetta_lib_transform_admit add-atom $s $v)
                 (if (tf:refused $made) $made
                   (let $question (cons-atom (cons-atom $v ()) (cons-atom (cons-atom ($s $w) ()) ()))
                     (let $together (__cetta_lib_transform_admit add-atoms $s $question)
                       (if (tf:refused $together) $together (tf:admit-each-edit $more)))))))))))))

; The edits written, after the takes: each (S W SKIP PAIRS), SKIP the edits of W in S
; before it that left W as it was, whose occurrences the write passes over.  One the
; space refuses undoes the edits before it, stores back what the takes took, and is
; raised.
(= (tf:edit-all $groups $done $template)
   (if (== $groups ()) ()
     (let $answer (__cetta_lib_part edit-all (tf:edit-list $groups ()))
       (if (== $answer ()) ()
         (let $_back (tf:put-back $done)
           (__cetta_lib_part refuse $template $answer))))))

(= (tf:edit-list $groups $done)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tf:edited $w $pairs)
           (let $skip (tf:unchanged-before $done $s $w)
             (cons-atom ($s $w $skip $pairs)
                        (tf:edit-list $more (cons-atom ($s $w $v) $done)))))))))

(= (tf:unchanged-before $done $s $w)
   (if (== $done ()) 0
     (let ($d $more) (decons-atom $done)
       (let ($ds $dw $dv) $d
         (let $n (tf:unchanged-before $more $s $w)
           (if (and (=alpha $ds $s) (and (=alpha $dw $w) (=alpha $dv $w))) (+ $n 1) $n))))))

; The first refusal among the commit's writes, asked before any is made: each atom
; it makes in a destination space, in the order it makes them, then those atoms
; together, as the destination will hold them when each is made (a map refuses a
; key another atom then holds), then each atom it takes, in the order it takes
; them.  The host answers () for a write it admits and the Error the write would
; answer for one it refuses, or raises it as the write would; a host without the
; question leaves the call as it is, which is no refusal.
; The atom asked about is data, as add-atom stores its argument: it is not evaluated.
(: __cetta_lib_transform_admit (-> Atom Atom Atom Atom))
(= (tf:admit $groups $instances tf:caller) (tf:admit-takes $groups))
(= (tf:admit $groups $instances (tf:into $comma $destination))
   (let $made (tf:split $comma $instances)
     (let $refusal (tf:admit-makes $destination $made)
       (if (tf:refused $refusal) $refusal
         (let $together (tf:admit-together $destination $made $groups)
           (if (tf:refused $together) $together (tf:admit-takes $groups)))))))

; The makes together, the takes' atoms with the spaces they leave, each (FROM ATOM).
(= (tf:admit-together $d $made $groups)
   (let $question (cons-atom $made (cons-atom (tf:taken-from $groups) ()))
     (__cetta_lib_transform_admit add-atoms $d $question)))

(= (tf:taken-from $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (cons-atom (cons-atom $s (cons-atom $a ())) (tf:taken-from $more))))))

(= (tf:admit-makes $d $atoms)
   (if (== $atoms ()) ()
     (let ($i $more) (decons-atom $atoms)
       (let $answer (__cetta_lib_transform_admit add-atom $d $i)
         (if (tf:refused $answer) $answer (tf:admit-makes $d $more))))))

(= (tf:admit-takes $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (let $answer (__cetta_lib_transform_admit remove-atom $s $a)
           (if (tf:refused $answer) $answer (tf:admit-takes $more)))))))

; A distinct footprint's takes, in footprint order: one copy of each.
(= (tf:takes-of $fp)
   (if (== $fp ()) ()
     (let ($e $more) (decons-atom $fp)
       (let ($mode $s $a) $e
         (if (== $mode take)
             (cons-atom (tf:triple $s $a 1) (tf:takes-of $more))
             (tf:takes-of $more))))))

; Any other footprint's takes: each distinct taken atom, in footprint order, with
; the number of copies the firing takes.
(= (tf:groups-of $all $todo $done)
   (if (== $todo ()) ()
     (let ($e $more) (decons-atom $todo)
       (let ($mode $s $a) $e
         (if (and (== $mode take) (== (tf:count $e $done) 0))
             (cons-atom (tf:triple $s $a (tf:count $e $all))
                        (tf:groups-of $all $more (cons-atom $e $done)))
             (tf:groups-of $all $more $done))))))

; A refusal while restoring a neighbour must roll back the removal and
; earlier takes. The existing edit and destination protocols undo their
; own writes and put the taken groups back on refusal.
(= (tf:apply $groups $instances $into $edits $template)
   (let $taken (if (== $groups ()) () (transaction (tf:take-all $groups ())))
     (let $_edited (tf:edit-all $edits $taken $template) (tf:made $instances $into $taken))))

(= (tf:take-all $groups $done)
   (if (== $groups ()) $done
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (let $_taken (tf:take-copies $s $a $n)
           (tf:take-all $more (cons-atom $g $done)))))))

(= (tf:refused $answer)
   (case $answer (((Error $type $context) True) ((Error $other) True) ($_value False))))

; The copies each group of DONE took, stored back.
(= (tf:put-back $done)
   (if (== $done ()) ()
     (let ($g $more) (decons-atom $done)
       (let ($s $a $n) $g
         (let $_back (tf:store-back $s $a $n) (tf:put-back $more))))))

(= (tf:made $instances tf:caller $taken) (tf:fired $instances))
(= (tf:made $instances (tf:into $comma $destination) $taken)
   (tf:make-all $destination (tf:split $comma $instances) () $taken))

; Each of ATOMS added to D in turn, the host asked first what each addition does in D
; (tf:makes): a refusal it answers stores back the copies TAKEN took and is the answer,
; nothing added.  MADE those added, newest first, each with what its addition does.
; An addition that raises a refusal takes back exactly what the additions before it
; did, newest first, stores back the copies TAKEN took, and is asked again; otherwise
; the answer is how many were added.
(= (tf:make-all $d $atoms $made $taken)
   (let $effects (tf:makes $d $atoms)
     (if (tf:refused $effects)
         (let $_back (tf:put-back $taken) $effects)
         (tf:make-each $d $atoms $effects $made $taken))))

; What adding ATOMS to D in turn does with each, (EFFECT ...): adds, holds (D, a map or
; a set, holds it already), or (displaces ATOM) (a map's replace puts it in the place
; of ATOM); () where each adds, and where the host leaves the question unanswered; the
; refusal the host answers or raises where it refuses one.
(= (tf:makes $d $atoms)
   (let $question (cons-atom $atoms (cons-atom () ()))
     (tf:makes-of (catch (__cetta_lib_transform_admit add-atoms $d $question)))))

(= (tf:makes-of $answer)
   (if (tf:refused $answer) $answer
     (if (== (get-metatype $answer) Expression)
         (if (== $answer ()) ()
           (let ($head $effects) (decons-atom $answer)
             (if (== $head makes) $effects ())))
         ())))

(= (tf:make-each $d $atoms $effects $made $taken)
   (if (== $atoms ()) (size-atom $made)
     (let ($i $more) (decons-atom $atoms)
       (let ($e $later) (tf:next-make $effects)
         (if (tf:refused (catch (add-atom $d $i)))
             (let $_unmade (tf:unmake $d $made)
               (let $_back (tf:put-back $taken) (add-atom $d $i)))
             (tf:make-each $d $more $later (cons-atom ($i $e) $made) $taken))))))

(= (tf:next-make $effects)
   (if (== $effects ()) (adds ()) (decons-atom $effects)))

; Each (ATOM EFFECT) of MADE taken back from D: one copy of an atom the addition added
; removed (its matching occurrences cleared, all but one stored back), one D held
; already kept, and the atom it displaced put back, which takes its place again.
(= (tf:unmake $d $made)
   (if (== $made ()) ()
     (let ($m $more) (decons-atom $made)
       (let ($i $e) $m
         (let $_u (tf:unmake-one $d $i $e) (tf:unmake $d $more))))))

(= (tf:unmake-one $d $i $e)
   (case $e
     ((holds ())
      ((displaces $x) (add-atom $d $x))
      ($_adds (tf:take-copies $d $i 1)))))

(= (tf:store-back $s $a $n)
   (if (<= $n 0) ()
     (let $_x (add-atom $s $a) (tf:store-back $s $a (- $n 1)))))

(= (tf:firing-instances $firings)
   (if (== $firings ()) ()
     (let ($firing $more) (decons-atom $firings)
       (let (tf:firing $_f $instance) $firing
         (let $tail (tf:firing-instances $more) (cons-atom $instance $tail))))))

;; ---- routing ----------------------------------------------------------------------

; The instances of a firing: a template (, t1 ... tn) gives the n parts of each, any
; other template its instances whole.  The template's own syntax decides, read before
; the firing binds its variables; a value a source bound to a comma expression stays
; one instance.  COMMA is that reading.
(= (tf:split $comma $instances)
   (if $comma (tf:parts-of $instances) $instances))

(= (tf:parts-of $instances)
   (if (== $instances ()) ()
     (let ($i $more) (decons-atom $instances)
       (let $tail (tf:parts-of $more) (tf:append (cdr-atom $i) $tail)))))

(= (tf:route $comma $instances $destination)
   (let $all (tf:split $comma $instances)
     (if (== $destination tf:caller)
         (let $instance (superpose $all) (eval $instance))
         (let $instance (superpose $all) (reduce ($destination $instance))))))

; remove-atom clears every unifying row. Save those rows before the
; write and put back all but N variants of A, in their original forms.
(= (tf:take-copies $s $a $n)
   (let $rows (collapse (let $p (copy_term $a) (tf:row $s $p)))
     (let True (remove-atom $s $a)
       (tf:keep-others $s $a $n $rows))))

(= (tf:keep-others $s $a $n $rows)
   (if (== $rows ()) (if (== $n 0) () (empty))
     (let ($row $more) (decons-atom $rows)
       (if (and (> $n 0) (=alpha $a $row))
           (tf:keep-others $s $a (- $n 1) $more)
           (let $_kept (add-atom $s $row) (tf:keep-others $s $a $n $more))))))
