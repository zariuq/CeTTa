; One general transform over spaces: its specification, written in ordinary MeTTa.
;
; Each definition here gives the authored reference for transform.
; Under first-firing demand, select the first firing's packet before running
; its templates. In this written model tfs:run-first takes that demand
; explicitly. Returning a call to it, or binding its result and returning
; the binding unchanged, leaves the selected firing the same. A packet that
; answers nothing leaves tfs:run-first without an answer, so an enclosing
; once goes on to its other alternatives.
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
; `all`, the first extension that holds fires alone.  An enclosing PeTTa `once`
; requests the first firing from a returned transform with takes or a destination
; space, and keeps the first answer from its packet; when the packet answers
; nothing, the `once` goes on to its other alternatives. A `once` among the
; sources fires one extension in each branch.
; A footprint
; validates when each taken atom is stored with at least the multiplicity the firing
; takes, plus one more copy when the firing also reads that atom.  A read-mode
; `collect` is a condition on the store before the commit and keeps nothing, so a
; rule may take what its condition counted.  The commit removes the takes and then
; routes the instances.  Nothing runs between validation and the commit.  A
; candidate is validated against the store as the code of the firing's walk left it:
; every atom it reads is still stored, and every absence, unique and collection it
; asked answers as it did.  A firing commits its takes, and the atoms it makes in a
; destination space, together or not at all.  Each write is asked of the host before
; the first is made: a host that can say what add-atom or remove-atom would refuse
; without writing (CeTTa, by __cetta_lib_transform_admit) answers or raises that
; refusal, and the firing then changes nothing, every occurrence in its position.  A
; refusal during the takes rolls them back together. The destination
; restores the rows the firing took if an addition raises a refusal.
;
; Parts.  Where the module part is imported (lib/part.metta), a read or take of
; (part:match P) or (part:match P A) reads parts: P matched at every part of each
; stored atom, at every path, the atom itself first, in preorder, and A with the
; address (ATOM PATH).  The match is one way: a stored variable is never bound, so a
; part that holds a variable is not met, and with A given no part of an atom that
; holds one is.  Its footprint entry is (tf:part-read S (ATOM PATH)) or
; (tf:part-take S (ATOM PATH)).  A read of a part reads its atom.  A take of a part
; replaces it where it stands by an atom the firing makes: the atoms the firing makes
; fill its takes of parts one each, in footprint order, as data, and a firing whose
; numbers differ, or that has a destination, raises an Error.  The parts taken from
; equal atoms are parts of as few occurrences as their paths allow, each joining the
; first whose parts are all apart from it; each occurrence is one take of its atom,
; and is edited at the commit, after the takes, its write asked first as a take of
; the atom and a make of its new version.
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
; runs its branches in threads (SWI-PeTTa), !(tf:atomic!) makes the commit a
; critical section of the host: a firing's reads and takes are validated, its
; takes are removed and its instances are routed into a destination space with no
; other commit in between.  Its conditions (absence, counts, collections) are asked
; again there; its lets are as of its walk, which runs before and may run code.

;; ---- the operation ----------------------------------------------------------------

(: transform (-> Atom Atom Atom %Undefined%))
(: transform (-> Atom Atom Atom Atom %Undefined%))
(= (transform $space $sources $template) (tfs:run $space $sources $template tfs:caller))
(= (transform $space $sources $template $destination)
   (tfs:run $space $sources $template $destination))

(: tfs:run (-> Atom Atom Atom Atom %Undefined%))
(= (tfs:run $space $sources $template $destination)
   (tfs:run-demand $space $sources $template $destination tfs:stream))

(: tfs:run-first (-> Atom Atom Atom Atom %Undefined%))
(= (tfs:run-first $space $sources $template $destination)
   (tfs:run-demand $space $sources $template $destination tfs:first-firing))

(= (tfs:run-demand $space $sources $template $destination $demand)
   (let $plain (tfs:normalize (tfs:conjuncts $sources))
     (let $vars (tfs:source-vars $plain ())
       (let $conjuncts (tfs:protect-lets $vars $plain)
         (let $instance (if (and (== $destination tfs:caller) (not (tfs:takes-parts $plain)))
                            (tfs:protect-template $vars $template) $template)
           (let $comma (tfs:comma $instance)
             (if (== $demand tfs:first-firing)
                 (let $packet (once (tfs:fire-packet $space $conjuncts $instance $destination))
                   (once (tfs:deliver $packet $comma $destination)))
                 (let $packet (tfs:fire-packet $space $conjuncts $instance $destination)
                   (tfs:deliver $packet $comma $destination)))))))))

; A successful firing lends one packet, including a packet with no instances.
; Only the stored prefix is listed at entry. The first call and all
; dependent patterns run when this prefix is visited. Each complete
; match before once/all supplies its own group of alternatives.
(= (tfs:prefix $cs)
   (if (== $cs ()) ()
     (let ($c $rest) (decons-atom $cs)
       (if (is-member (tfs:mode $c) (all once let)) ()
           (cons-atom $c (tfs:prefix $rest))))))

(= (tfs:groups $space $cs $fp $template)
   (if (if (== $cs ()) True (is-member (tfs:mode (car-atom $cs)) (all once)))
       (let $rows (collapse (tfs:walk $space $cs $fp $template tfs:kernel))
         (tfs:choices $rows))
       (let ($c $rest) (decons-atom $cs)
         (tfs:conjunct $space $c $rest $fp $template tfs:branches))))

(= (tfs:visit $space $cs $template $destination)
   (let $into (if (is-space $destination) (tfs:into (tfs:comma $template) $destination) tfs:caller)
     (let $groups (collapse (tfs:walk $space $cs () $template tfs:branches))
       (let (tfs:choices $rows) (superpose $groups)
         (if (tfs:atomic?)
             (with_mutex tfs:commit (tfs:commit-first $rows $into $template))
             (tfs:commit-first $rows $into $template))))))

(= (tfs:fire-packet $space $conjuncts $instance $destination)
   (let $matches (tfs:proposals $space (tfs:prefix $conjuncts) $instance)
     (let (tfs:kmatch $guide) (superpose $matches)
       (let $kc (tfs:guided $conjuncts $guide)
         (tfs:visit $space $kc $instance $destination)))))

(= (tfs:deliver (tfs:counted $count) $comma $destination) $count)
(= (tfs:deliver (tfs:fired $instances) $comma $destination)
   (tfs:route $comma $instances $destination))

; The explicit proposal operation lists the matches for its input, each
; as (tfs:kmatch GUIDE). The guide records matched atoms and the selected
; let answers in conjunct order. Each becomes one branch.
(= (tfs:proposals $space $conjuncts $template)
   (collapse (tfs:walk $space $conjuncts () $template tfs:propose)))

; A branch's sources: the original conjuncts, each kernel read or take of a pattern
; P whose proposal matched the atom A becoming that access of A with (tf:as P A), and
; a kernel unique followed by (tf:as P A). A kernel let becomes
; (tf:let-first CHOICE P CODE SOURCE), carrying its selection to the live
; evaluation of CODE. The other conditions retain their free variables.
(= (tfs:guided $cs $guide)
   (if (== $cs ()) ()
     (let ($c $rest) (decons-atom $cs)
       (let $mode (tfs:mode $c)
         (if (is-member $mode (all once)) $cs
           (if (is-member $mode (absent collect))
               (let $more (tfs:guided $rest $guide) (cons-atom $c $more))
             (if (and (== $mode let) (== $guide ())) $cs
             (if (== $mode let)
               (let ($e $guide2) (decons-atom $guide)
                 (let ($_l $pattern $expression) (tfs:parts $c)
                   (let $source (tfs:let-source $c $expression)
                     (let $again (cons-atom tf:let-first
                                   (cons-atom $e (tfs:triple $pattern $expression $source)))
                       (let $more (tfs:guided $rest $guide2) (cons-atom $again $more))))))
               (let (tfs:at $_m $_s $p) (tfs:locate-in $c)
                 (if (and (not (== $mode unique)) (tfs:part-pattern $p))
                     ; a part: the stored atom and the path its proposal met
                     (let ($e $guide2) (decons-atom $guide)
                       (let ($use $s ($w $path)) $e
                         (let $word (if (== $use tf:part-take) take read)
                           (let $guided (cons-atom tf:part-at (cons-atom $w (cons-atom $path (cons-atom $p ()))))
                             (let $more (tfs:guided $rest $guide2)
                               (cons-atom (tfs:triple $word $s $guided) $more))))))
                 (if (and (== $mode unique) (tfs:comma $p))
                     ; a unique joint match: one guide entry per part, bound as the tuple
                     (let (tfs:taken $atoms $guide2) (tfs:take-guide (- (size-atom $p) 1) $guide ())
                       (let $as (tfs:triple tf:as $p (cons-atom , $atoms))
                         (let $more (tfs:guided $rest $guide2) (cons-atom $c (cons-atom $as $more)))))
                     (let ($e $guide2) (decons-atom $guide)
                       (let ($use $s $a) $e
                         (let $as (tfs:triple tf:as $p $a)
                           (let $more (tfs:guided $rest $guide2)
                             (if (== $mode unique)
                                 (cons-atom $c (cons-atom $as $more))
                                 (let $access (tfs:triple $use $s $a)
                                   (cons-atom $access (cons-atom $as $more)))))))))))))))))))

; The atoms of the next N guide entries, and the guide after them.
(= (tfs:take-guide $n $guide $acc)
   (if (== $n 0) (tfs:taken (tfs:reverse $acc ()) $guide)
     (let ($e $more) (decons-atom $guide)
       (let ($_use $_s $a) $e
         (tfs:take-guide (- $n 1) $more (cons-atom $a $acc))))))

(= (tfs:reverse $xs $acc)
   (if (== $xs ()) $acc
     (let ($x $more) (decons-atom $xs) (tfs:reverse $more (cons-atom $x $acc)))))

; The pattern of a read, take or unique conjunct, without resolving its space.
(= (tfs:locate-in $c)
   (let $mode (tfs:mode $c)
     (if (== $mode tfs:plain) (tfs:at read none $c)
       (if (== $mode unique) (tfs:locate-in (car-atom (cdr-atom $c)))
         (if (== (size-atom $c) 3)
             (let ($_m $_s $p) (tfs:parts $c) (tfs:at $mode none $p))
             (tfs:at $mode none (car-atom (cdr-atom $c))))))))

; One firing: propose every candidate, commit the first whose footprint validates and
; answer (tfs:fired INSTANCES), one instance per firing, in firing order.
(= (tfs:fire $space $conjuncts $template)
   (let $candidates (collapse (tfs:walk $space $conjuncts () $template tfs:kernel))
     (if (tfs:atomic?)
         (with_mutex tf:commit (tfs:commit-first $candidates tfs:caller $template))
         (tfs:commit-first $candidates tfs:caller $template))))

(= (tf:atomic!) (add-atom &self (tf:atomic)))
(= (tfs:atomic?) (not (== (collapse (match &self (tf:atomic) on)) ())))

; The same firing into a destination space: its instances are added after the commit
; and the answer is how many.
(= (tfs:fire-into $space $conjuncts $template $destination)
   (let $into (tfs:into (tfs:comma $template) $destination)
     (let $candidates (collapse (tfs:walk $space $conjuncts () $template tfs:kernel))
       (if (tfs:atomic?)
           (with_mutex tf:commit (tfs:commit-first $candidates $into $template))
           (tfs:commit-first $candidates $into $template)))))

;; ---- code and data ----------------------------------------------------------------
; The variables the sources can bind: those of their patterns, collections and `let`
; patterns.  Only these are quoted in code; a variable the code binds itself, such as
; a lambda's, stays as written.

(= (tfs:source-vars $cs $acc)
   (if (== $cs ()) $acc
     (let ($c $more) (decons-atom $cs)
       (tfs:source-vars $more (tfs:conjunct-vars $c $acc)))))

; The kind of a term.  A value the host holds that is no atom of the data
; model, such as the partial application (+ 1) once evaluated, has no metatype;
; it is a leaf: it holds no variable to bind and no part to match.
(= (tfs:kind $term)
   (case (get-metatype $term) (($kind $kind) (Empty tfs:opaque))))

(= (tfs:conjunct-vars $c $acc)
   (case (tfs:mode $c)
     ((let (let ($l $pattern $expression) (tfs:parts $c) (tfs:vars $pattern $acc)))
      (all (tfs:source-vars (tfs:conjuncts (car-atom (cdr-atom $c))) $acc))
      (once (tfs:source-vars (tfs:conjuncts (car-atom (cdr-atom $c))) $acc))
      ($_other (tfs:vars $c $acc)))))

(= (tfs:vars $e $acc)
   (case (tfs:kind $e)
     ((Variable (if (tfs:holds $acc $e) $acc (cons-atom $e $acc)))
      (Expression (tfs:vars-each $e $acc))
      (Empty $acc)
      ($_other $acc))))

(= (tfs:vars-each $xs $acc)
   (if (== $xs ()) $acc
     (let ($x $more) (decons-atom $xs)
       (tfs:vars-each $more (tfs:vars $x $acc)))))

(= (tfs:holds $vars $v)
   (if (== $vars ()) False
     (let ($w $more) (decons-atom $vars)
       (if (== $w $v) True (tfs:holds $more $v)))))

(= (tfs:code-uses $vars $e)
   ; A compiled callable may have no metatype answer. It is a held value,
   ; not expression syntax whose internals the library may rename.
   (case (tfs:kind $e)
     ((Variable (tfs:holds $vars $e))
      (Expression (tfs:code-uses-each $vars $e))
      (Empty False)
      ($_other False))))

(= (tfs:code-uses-each $vars $xs)
   (if (== $xs ()) False
     (let ($x $more) (decons-atom $xs)
       (if (tfs:code-uses $vars $x) True (tfs:code-uses-each $vars $more)))))

; A private variable is created by an ordinary clause activation.
(= (tfs:fresh-variable) (tfs:fresh $private))
(= (tfs:private-mapping $vars)
   (if (== $vars ()) ()
     (let ($source $more) (decons-atom $vars)
       (let (tfs:fresh $private) (tfs:fresh-variable)
         (let $entry (tfs:triple tfs:renaming $source $private)
           (cons-atom $entry (tfs:private-mapping $more)))))))
(= (tfs:renamed-variable $mapping $variable)
   (if (== $mapping ()) $variable
     (let ($entry $more) (decons-atom $mapping)
       (let ($_tag $source $private) (tfs:parts $entry)
         (if (== $source $variable) $private
             (tfs:renamed-variable $more $variable))))))
(= (tfs:rename-code $mapping $expression)
   (case (tfs:kind $expression)
     ((Variable (tfs:renamed-variable $mapping $expression))
      (Expression (tfs:rename-code-each $mapping $expression))
      (Empty $expression)
      ($_other $expression))))
(= (tfs:rename-code-each $mapping $expressions)
   (if (== $expressions ()) ()
     (let ($one $more) (decons-atom $expressions)
       (let $renamed (tfs:rename-code $mapping $one)
         (cons-atom $renamed (tfs:rename-code-each $mapping $more))))))
(= (tfs:bind-code $mapping $body)
   (if (== $mapping ()) $body
     (let ($entry $more) (decons-atom $mapping)
       (let ($_tag $source $private) (tfs:parts $entry)
         (let $tail (tfs:bind-code $more $body)
           (let $value (cons-atom quote (cons-atom $source ()))
             (cons-atom let (cons-atom $private
               (cons-atom $value (cons-atom $tail ()))))))))))
(= (tfs:protect-code $vars $expression)
   (if (tfs:code-uses $vars $expression)
       (let $mapping (tfs:private-mapping $vars)
         (let $body (tfs:rename-code $mapping $expression)
           (tfs:bind-code $mapping $body)))
       $expression))

(= (tfs:protect-template $vars $template)
   (if (tfs:comma $template)
       (cons-atom , (tfs:protect-templates $vars (cdr-atom $template)))
       (tfs:protect-code $vars $template)))

(= (tfs:protect-templates $vars $templates)
   (if (== $templates ()) ()
     (let ($one $more) (decons-atom $templates)
       (let $code (tfs:protect-code $vars $one)
         (cons-atom $code (tfs:protect-templates $vars $more))))))

(= (tfs:protect-lets $vars $cs)
   (if (== $cs ()) ()
     (let ($c $more) (decons-atom $cs)
       (let $pc (tfs:protect-conjunct $vars $c)
         (let $pmore (tfs:protect-lets $vars $more) (cons-atom $pc $pmore))))))

; A compound left operand can be a question with several solutions.
; Ask the ordinary PeTTa let for the joint bindings of both operands.
(= (tfs:prepare-let $vars $l $p $e)
   (if (and (== (tfs:kind $p) Expression) (not (== $p ())))
       (tfs:protect-let $vars $l True (cons-atom $l (tfs:triple $p $e True)))
       (tfs:protect-let $vars $l $p $e)))

(= (tfs:protect-let $vars $l $p $e)
   (let $pe (tfs:protect-code $vars $e)
     (if (== $pe $e) (tfs:triple $l $p $pe)
         (cons-atom $l (tfs:triple $p $pe $e)))))

(= (tfs:protect-conjunct $vars $c)
   (case (tfs:mode $c)
     ((let (let ($l $pattern $expression) (tfs:parts $c)
             (tfs:prepare-let $vars $l $pattern $expression)))
      (all (let $inner (tfs:protect-lets $vars (tfs:conjuncts (car-atom (cdr-atom $c))))
               (let $wrapped (cons-atom , $inner) (cons-atom all (cons-atom $wrapped ())))))
      (once (let $inner (tfs:protect-lets $vars (tfs:conjuncts (car-atom (cdr-atom $c))))
                (let $wrapped (cons-atom , $inner) (cons-atom once (cons-atom $wrapped ())))))
      ($_other $c))))

;; ---- conjuncts --------------------------------------------------------------------

; ',' is conjunction where a query is read and a constructor where data is.  Reading
; the sources splices a conjunction nested in the conjunction, and a read or take of
; a pattern headed by ',' (an access of each part, in the conjunct's space), into the
; conjunction they sit in; all and once bodies are read the same way.  absent,
; unique and collect read a pattern headed by ',' as a query over its joint matches.
; Templates, let patterns and values, and the atoms a branch accesses exactly are data.
(= (tfs:normalize $cs)
   (if (== $cs ()) ()
     (let ($c $more) (decons-atom $cs)
       (let $head (tfs:normal-conjunct $c)
         (let $tail (tfs:normalize $more) (tfs:append $head $tail))))))

(= (tfs:normal-conjunct $c)
   (if (tfs:comma $c) (tfs:normalize (cdr-atom $c))
     (let $mode (tfs:mode $c)
       (if (is-member $mode (read take))
           (let (tfs:at $_m $_s $p) (tfs:locate-in $c)
             (if (tfs:comma $p)
                 (tfs:normalize (tfs:accesses $c (cdr-atom $p)))
                 (cons-atom $c ())))
           (if (is-member $mode (all once))
               (let $body (tfs:normalize (tfs:conjuncts (car-atom (cdr-atom $c))))
                 (let $wrapped (if (== $body ()) () (cons-atom , $body))
                   (cons-atom (cons-atom $mode (cons-atom $wrapped ())) ())))
               (cons-atom $c ()))))))

; The conjunct's access of each part: (read p1) ..., or (read S p1) ...
(= (tfs:accesses $c $parts)
   (if (== $parts ()) ()
     (let ($p $more) (decons-atom $parts)
       (let $one (if (== (size-atom $c) 3)
                     (tfs:triple (car-atom $c) (car-atom (cdr-atom $c)) $p)
                     (cons-atom (car-atom $c) (cons-atom $p ())))
         (let $tail (tfs:accesses $c $more) (cons-atom $one $tail))))))

(= (tfs:comma $x)
   (if (== (tfs:kind $x) Expression)
       (if (== $x ()) False (== (car-atom $x) ,))
       False))

(= (tfs:conjuncts $sources)
   (if (== $sources ()) ()
     (if (tfs:comma $sources) (cdr-atom $sources) (cons-atom $sources ()))))

(= (tfs:mode $c)
   (if (== (tfs:kind $c) Expression)
       (if (== $c ()) tfs:plain
         (let $head (car-atom $c)
           (if (== (tfs:kind $head) Variable) tfs:plain
             (if (is-member $head (read take absent unique collect all once let tf:as tf:let-first)) $head tfs:plain))))
       tfs:plain))

; (read|take|absent [S] p) as (tfs:at mode S p); a plain pattern reads from SPACE.
(= (tfs:locate $space $c)
   (let $mode (tfs:mode $c)
     (if (== $mode tfs:plain) (tfs:at read $space $c)
       (if (== (size-atom $c) 3)
           (let ($_m $s $p) (tfs:parts $c) (tfs:at $mode $s $p))
           (tfs:at $mode $space (car-atom (cdr-atom $c)))))))

(= (tfs:parts $c)
   (let ($head $args) (decons-atom $c)
     (let ($a $more) (decons-atom $args)
       (let $b (car-atom $more) (tfs:triple $head $a $b)))))

(= (tfs:triple $a $b $c) (cons-atom $a (cons-atom $b (cons-atom $c ()))))

(= (tfs:append $xs $ys)
   (if (== $xs ()) $ys
     (let ($x $more) (decons-atom $xs)
       (let $tail (tfs:append $more $ys) (cons-atom $x $tail)))))

(= (tfs:snoc $xs $x) (tfs:append $xs (cons-atom $x ())))

;; ---- proposing firings ------------------------------------------------------------
; A footprint lists (read S a) and (take S a) for the matched atoms a, in conjunct
; order.  The kernel phase yields candidates (tfs:cand FOOTPRINT FIRINGS) and an
; extension yields firings (tfs:firing FOOTPRINT INSTANCE).

(= (tfs:walk $space $cs $fp $template $phase)
   (if (== $phase tfs:branches)
       (tfs:groups $space $cs $fp $template)
     (if (== $cs ())
         (tfs:finish $fp $template $phase)
         (let ($c $rest) (decons-atom $cs)
           (tfs:conjunct $space $c $rest $fp $template $phase)))))

(= (tfs:finish $fp $template $phase)
   (if (== $phase tfs:propose) (tfs:kmatch $fp)
     (if (== $phase tfs:kernel)
         (let $firing (tfs:firing () $template) (tfs:cand $fp (cons-atom $firing ())))
         (tfs:firing $fp $template))))

(= (tfs:conjunct $space $c $rest $fp $template $phase)
   (let $mode (tfs:mode $c)
     (case $mode
       ((tf:as (tfs:as-conj $space $c $rest $fp $template $phase))
        (all (tfs:all $space $c $rest $fp $template $phase))
        (once (tfs:once $space $c $rest $fp $template $phase))
        (let (tfs:let $space $c $rest $fp $template $phase))
        (tf:let-first (tfs:let-first $space $c $rest $fp $template $phase))
        (unique (tfs:unique $space $c $rest $fp $template $phase))
        (collect (tfs:collect $space $c $rest $fp $template $phase))
        (absent (tfs:absent $space $c $rest $fp $template $phase))
        ($_other (tfs:match $space $c $rest $fp $template $phase))))))

; `all` scopes to the right: its inner conjuncts and everything after it extend
; the kernel match.
; `once` scopes to the right like `all`: the matches before it are branches, and
; within a branch its inner conjuncts and everything after it are plain conjuncts of
; the branch's one firing, which commits the first candidate that validates.
(= (tfs:once $space $c $rest $fp $template $phase)
   (if (== $phase tfs:propose) (tfs:kmatch $fp)
     (let $cs (tfs:append (tfs:conjuncts (car-atom (cdr-atom $c))) $rest)
       (tfs:walk $space $cs $fp $template $phase))))

(= (tfs:all $space $c $rest $fp $template $phase)
   (if (== $phase tfs:propose) (tfs:kmatch $fp)
     (let $inner (car-atom (cdr-atom $c))
       (let $cs (tfs:append (tfs:conjuncts $inner) $rest)
         (if (== $phase tfs:kernel)
             (let $firings (collapse (tfs:walk $space $cs () $template tfs:extension))
               (tfs:cand $fp $firings))
             (tfs:walk $space $cs $fp $template $phase))))))

; (tf:as P A): the branch's pattern P is the atom A its proposal matched.
(= (tfs:as-conj $space $c $rest $fp $template $phase)
   (let ($_as $p $a) (tfs:parts $c)
     (let $p $a (tfs:walk $space $rest $fp $template $phase))))

; A protected let has an extra field holding the authored call. Compare
; that call, since the protective bindings also mention unrelated inputs.
(= (tfs:let-source $c $expression)
   (if (== (size-atom $c) 3) $expression
       (car-atom (cdr-atom (cdr-atom (cdr-atom $c))))))

; Only a closed call supplied with source values may observe different
; inputs on replay. An open call selects its instantiated arguments too.
(= (tfs:let $space $c $rest $fp $template $phase)
   (let ($_l $pattern $expression) (tfs:parts $c)
     (if (== $phase tfs:propose)
         (let $source (tfs:let-source $c $expression)
           (let $closed (and (== (size-atom $c) 4) (== (tfs:vars $source ()) ()))
             (tfs:observe $space $pattern $expression $source $closed $rest $fp $template)))
         (let $value (eval $expression)
           (let $pattern $value (tfs:walk $space $rest $fp $template $phase))))))

; Capture value and call together, before the pattern can refine either.
; Keep one group per answer, even when a later guard rejects it. Walk
; that answer's continuation before asking for the next answer, so code
; in the two conjuncts has its ordinary interleaving of effects.
(= (tfs:observe $space $pattern $expression $source $closed $rest $fp $template)
   (let $groups
       (collapse
         (let $value (eval $expression)
           (let $answer (copy_term (tfs:answered $value $source))
             (let $tails (collapse
                           (let $pattern $value (tfs:walk $space $rest () $template tfs:propose)))
               (tfs:group $answer $tails)))))
     (let $kind (if $closed (if (== (size-atom $groups) 1) tfs:single tfs:several) tfs:fixed)
       (let $ranked (tfs:rank-answers $kind $groups ())
         (let (tfs:group $entry $tails) (superpose $ranked)
           (let (tfs:kmatch $tail) (superpose $tails)
             (tfs:kmatch (tfs:append $fp (cons-atom $entry $tail)))))))))

; Count only preceding variants of this same joint answer. Other answers
; can disappear or move without changing its ordinal in the class.
(= (tfs:rank-answers $kind $groups $seen)
   (if (== $groups ()) ()
     (let ((tfs:group $answer $tails) $more) (decons-atom $groups)
       (let $entry (tfs:choice $kind (tfs:occurrences $answer $seen) $answer)
         (let $next (tfs:rank-answers $kind $more (cons-atom $answer $seen))
           (cons-atom (tfs:group $entry $tails) $next))))))

; Replay only the selected occurrence. Reunite the fresh call with its
; source to restore variable sharing, then apply the pattern as usual.
(= (tfs:let-first $space $c $rest $fp $template $phase)
   (if (== (size-atom $c) 5)
       (let ($_h $entry $pattern $expression $source) $c
         (let $answers (collapse (let $value (eval $expression) (tfs:answered $value $source)))
           (let (tfs:answered $value $instance) (tfs:selected $entry $source $answers)
             (let $source $instance
               (let $pattern $value (tfs:walk $space $rest $fp $template $phase))))))
       (tfs:let-value $space $c $rest $fp $template $phase)))

; Changed closed inputs may change the result of a function. This requires
; a single answer at each cut. A choice still needs its selected value.
(= (tfs:selected (tfs:choice $kind $rank $old) $source $answers)
   (let (tfs:answered $first $input) $old
     (if (and (not (== $kind tfs:fixed))
              (and (not (=alpha $input $source)) (== (tfs:vars $source ()) ())))
         (if (and (== $kind tfs:single) (== (size-atom $answers) 1))
             (car-atom $answers)
             (tfs:answer-at $rank (tfs:answered $first $source) $answers))
         (tfs:answer-at $rank $old $answers))))

(= (tfs:answer-at $rank $wanted $answers)
   (if (== $answers ()) (empty)
     (let ($one $rest) (decons-atom $answers)
       (if (=alpha $one $wanted)
           (if (== $rank 0) $one (tfs:answer-at (- $rank 1) $wanted $rest))
           (tfs:answer-at $rank $wanted $rest)))))

; An explicit (tf:let-first V P E) requests the original preference
; by value alone. A guided kernel let always carries a choice instead.
(= (tfs:let-value $space $c $rest $fp $template $phase)
   (let ($_h $first $pattern $expression) $c
     (let $answers (collapse (let $value (eval $expression) (tfs:answered $value $expression)))
       (let $ordered (tfs:append (tfs:answers-like True $first $answers)
                                  (tfs:answers-like False $first $answers))
         (let (tfs:answered $value $instance) (superpose $ordered)
           (let $expression $instance
             (let $pattern $value (tfs:walk $space $rest $fp $template $phase))))))))

(= (tfs:answers-like $wanted $first $answers)
   (if (== $answers ()) ()
     (let ($a $more) (decons-atom $answers)
       (let (tfs:answered $value $_instance) $a
         (let $tail (tfs:answers-like $wanted $first $more)
           (if (== (=alpha $value $first) $wanted) (cons-atom $a $tail) $tail))))))

; Match a fresh copy. The store still contains the original row, including
; variables bound by this pattern or another member of the conjunction.
(= (tfs:row $s $p)
   (match $s $row (let $p (copy_term $row) $row)))

(= (tfs:rows $s $ps)
   (if (== $ps ()) ()
     (let ($p $more) (decons-atom $ps)
       (let $row (tfs:row $s $p)
         (let $tail (tfs:rows $s $more) (cons-atom $row $tail))))))

(= (tfs:matched $s $p)
   (if (tfs:comma $p)
       (let $rows (tfs:rows $s (cdr-atom $p)) (cons-atom , $rows))
       (tfs:row $s $p)))

(= (tfs:unique $space $c $rest $fp $template $phase)
   (let (tfs:at $mode $s $p) (tfs:locate $space (car-atom (cdr-atom $c)))
     (let $found (collapse (tfs:matched $s $p))
       (if (== (size-atom $found) 1)
           (let $asked (tfs:asked tfs:asked-unique $s $p $phase $fp)
             (let $one (car-atom $found)
               (let $fp2 (tfs:append $asked (tfs:entries $mode $s $one (tfs:comma $p)))
                 (let $p (copy_term $one)
                   (tfs:walk $space $rest $fp2 $template $phase)))))
           (empty)))))

(= (tfs:collect $space $c $rest $fp $template $phase)
   (let ($_a $inner $collection) (tfs:parts $c)
     (let (tfs:at $mode $s $p) (tfs:locate $space $inner)
       (let $joint (tfs:comma $p)
         (let (tfs:collection $found $rows) (tfs:collected $s $p $mode)
           (let $asked (tfs:asked tfs:asked-collect $s (tfs:triple $p $mode $found) $phase $fp)
             (let $collection $found
               (let $fp2 (if (and (== $mode take) (not (== $phase tfs:propose)))
                             (tfs:append $asked (tfs:takes-of $s $rows $joint)) $asked)
                 (tfs:walk $space $rest $fp2 $template $phase)))))))))

; The footprint FP, then the condition KIND (tfs:asked-absent, tfs:asked-unique,
; tfs:asked-collect) asked of S as A, which the commit asks again (tfs:valid): A with
; variables of its own, which nothing the walk binds after it reaches.  A proposal
; keeps no condition.
(= (tfs:asked $kind $s $a $phase $fp)
   (if (== $phase tfs:propose) $fp
     (tfs:snoc $fp (tfs:triple $kind $s (copy_term $a)))))

; A collection observes the answers. Only a take also needs their stored
; rows, with distinct occurrences in each joint match.
(= (tfs:collected $s $p $mode)
   (if (== $mode take)
       (let $all (collapse (tfs:matched $s $p))
         (let $rows (if (tfs:comma $p) (tfs:distinct-tuples $s $all) $all)
           (let $values (collapse (let $row (superpose $rows) (let $p (copy_term $row) $p)))
             (tfs:triple tfs:collection $values $rows))))
       (tfs:triple tfs:collection (collapse (match $s $p $p)) ())))

; A match of a pattern headed by ',' is a joint match: its footprint is each atom of
; the tuple.
(= (tfs:entries $mode $s $match $joint)
   (if $joint (tfs:each-entry $mode $s (cdr-atom $match)) (cons-atom (tfs:triple $mode $s $match) ())))

(= (tfs:each-entry $mode $s $atoms)
   (if (== $atoms ()) ()
     (let ($a $more) (decons-atom $atoms)
       (let $tail (tfs:each-entry $mode $s $more) (cons-atom (tfs:triple $mode $s $a) $tail)))))

; A take-mode collect's footprint: for one pattern, each matched occurrence; over a
; conjunction, the occurrences that take part in some joint match, each taken once,
; that is every stored copy of each participating atom.
(= (tfs:takes-of $s $matches $joint)
   (if $joint
       (tfs:every-copy $s (tfs:participants $matches ()))
       (if (== $matches ()) ()
         (let ($a $more) (decons-atom $matches)
           (let $tail (tfs:takes-of $s $more $joint)
             (cons-atom (tfs:triple take $s $a) $tail))))))

; The distinct atoms of the tuples, in order of first appearance.
(= (tfs:participants $tuples $seen)
   (if (== $tuples ()) (tfs:reverse $seen ())
     (let ($t $more) (decons-atom $tuples)
       (tfs:participants $more (tfs:add-new (cdr-atom $t) $seen)))))

(= (tfs:add-new $atoms $seen)
   (if (== $atoms ()) $seen
     (let ($a $more) (decons-atom $atoms)
       (tfs:add-new $more (if (> (tfs:occurrences $a $seen) 0) $seen (cons-atom $a $seen))))))

(= (tfs:every-copy $s $atoms)
   (if (== $atoms ()) ()
     (let ($a $more) (decons-atom $atoms)
       (let $tail (tfs:every-copy $s $more)
         (tfs:append (tfs:copies take $s $a (tfs:stored $s $a)) $tail)))))

(= (tfs:copies $mode $s $a $n)
   (if (<= $n 0) ()
     (cons-atom (tfs:triple $mode $s $a) (tfs:copies $mode $s $a (- $n 1)))))

; The joint matches whose take positions are distinct occurrences: no atom more
; often in the tuple than it is stored.
(= (tfs:distinct-tuples $s $tuples)
   (if (== $tuples ()) ()
     (let ($t $more) (decons-atom $tuples)
       (let $tail (tfs:distinct-tuples $s $more)
         (if (tfs:fits $s (cdr-atom $t) (cdr-atom $t)) (cons-atom $t $tail) $tail)))))

(= (tfs:fits $s $atoms $all)
   (if (== $atoms ()) True
     (let ($a $more) (decons-atom $atoms)
       (if (<= (tfs:occurrences $a $all) (tfs:stored $s $a)) (tfs:fits $s $more $all) False))))

(= (tfs:occurrences $a $xs)
   (if (== $xs ()) 0
     (let ($x $more) (decons-atom $xs)
       (let $n (tfs:occurrences $a $more) (if (=alpha $x $a) (+ $n 1) $n)))))

(= (tfs:absent $space $c $rest $fp $template $phase)
   (let (tfs:at $_m $s $p) (tfs:locate $space $c)
     (if (== (collapse (once (match $s $p found))) ())
         (tfs:walk $space $rest (tfs:asked tfs:asked-absent $s $p $phase $fp) $template $phase)
         (empty))))

; The following tf:as identifies a guided access. Replay only a variant
; of the proposed row. Bind a copy so later matches cannot change the row.
(= (tfs:match $space $c $rest $fp $template $phase)
   (let (tfs:at $mode $s $p) (tfs:locate $space $c)
     (if (tfs:part-pattern $p)
         (tfs:part-access $space $mode $s $p $rest $fp $template $phase)
       (let $guided (if (== $rest ()) False (== (tfs:mode (car-atom $rest)) tf:as))
         (let $row (if $guided
                       (once (match $s $r (if (=alpha $r $p) $r (empty))))
                       (tfs:row $s $p))
           (let $fp2 (tfs:snoc $fp (tfs:triple $mode $s $row))
             (tfs:walk $space $rest $fp2 $template $phase)))))))

;; ---- parts ------------------------------------------------------------------------

; Whether the conjuncts take a part.  Such a firing makes its instances, as data, into
; the parts it takes, as a destination receives its atoms: its template is not
; protected for the caller.
(= (tfs:takes-parts $cs)
   (if (== $cs ()) False
     (let ($c $more) (decons-atom $cs)
       (if (tfs:takes-part $c) True (tfs:takes-parts $more)))))

(= (tfs:takes-part $c)
   (case (tfs:mode $c)
     ((take (let (tfs:at $_m $_s $p) (tfs:locate-in $c) (tfs:part-pattern $p)))
      (all (tfs:takes-parts (tfs:conjuncts (car-atom (cdr-atom $c)))))
      (once (tfs:takes-parts (tfs:conjuncts (car-atom (cdr-atom $c)))))
      ($_other False))))

; A pattern of parts: (part:match P) or (part:match P A) where the module part is
; imported, or a branch's (tf:part-at ATOM PATH M).
(= (tfs:part-pattern $p)
   (if (== (tfs:kind $p) Expression)
       (if (== $p ()) False
         (let $head (car-atom $p)
           (if (== (tfs:kind $head) Symbol)
               (if (== $head part:match)
                   (if (is-member (size-atom $p) (2 3)) (== (__cetta_lib_part on) True) False)
                   (== $head tf:part-at))
               False)))
       False))

; (tfs:at P A ADDRESSED) of (part:match P [A]): A, where it is not given, a variable of
; its own, and whether it is given.
(= (tfs:part-operands $m)
   (if (== (size-atom $m) 3)
       (tfs:at (car-atom (cdr-atom $m)) (car-atom (cdr-atom (cdr-atom $m))) True)
       (tfs:at (car-atom (cdr-atom $m)) $_address False)))

; Whether a part holds no variable, asked of the host: a walk of the part here would
; evaluate a part that is a call, such as an equation's.
(= (tfs:part-value $x) (__cetta_lib_part ground $x))

; Where A is given, the address binds the stored atom, which then holds no variable.
(= (tfs:addressable $addressed $w) (if $addressed (tfs:part-value $w) True))

(= (tfs:part-access $space $mode $s $p $rest $fp $template $phase)
   (if (== (car-atom $p) tf:part-at)
       (tfs:part-guided $space $mode $s $p $rest $fp $template $phase)
       (tfs:part-walk $space $mode $s $p $rest $fp $template $phase)))

; Each part of each stored atom of S: P matched against the part, A against its
; address, one way: a part that holds a variable is not met (matching it would bind
; the variable), its own parts that hold none are, and with A given no part of an
; atom that holds one is.
(= (tfs:part-walk $space $mode $s $m $rest $fp $template $phase)
   (let (tfs:at $p $a $addressed) (tfs:part-operands $m)
     (match $s $w
       (if (tfs:addressable $addressed $w)
           (let $parts (__cetta_lib_part parts $w)
             (let ($path $part) (superpose $parts)
               (if (tfs:part-value $part)
                   (let $p $part
                     (let $a ($w $path)
                       (tfs:part-step $space $mode $s $w $path $rest $fp $template $phase)))
                   (empty))))
           (empty)))))

; The part its proposal met, in each stored atom that is that atom: alpha-equal to it,
; never one the atom would narrow by binding a variable it holds.
(= (tfs:part-guided $space $mode $s $g $rest $fp $template $phase)
   (let ($_h $w0 $path $m) $g
     (let (tfs:at $p $a $addressed) (tfs:part-operands $m)
       (match $s $w
         (if (and (=alpha $w $w0) (tfs:addressable $addressed $w0))
             (let $part (__cetta_lib_part at $w0 $path)
               (if (tfs:part-value $part)
                   (let $p $part
                     (let $a ($w0 $path)
                       (tfs:part-step $space $mode $s $w0 $path $rest $fp $template $phase)))
                   (empty)))
             (empty))))))

(= (tfs:part-step $space $mode $s $w $path $rest $fp $template $phase)
   (let $use (if (== $mode take) tf:part-take tf:part-read)
     (tfs:walk $space $rest (tfs:snoc $fp (tfs:triple $use $s ($w $path))) $template $phase)))

; W is stored in S with the copies ALL takes of it, whole and in the occurrences
; whose parts it takes, plus one where ALL also reads it, whole or a part of it.
(= (tfs:copies-valid $s $w $all)
   (let $takes (tfs:count (tfs:triple take $s $w) $all)
     (let $edits (tfs:occurrences-of (tfs:edit-paths $s $w $all) ())
       (let $reads (+ (tfs:count (tfs:triple read $s $w) $all) (tfs:part-reads $s $w $all))
         (>= (tfs:stored $s $w) (+ (+ $takes $edits) (if (> $reads 0) 1 0)))))))

; A candidate's footprint FP validates, and what an all of its reads is left: an all
; reads every copy there is, so of an atom that one of its firings reads, whole or a
; part of it, none is taken, however many are stored.
(= (tfs:candidate-valid $firings $fp)
   (if (tfs:all-kept $firings $fp) (tfs:valid $fp $fp) False))

(= (tfs:all-kept $firings $fp)
   (if (== $firings ()) True
     (let ($firing $more) (decons-atom $firings)
       (let (tfs:firing $reads $_i) $firing
         (if (tfs:none-taken $reads $fp) (tfs:all-kept $more $fp) False)))))

(= (tfs:none-taken $reads $fp)
   (if (== $reads ()) True
     (let ($e $more) (decons-atom $reads)
       (let ($mode $s $a) $e
         (let $taken (case $mode
                       ((read (tfs:is-taken $s $a $fp))
                        (tf:part-read (let ($w $_path) $a (tfs:is-taken $s $w $fp)))
                        ($_other False)))
           (if $taken False (tfs:none-taken $more $fp)))))))

(= (tfs:is-taken $s $w $fp)
   (if (> (tfs:count (tfs:triple take $s $w) $fp) 0) True
       (not (== (tfs:edit-paths $s $w $fp) ()))))

; The paths of ALL's takes of parts of W in S, in footprint order.
(= (tfs:edit-paths $s $w $all)
   (if (== $all ()) ()
     (let ($e $more) (decons-atom $all)
       (let ($mode $es $at) $e
         (let $tail (tfs:edit-paths $s $w $more)
           (if (and (== $mode tf:part-take) (=alpha $es $s))
               (let ($ew $path) $at (if (=alpha $ew $w) (cons-atom $path $tail) $tail))
               $tail))))))

; How many occurrences the PATHS are parts of: each joins the first group whose
; paths are all apart from it, GROUPS so far.
(= (tfs:occurrences-of $paths $groups)
   (if (== $paths ()) (size-atom $groups)
     (let ($path $more) (decons-atom $paths)
       (tfs:occurrences-of $more (tfs:edit-join $groups none none $path none)))))

(= (tfs:part-reads $s $w $all)
   (if (== $all ()) 0
     (let ($e $more) (decons-atom $all)
       (let ($mode $es $at) $e
         (let $n (tfs:part-reads $s $w $more)
           (if (and (== $mode tf:part-read) (=alpha $es $s))
               (let ($ew $_path) $at (if (=alpha $ew $w) (+ $n 1) $n))
               $n))))))

; Whether two paths are apart: neither begins the other.
(= (tfs:apart $p $q)
   (if (== $p ()) False
     (if (== $q ()) False
       (if (== (car-atom $p) (car-atom $q)) (tfs:apart (cdr-atom $p) (cdr-atom $q)) True))))

(= (tfs:all-apart $pairs $path)
   (if (== $pairs ()) True
     (let ($pair $more) (decons-atom $pairs)
       (let ($p $_m) $pair
         (if (tfs:apart $p $path) (tfs:all-apart $more $path) False)))))

; The firing's edits, (S W PAIRS) each: its takes of parts, in footprint order, filled
; one each by the atoms it makes, PAIRS each part's (PATH MADE), grouped into the
; occurrences they are in.  The firing is refused where the atoms it makes do not fill
; them, or it has a destination.
(= (tfs:edits $fp $instances $into $template)
   (let $parts (tfs:part-takes $fp)
     (if (== $parts ()) ()
       (if (== $into tfs:caller)
           (let $made (tfs:split (tfs:comma $template) $instances)
             (let $k (size-atom $parts)
               (let $n (size-atom $made)
                 (if (== $n $k)
                     (tfs:edit-groups $parts $made ())
                     (__cetta_lib_part refuse $template (PartTakesMakes $k $n))))))
           (__cetta_lib_part refuse $template PartTakeIntoDestination)))))

(= (tfs:part-takes $fp)
   (if (== $fp ()) ()
     (let ($e $more) (decons-atom $fp)
       (let ($mode $_s $_a) $e
         (let $tail (tfs:part-takes $more)
           (if (== $mode tf:part-take) (cons-atom $e $tail) $tail))))))

; PARTS, each (tf:part-take S (W PATH)), paired in order with MADE and joined to
; GROUPS.
(= (tfs:edit-groups $parts $made $groups)
   (if (== $parts ()) $groups
     (let ($e $more) (decons-atom $parts)
       (let ($m $made2) (decons-atom $made)
         (let ($_use $s ($w $path)) $e
           (tfs:edit-groups $more $made2 (tfs:edit-join $groups $s $w $path $m)))))))

; GROUPS, each (S W PAIRS), with (PATH M) joined to the first group of W in S whose
; paths are all apart from PATH, or to a new group last.
(= (tfs:edit-join $groups $s $w $path $m)
   (if (== $groups ())
       (cons-atom (tfs:triple $s $w (cons-atom ($path $m) ())) ())
       (let ($g $rest) (decons-atom $groups)
         (let ($gs $gw $pairs) $g
           (if (and (=alpha $gs $s) (and (=alpha $gw $w) (tfs:all-apart $pairs $path)))
               (cons-atom (tfs:triple $gs $gw (tfs:snoc $pairs ($path $m))) $rest)
               (cons-atom $g (tfs:edit-join $rest $s $w $path $m)))))))

; W with each (PATH MADE) of PAIRS made, the paths being apart.
(= (tfs:edited $w $pairs)
   (if (== $pairs ()) $w
     (let ($pair $more) (decons-atom $pairs)
       (let ($path $m) $pair
         (tfs:edited (__cetta_lib_part replace $w $path $m) $more)))))

; Each edit's writes asked first: the take of its atom and the make of its version,
; alone and as the space will hold it; then whether each has an occurrence of its
; own space to be written in, and its batch applies there.
(= (tfs:admit-edits $groups $template)
   (let $each (tfs:admit-each-edit $groups)
     (if (tfs:refused $each) $each
       (if (== $groups ()) ()
         (let $where (__cetta_lib_part admit-edits (tfs:edit-list $groups ()))
           (if (== $where ()) () (__cetta_lib_part refuse $template $where)))))))

(= (tfs:admit-each-edit $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tfs:edited $w $pairs)
           (let $taken (__cetta_lib_transform_admit remove-atom $s $w)
             (if (tfs:refused $taken) $taken
               (let $made (__cetta_lib_transform_admit add-atom $s $v)
                 (if (tfs:refused $made) $made
                   (let $question (cons-atom (cons-atom $v ()) (cons-atom (cons-atom ($s $w) ()) ()))
                     (let $together (__cetta_lib_transform_admit add-atoms $s $question)
                       (if (tfs:refused $together) $together (tfs:admit-each-edit $more)))))))))))))

; The edits written, after the takes: each (S W SKIP PAIRS), SKIP the edits of W in S
; before it that left W as it was, whose occurrences the write passes over.  One the
; space refuses undoes the edits before it, stores back what the takes took, and is
; raised.
(= (tfs:edit-all $groups $done $template)
   (if (== $groups ()) ()
     (let $answer (__cetta_lib_part edit-all (tfs:edit-list $groups ()))
       (if (== $answer ()) ()
         (let $_back (tfs:put-back $done)
           (__cetta_lib_part refuse $template $answer))))))

(= (tfs:edit-list $groups $done)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $w $pairs) $g
         (let $v (tfs:edited $w $pairs)
           (let $skip (tfs:unchanged-before $done $s $w)
             (cons-atom ($s $w $skip $pairs)
                        (tfs:edit-list $more (cons-atom ($s $w $v) $done)))))))))

(= (tfs:unchanged-before $done $s $w)
   (if (== $done ()) 0
     (let ($d $more) (decons-atom $done)
       (let ($ds $dw $dv) $d
         (let $n (tfs:unchanged-before $more $s $w)
           (if (and (=alpha $ds $s) (and (=alpha $dw $w) (=alpha $dv $w))) (+ $n 1) $n))))))

;; ---- the commit -------------------------------------------------------------------
; The footprint of a candidate is its kernel's, then each firing's in firing order.

; The first candidate whose footprint validates against the store as it is now,
; committed: its takes, then, for a firing into a space, the atoms it makes there.
; INTO is tfs:caller or (tfs:into COMMA DESTINATION).  Every write of the commit is
; asked of the host first (tfs:admit): a refusal it answers is the firing's answer,
; one it raises is raised, and nothing has been written.
(= (tfs:commit-first $candidates $into $template)
   (if (== $candidates ()) (empty)
     (let ($candidate $more) (decons-atom $candidates)
       (let (tfs:cand $kernel $firings) $candidate
         (let $fp (tfs:footprint $firings $kernel)
           (if (tfs:candidate-valid $firings $fp)
               (let $groups (tfs:groups-of $fp $fp ())
                 (let $instances (tfs:firing-instances $firings)
                   (let $edits (tfs:edits $fp $instances $into $template)
                     (let $edit-refusal (tfs:admit-edits $edits $template)
                       (if (tfs:refused $edit-refusal) $edit-refusal
                         (let $refusal (tfs:admit $groups $instances $into)
                           (if (tfs:refused $refusal) $refusal
                               (tfs:apply $groups $instances $into $edits $template))))))))
               (tfs:commit-first $more $into $template)))))))

; The first refusal among the commit's writes, asked before any is made: each atom
; it makes in a destination space, in the order it makes them, then those atoms
; together, as the destination will hold them when each is made (a map refuses a
; key another atom then holds), then each atom it takes, in the order it takes
; them.  The host answers () for a write it admits and the Error the write would
; answer for one it refuses, or raises it as the write would; a host without the
; question leaves the call as it is, which is no refusal.
; The atom asked about is data, as add-atom stores its argument: it is not evaluated.
(: __cetta_lib_transform_admit (-> Atom Atom Atom Atom))
(= (tfs:admit $groups $instances tfs:caller) (tfs:admit-takes $groups))
(= (tfs:admit $groups $instances (tfs:into $comma $destination))
   (let $made (tfs:split $comma $instances)
     (let $refusal (tfs:admit-makes $destination $made)
       (if (tfs:refused $refusal) $refusal
         (let $together (tfs:admit-together $destination $made $groups)
           (if (tfs:refused $together) $together (tfs:admit-takes $groups)))))))

; The makes together, the takes' atoms with the spaces they leave, each (FROM ATOM).
(= (tfs:admit-together $d $made $groups)
   (let $question (cons-atom $made (cons-atom (tfs:taken-from $groups) ()))
     (__cetta_lib_transform_admit add-atoms $d $question)))

(= (tfs:taken-from $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (cons-atom (cons-atom $s (cons-atom $a ())) (tfs:taken-from $more))))))

(= (tfs:admit-makes $d $atoms)
   (if (== $atoms ()) ()
     (let ($i $more) (decons-atom $atoms)
       (let $answer (__cetta_lib_transform_admit add-atom $d $i)
         (if (tfs:refused $answer) $answer (tfs:admit-makes $d $more))))))

(= (tfs:admit-takes $groups)
   (if (== $groups ()) ()
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (let $answer (__cetta_lib_transform_admit remove-atom $s $a)
           (if (tfs:refused $answer) $answer (tfs:admit-takes $more)))))))

(= (tfs:footprint $firings $acc)
   (if (== $firings ()) $acc
     (let ($firing $more) (decons-atom $firings)
       (let (tfs:firing $fp $_i) $firing
         (tfs:footprint $more (tfs:append $acc $fp))))))

(= (tfs:firing-instances $firings)
   (if (== $firings ()) ()
     (let ($firing $more) (decons-atom $firings)
       (let (tfs:firing $_f $instance) $firing
         (let $tail (tfs:firing-instances $more) (cons-atom $instance $tail))))))

(= (tfs:count $entry $fp)
   (if (== $fp ()) 0
     (let ($e $more) (decons-atom $fp)
       (let $n (tfs:count $entry $more)
         (if (=alpha $e $entry) (+ $n 1) $n)))))

(= (tfs:stored $s $a)
   (size-atom (collapse (match $s $row (if (=alpha $a $row) found (empty))))))

(= (tfs:valid $all $todo)
   (if (== $todo ()) True
     (let ($e $more) (decons-atom $todo)
       (if (tfs:entry-valid $e $all) (tfs:valid $all $more) False))))

; An entry holds against the store as it is now: a taken atom is stored with the
; multiplicity the firing takes, plus one more copy when the firing also reads it; an
; atom read is stored; a condition answers as it did when the walk asked it.
(= (tfs:entry-valid $e $all)
   (let ($mode $s $a) $e
     (case $mode
       ((take (tfs:copies-valid $s $a $all))
        (tf:part-take (let ($w $_path) $a (tfs:copies-valid $s $w $all)))
        (read (> (tfs:stored $s $a) 0))
        (tf:part-read (let ($w $_path) $a (> (tfs:stored $s $w) 0)))
        (tfs:asked-absent (== (collapse (once (match $s $a found))) ()))
        (tfs:asked-unique (== (size-atom (collapse (match $s $a found))) 1))
        (tfs:asked-collect (let ($p $m $found) $a
            (let (tfs:collection $now $_rows) (tfs:collected $s $p $m) (=alpha $now $found))))
        ($_other True)))))

; The footprint's takes: each distinct taken atom, in footprint order, with the
; number of copies the firing takes.
(= (tfs:groups-of $all $todo $done)
   (if (== $todo ()) ()
     (let ($e $more) (decons-atom $todo)
       (let ($mode $s $a) $e
         (if (and (== $mode take) (== (tfs:count $e $done) 0))
             (cons-atom (tfs:triple $s $a (tfs:count $e $all))
                        (tfs:groups-of $all $more (cons-atom $e $done)))
             (tfs:groups-of $all $more $done))))))

; A refusal while restoring a neighbour must roll back the removal and
; earlier takes. The existing edit and destination protocols undo their
; own writes and put the taken groups back on refusal.
(= (tfs:apply $groups $instances $into $edits $template)
   (let $taken (if (== $groups ()) () (transaction (tfs:take-all $groups ())))
     (let $_edited (tfs:edit-all $edits $taken $template) (tfs:made $instances $into $taken))))

(= (tfs:take-all $groups $done)
   (if (== $groups ()) $done
     (let ($g $more) (decons-atom $groups)
       (let ($s $a $n) $g
         (let $_taken (tfs:take-copies $s $a $n)
           (tfs:take-all $more (cons-atom $g $done)))))))

(= (tfs:refused $answer)
   (case $answer (((Error $type $context) True) ((Error $other) True) ($_value False))))

; The copies each group of DONE took, stored back.
(= (tfs:put-back $done)
   (if (== $done ()) ()
     (let ($g $more) (decons-atom $done)
       (let ($s $a $n) $g
         (let $_back (tfs:store-back $s $a $n) (tfs:put-back $more))))))

; The firing's answer: its instances for the caller, or, into a space, how many it
; made there.  An addition that raises a refusal removes what the firing made,
; stores back what it took, and is asked again.
(= (tfs:made $instances tfs:caller $taken) (tfs:fired $instances))
(= (tfs:made $instances (tfs:into $comma $destination) $taken)
   (tfs:counted (tfs:make-all $destination (tfs:split $comma $instances) () $taken)))

; Each of ATOMS added to D in turn, the host asked first what each addition does in D
; (tfs:makes): a refusal it answers stores back the copies TAKEN took and is the answer,
; nothing added.  MADE those added, newest first, each with what its addition does.
; An addition that raises a refusal takes back exactly what the additions before it
; did, newest first, stores back the copies TAKEN took, and is asked again; otherwise
; the answer is how many were added.
(= (tfs:make-all $d $atoms $made $taken)
   (let $effects (tfs:makes $d $atoms)
     (if (tfs:refused $effects)
         (let $_back (tfs:put-back $taken) $effects)
         (tfs:make-each $d $atoms $effects $made $taken))))

; What adding ATOMS to D in turn does with each, (EFFECT ...): adds, holds (D, a map or
; a set, holds it already), or (displaces ATOM) (a map's replace puts it in the place
; of ATOM); () where each adds, and where the host leaves the question unanswered; the
; refusal the host answers or raises where it refuses one.
(= (tfs:makes $d $atoms)
   (let $question (cons-atom $atoms (cons-atom () ()))
     (tfs:makes-of (catch (__cetta_lib_transform_admit add-atoms $d $question)))))

(= (tfs:makes-of $answer)
   (if (tfs:refused $answer) $answer
     (if (== (get-metatype $answer) Expression)
         (if (== $answer ()) ()
           (let ($head $effects) (decons-atom $answer)
             (if (== $head makes) $effects ())))
         ())))

(= (tfs:make-each $d $atoms $effects $made $taken)
   (if (== $atoms ()) (size-atom $made)
     (let ($i $more) (decons-atom $atoms)
       (let ($e $later) (tfs:next-make $effects)
         (if (tfs:refused (catch (add-atom $d $i)))
             (let $_unmade (tfs:unmake $d $made)
               (let $_back (tfs:put-back $taken) (add-atom $d $i)))
             (tfs:make-each $d $more $later (cons-atom ($i $e) $made) $taken))))))

(= (tfs:next-make $effects)
   (if (== $effects ()) (adds ()) (decons-atom $effects)))

; Each (ATOM EFFECT) of MADE taken back from D: one copy of an atom the addition added
; removed (its matching occurrences cleared, all but one stored back), one D held
; already kept, and the atom it displaced put back, which takes its place again.
(= (tfs:unmake $d $made)
   (if (== $made ()) ()
     (let ($m $more) (decons-atom $made)
       (let ($i $e) $m
         (let $_u (tfs:unmake-one $d $i $e) (tfs:unmake $d $more))))))

(= (tfs:unmake-one $d $i $e)
   (case $e
     ((holds ())
      ((displaces $x) (add-atom $d $x))
      ($_adds (tfs:take-copies $d $i 1)))))

(= (tfs:store-back $s $a $n)
   (if (<= $n 0) ()
     (let $_x (add-atom $s $a) (tfs:store-back $s $a (- $n 1)))))

;; ---- routing ----------------------------------------------------------------------

; The instances of a firing: a template (, t1 ... tn) gives the n parts of each, any
; other template its instances whole.  The template's own syntax decides, read before
; the firing binds its variables; a value a source bound to a comma expression stays
; one instance.  COMMA is that reading.
(= (tfs:split $comma $instances)
   (if $comma (tfs:parts-of $instances) $instances))

(= (tfs:parts-of $instances)
   (if (== $instances ()) ()
     (let ($i $more) (decons-atom $instances)
       (let $tail (tfs:parts-of $more) (tfs:append (cdr-atom $i) $tail)))))

(= (tfs:route $comma $fired $destination)
   (let $instances (tfs:split $comma $fired)
     (if (== $destination tfs:caller)
         (let $instance (superpose $instances) (eval $instance))
         (let $instance (superpose $instances) (reduce ($destination $instance))))))

; remove-atom clears every unifying row. Save those rows before the
; write and put back all but N variants of A, in their original forms.
(= (tfs:take-copies $s $a $n)
   (let $rows (collapse (let $p (copy_term $a) (tfs:row $s $p)))
     (let True (remove-atom $s $a)
       (tfs:keep-others $s $a $n $rows))))

(= (tfs:keep-others $s $a $n $rows)
   (if (== $rows ()) (if (== $n 0) () (empty))
     (let ($row $more) (decons-atom $rows)
       (if (and (> $n 0) (=alpha $a $row))
           (tfs:keep-others $s $a (- $n 1) $more)
           (let $_kept (add-atom $s $row) (tfs:keep-others $s $a $n $more))))))
