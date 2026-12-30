; A map space holds at most one atom for each key (PeTTa: a refused add raises
; its Error, caught here).  The key of an expression
; of two elements or more is its first element; the key of any other atom
; is the atom itself; keys that differ only in variable names are one key.
; Adding an atom the map holds already, or an alpha-variant of it, changes
; nothing.  An atom whose key another atom holds is refused (DuplicateKey)
; under the policy refuse, the default, and replaces that atom in its place
; under replace.  Atoms stand in the order their keys were first added; a
; read answers in that order, oldest first.

; Insert: fresh keys append, in order.
!(bind! &m (new-space map))
!(add-atom &m (apple 1))
!(add-atom &m (pear 2))
!(add-atom &m (plum 3))
!(inserted (collapse (get-atoms &m)))

; The same atom again changes nothing, as in a set.
!(add-atom &m (pear 2))
!(held (let $atoms (collapse (get-atoms &m)) (size-atom $atoms)))

; Refusal: another atom holds the key; the map stays as it was.
!(refused (case (catch (add-atom &m (pear 20))) (((Error $call $why) $why) ($ok added))))
!(after-refusal (collapse (match &m (pear $v) $v)))

; A match reads the atoms in order: by key, by value, all of them.
!(by-key (collapse (match &m (plum $v) $v)))
!(by-value (collapse (match &m ($k 2) $k)))
!(all-atoms (collapse (match &m ($k $v) ($k $v))))
!(no-atom (collapse (match &m (fig $v) $v)))

; remove-atom takes the atom away and frees its key; the atoms close up and
; the key added again stands last.
!(remove-atom &m (pear 2))
!(removed (collapse (get-atoms &m)))
!(add-atom &m (pear 4))
!(re-added (collapse (get-atoms &m)))
!(remove-atom &m (apple 99))
!(not-held (collapse (get-atoms &m)))

; Replace: the atom whose key is held takes its place in the order.
!(bind! &r (new-space map replace))
!(add-atom &r (x 1))
!(add-atom &r (y 2))
!(add-atom &r (z 3))
!(add-atom &r (y 20))
!(replaced (collapse (get-atoms &r)))
!(replaced-key (collapse (match &r (y $v) $v)))
!(transaction (add-atom &r (y 21)))
!(replaced-in-transaction (collapse (get-atoms &r)))
!(bind! &d (new-space map refuse))
!(add-atom &d (x 1))
!(declared-refuse (case (catch (add-atom &d (x 2))) (((Error $call $why) $why) ($ok added))))
!(unknown-policy (case (catch (new-space map keep)) (((Error $call $why) $why) ($ok made))))

; Keys: a longer atom is keyed by its first element; an atom that is no such
; expression is its own key; open keys are one key up to variable names.
!(bind! &k (new-space map))
!(add-atom &k (edge a b))
!(longer (collapse (match &k (edge $from $to) ($from $to))))
!(longer-refused (case (catch (add-atom &k (edge c d))) (((Error $call $why) $why) ($ok added))))
!(add-atom &k lone)
!(own-key (case (catch (add-atom &k (lone 5))) (((Error $call $why) $why) ($ok added))))
!(add-atom &k ($x seven))
!(add-atom &k ($y seven))
!(alpha-variant (let $atoms (collapse (match &k ($v seven) $v)) (size-atom $atoms)))
!(open-key (case (catch (add-atom &k ($z eight))) (((Error $call $why) $why) ($ok added))))

; Shapes: maps whose keys are names added in the same order share one
; shape; another order is another shape; keys that are no names keep a
; table.  A shape is a representation: it answers no read differently.
!(bind! &p1 (new-space map replace))
!(add-atom &p1 (name ada))
!(add-atom &p1 (age 36))
!(bind! &p2 (new-space map replace))
!(add-atom &p2 (name alan))
!(add-atom &p2 (age 41))
!(bind! &p3 (new-space map replace))
!(add-atom &p3 (age 41))
!(add-atom &p3 (name alan))
!(shape-keys (case (space:map:shape &p1) (((MapShape $id $keys) $keys) (MapTable table))))
!(same-shape (== (space:map:shape &p1) (space:map:shape &p2)))
!(other-order (== (space:map:shape &p1) (space:map:shape &p3)))
!(add-atom &p2 (age 42))
!(replace-keeps-shape (== (space:map:shape &p1) (space:map:shape &p2)))
!(remove-atom &p2 (name alan))
!(shares-after-removal (== (space:map:shape &p1) (space:map:shape &p2)))
!(removed-keys (case (space:map:shape &p2) (((MapShape $id $keys) $keys) (MapTable table))))
!(bind! &n (new-space map))
!(add-atom &n (1 one))
!(add-atom &n (2 two))
!(numbers (space:map:shape &n))
!(open-keys (space:map:shape &k))
!(bind! &plain (new-space))
!(not-a-map (case (catch (space:map:shape &plain)) (((Error $call $why) $why) ($ok $ok))))

; Where every key is held once, a map answers as an ordinary space does
; (their answers compared as bags), and a refused add is the one place they
; differ.
!(bind! &o (new-space))
!(add-atom &o (apple 1))
!(add-atom &o (plum 3))
!(add-atom &o (pear 4))
!(as-ordinary (let* (($ordinary (collapse (match &o ($k $v) ($k $v))))
                     ($map (collapse (match &m ($k $v) ($k $v)))))
                (== (sort-atom $ordinary) (sort-atom $map))))
!(add-atom &o (pear 5))
!(ordinary-keeps-both (collapse (match &o (pear $v) $v)))

; A strict map keeps only its key index and its order; it answers alike.
!(bind! &s (new-space map replace strict))
!(add-atom &s (x 1))
!(add-atom &s (y 2))
!(add-atom &s (x 10))
!(strict-atoms (collapse (match &s ($k $v) ($k $v))))

; A map whose atoms hold spaces made as it fills (atoms the term universe keeps
; no record of, whose keys are entries of their own) keeps every atom and
; finds every key through the universe's collections.
!(bind! &spaces (new-space map replace))
(= (fill-spaces $i $n)
   (if (< $i $n)
       (let* (($s (new-space)) ($_ (add-atom &spaces ($i $s)))) (fill-spaces (+ $i 1) $n))
       done))
(= (missing-keys $i $n $missing)
   (if (< $i $n)
       (let $found (collapse (match &spaces ($i $s) $s))
         (missing-keys (+ $i 1) $n (if (== $found ()) (+ $missing 1) $missing)))
       $missing))
!(fill-spaces 0 6000)
!(spaces-held (size &spaces) (missing-keys 0 6000 0))

; A refused addition raises its error, whichever operation adds the atom and
; wherever the call stands. The held atom stays.
!(bind! &settled (new-space map refuse))
!(add-atom &settled (pear 20))
(= (settle $n) (add-atom &settled (pear $n)))
!(alone (catch (let $x (add-atom &settled (pear 30)) (went-on $x))))
!(called (catch (let $x (settle 30) (went-on $x))))
!(around (catch (let $x (transaction (settle 30)) (went-on $x))))
!(inside (catch (transaction (let $x (settle 30) (went-on $x)))))
; An uncaught error cancels its sibling. Either call may raise first.
; Catch inside each branch as well to check both complete error values.
!(one-of (case (repr (catch (let $x (hyperpose ((settle 30) (settle 40))) (went-on $x))))
  (("(Error (add-atom &settled (pear 30)) DuplicateKey)" refused)
   ("(Error (add-atom &settled (pear 40)) DuplicateKey)" refused)
   ($other (unexpected $other)))))
!(both (collapse (hyperpose ((catch (settle 30)) (catch (settle 40))))))
!(together (catch (let $x (add-atoms &settled ((pear 30) (pear 40))) (went-on $x))))
!(once-only (catch (let $x (add-atom-nodup &settled (pear 30)) (went-on $x))))
!(open (catch (let $x (add-atom &settled (pear $n)) (went-on $n $x))))
!(folded (catch (foldl-atom (1 2) 0 $sum $n (settle $n))))
!(held (collapse (get-atoms &settled)))
