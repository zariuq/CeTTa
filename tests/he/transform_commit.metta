; A firing commits against the store it is validated on: every atom it reads
; is stored when it commits, or its own code has taken it away, and its takes
; leave together or not at all.
!(import! &self seal)
(= (show $s) (let $xs (collapse (match $s $a $a)) (sort-atom $xs)))

; Reads are checked at the commit.  The premises follow one another: the
; extension's code removes the atom after the kernel has read it, and the firing
; commits.
!(bind! &c (new-space))
!(add-atom &c (r 1))
!(add-atom &c (tok 1))
!(collapse (transform &c (, (read (r $x)) (once (, (take (tok $x)) (let $_ (remove-atom &c (r $x)))))) (fired $x)))
!(show &c)

; The same with reads alone.
!(bind! &d (new-space))
!(add-atom &d (r 1))
!(collapse (transform &d (, (read (r $x)) (once (let $_ (remove-atom &d (r $x))))) (seen $x)))
!(show &d)

; Branches continued in turn: the first branch's firing raises a flag, and
; the second branch's own code then removes the atom that branch read.  Both
; commit.
!(bind! &b (new-space))
!(add-atom &b (r 1))
!(add-atom &b (r 2))
!(add-atom &b (tok 1))
!(add-atom &b (tok 2))
!(collapse (transform &b (, (read (r $x)) (take (tok $x))
                             (let ok (if (== (collapse (match &b (flag) x)) ()) ok
                                         (let $_ (remove-atom &b (r $x)) ok))))
                        (let $_ (add-atom &b (flag)) (fired $x))))
!(show &b)

; Where what follows the first branch removes it, the second does not commit, and
; its token stays.
!(bind! &b2 (new-space))
!(add-atom &b2 (r 1))
!(add-atom &b2 (tok 1))
!(add-atom &b2 (tok 2))
!(collapse (transform &b2 (, (read (r 1)) (take (tok $x)) (let ok ok))
                         (let $_ (remove-atom &b2 (r 1)) (fired $x))))
!(show &b2)

; Control: code that leaves the atom read alone, and removes another, commits.
!(bind! &e (new-space))
!(add-atom &e (r 1))
!(add-atom &e (tok 1))
!(add-atom &e (other))
!(collapse (transform &e (, (read (r $x)) (once (, (take (tok $x)) (let $_ (remove-atom &e (other)))))) (fired $x)))
!(show &e)

; Takes commit together.  The firing's third take is refused, its head being
; sealed: the firing answers the refusal and both coins its first take took
; are back; the gem it never reached stays.
!(bind! &s (new-space))
!(add-atom &s (coin 1))
!(add-atom &s (coin 1))
!(add-atom &s (gem 1))
!(add-atom &s (vault 1))
!(let $w (seal:seal-head &s vault vault-brand) (bind! &w (new-state $w)))
!(collapse (transform &s (once (, (take (coin 1)) (take (coin 1)) (take (vault 1)) (take (gem 1)))) took))
!(show &s)

; Each branch fires against the store the branch before it left.  A refused
; firing takes nothing, so the next branch finds its coin and is refused in
; turn; each answers the refusal, and no coin is lost.
!(bind! &v (new-space))
!(add-atom &v (coin 1))
!(add-atom &v (coin 2))
!(add-atom &v (vault 1))
!(let $w (seal:seal-head &v vault vault-brand) (bind! &w3 (new-state $w)))
!(collapse (transform &v (, (take (coin $n)) (take (vault 1))) (took $n)))
!(show &v)

; Control: without the refused take the firing commits.
!(collapse (transform &s (, (take (coin 1)) (take (gem 1))) took))
!(show &s)

; Conditions are checked at the commit.  Each firing's own code changes what a
; condition asked after the walk asked it: it fills an absence, doubles a unique,
; grows a collection, shrinks one.  That is no change for the condition, and all
; commit.
!(bind! &a (new-space))
!(add-atom &a (tok 1))
!(collapse (transform &a (once (, (take (tok $x)) (absent (done $x)) (let $_ (add-atom &a (done $x))))) (fired $x)))
!(show &a)
!(bind! &u (new-space))
!(add-atom &u (r 1))
!(add-atom &u (tok 1))
!(collapse (transform &u (once (, (take (tok $t)) (unique (r $x)) (let $_ (add-atom &u (r 2))))) (fired $x)))
!(show &u)
!(bind! &g (new-space))
!(add-atom &g (r 1))
!(add-atom &g (tok 1))
!(collapse (transform &g (once (, (take (tok $t)) (collect (r $x) $xs) (let $_ (add-atom &g (r 9))))) (fired $xs)))
!(show &g)
!(bind! &h (new-space))
!(add-atom &h (r 1))
!(add-atom &h (r 2))
!(add-atom &h (tok 1))
!(collapse (transform &h (once (, (take (tok $t)) (collect (r $x) $xs) (let $_ (remove-atom &h (r 2))))) (fired $xs)))
!(show &h)

; The same in a space that has nothing yet, when the condition is asked.
!(bind! &a3 (new-space))
!(bind! &empty (new-space))
!(add-atom &a3 (tok 1))
!(absence-filled-in-an-empty-space (collapse (transform &a3 (, (take (tok $x)) (absent &empty (done $y)) (let $_ (add-atom &empty (done $x)))) (fired $x))))
!(absence-filled-in-an-empty-space-left (show &a3) (show &empty))

; What follows the firing of another branch is one: the second does not commit,
; and its token stays.
!(bind! &a2 (new-space))
!(add-atom &a2 (tok 1))
!(add-atom &a2 (tok 2))
!(collapse (transform &a2 (, (take (tok $x)) (absent (done)) (let ok ok))
                         (let $_ (add-atom &a2 (done)) (fired $x))))
!(show &a2)

; Control: code that changes another space leaves every condition as the
; walk asked it, and the firing commits.
!(bind! &k (new-space))
!(bind! &log (new-space))
!(add-atom &k (r 1))
!(add-atom &k (tok 1))
!(collapse (transform &k (once (, (take (tok $t)) (absent (done 1)) (unique (r $x)) (collect (r $y) $ys)
                                 (let $_ (add-atom &log (seen $t))))) (fired $x $ys)))
!(show &k)
!(show &log)

; A firing into a space commits its takes and its makes together.  The
; destination seals the head the firing makes: the firing answers the
; refusal and takes nothing, whether that atom is all it makes or follows a
; part the destination admits.
!(bind! &src (new-space))
!(bind! &dst (new-space))
!(add-atom &src (job 1))
!(add-atom &dst (vault 0))
!(let $w (seal:seal-head &dst vault vault-brand) (bind! &w4 (new-state $w)))
!(collapse (transform &src (take (job $x)) (vault $x) &dst))
!(show &src)
!(show &dst)
!(collapse (transform &src (take (job $x)) (, (made $x) (vault $x)) &dst))
!(show &src)
!(show &dst)
; Control: what the destination admits is made, and the job is taken.
!(collapse (transform &src (take (job $x)) (, (made $x) (also $x)) &dst))
!(show &src)
!(show &dst)
