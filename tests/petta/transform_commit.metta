; A firing commits against the store it is validated on: every atom it reads
; is stored when it commits, and its takes leave together or not at all.
!(import! &self (library lib_transform))
!(import! &self seal)
(= (show $s) (sort-atom (collapse (get-atoms $s))))

; Reads are checked at the commit.  The extension's code removes the atom the
; kernel read before the commit: the firing does not commit and its token
; stays.
!(bind! &c (new-space))
!(add-atom &c (r 1))
!(add-atom &c (tok 1))
!(read-removed (collapse (transform &c (, (read (r $x)) (once (, (take (tok $x)) (let $_ (remove-atom &c (r $x)))))) (fired $x))))
!(read-removed-left (show &c))

; The same with reads alone.
!(bind! &d (new-space))
!(add-atom &d (r 1))
!(reads-alone (collapse (transform &d (, (read (r $x)) (once (let $_ (remove-atom &d (r $x))))) (seen $x))))
!(reads-alone-left (show &d))

; Branches continued in turn: the first branch's firing raises a flag, and
; the second branch's own code then removes the atom that branch read.  The
; second branch does not commit; its token stays.
!(bind! &b (new-space))
!(add-atom &b (r 1))
!(add-atom &b (r 2))
!(add-atom &b (tok 1))
!(add-atom &b (tok 2))
!(later-branch (collapse (transform &b (, (read (r $x)) (take (tok $x))
                                          (let ok (if (== (collapse (match &b (flag) x)) ()) ok
                                                      (let $_ (remove-atom &b (r $x)) ok))))
                          (let $_ (add-atom &b (flag)) (fired $x)))))
!(later-branch-left (show &b))

; Control: code that leaves the atom read alone, and removes another, commits.
!(bind! &e (new-space))
!(add-atom &e (r 1))
!(add-atom &e (tok 1))
!(add-atom &e (other))
!(read-kept (collapse (transform &e (, (read (r $x)) (once (, (take (tok $x)) (let $_ (remove-atom &e (other)))))) (fired $x))))
!(read-kept-left (show &e))

; Takes commit together.  The firing's last take is refused, its head being
; sealed: the firing raises the refusal and the coin its first take took is
; back.
!(bind! &s (new-space))
!(add-atom &s (coin 1))
!(add-atom &s (gem 1))
!(add-atom &s (vault 1))
!(let $w (seal:seal-head &s vault vault-brand) (bind! &w (new-state $w)))
!(case (catch (collapse (transform &s (, (take (coin 1)) (take (gem 1)) (take (vault 1))) took)))
   (((Error $c $why) (refused $why)) ($r (committed $r))))
!(refused-left (show &s))
; Control: without the refused take the firing commits.
!(control (collapse (transform &s (, (take (coin 1)) (take (gem 1))) took)))
!(control-left (show &s))

; The same where the first take is a prepared selection: a stored atom with a
; variable.  The refused take returns it.
!(bind! &t (new-space))
!(add-atom &t (coin $z))
!(add-atom &t (vault 1))
!(let $w (seal:seal-head &t vault vault-brand) (bind! &w2 (new-state $w)))
!(case (catch (collapse (transform &t (, (take (coin $c)) (take (vault 1))) took)))
   (((Error $c $why) (refused-prepared $why)) ($r (committed-prepared $r))))
!(prepared-left (size-atom (collapse (match &t (coin $v) $v))))

; A prepared take is refused as remove-atom refuses: the stored atom it
; takes holds a variable, and its head is sealed.  Nothing leaves, whether
; the sealed take is the firing's only take or its first.
!(bind! &p (new-space))
!(add-atom &p (vault $z))
!(add-atom &p (coin 1))
!(let $w (seal:seal-head &p vault vault-brand) (bind! &w5 (new-state $w)))
!(case (catch (remove-atom &p (vault $v)))
   (((Error $c $why) (remove-refused $why)) ($r (removed $r))))
!(case (catch (collapse (transform &p (take (vault $v)) took)))
   (((Error $c $why) (take-refused $why)) ($r (take-committed $r))))
!(case (catch (collapse (transform &p (, (take (vault $v)) (take (coin 1))) took)))
   (((Error $c $why) (first-refused $why)) ($r (first-committed $r))))
!(sealed-left (size-atom (collapse (match &p (vault $v) $v))) (size-atom (collapse (match &p (coin 1) x))))

; Conditions are asked again at the commit.  Each firing's code changes what
; a condition asked after the walk asked it: it fills an absence, doubles a
; unique, grows a collection, shrinks one.  None commits, and its token
; stays.
!(bind! &a (new-space))
!(add-atom &a (tok 1))
!(absence-filled (collapse (transform &a (once (, (take (tok $x)) (absent (done $x)) (let $_ (add-atom &a (done $x))))) (fired $x))))
!(absence-filled-left (show &a))
!(bind! &u (new-space))
!(add-atom &u (r 1))
!(add-atom &u (tok 1))
!(unique-doubled (collapse (transform &u (once (, (take (tok $t)) (unique (r $x)) (let $_ (add-atom &u (r 2))))) (fired $x))))
!(unique-doubled-left (show &u))
!(bind! &g (new-space))
!(add-atom &g (r 1))
!(add-atom &g (tok 1))
!(collection-grown (collapse (transform &g (once (, (take (tok $t)) (collect (r $x) $xs) (let $_ (add-atom &g (r 9))))) (fired $xs))))
!(collection-grown-left (show &g))
!(bind! &h (new-space))
!(add-atom &h (r 1))
!(add-atom &h (r 2))
!(add-atom &h (tok 1))
!(collection-shrunk (collapse (transform &h (once (, (take (tok $t)) (collect (r $x) $xs) (let $_ (remove-atom &h (r 2))))) (fired $xs))))
!(collection-shrunk-left (show &h))

; Control: code that changes another space leaves every condition as the
; walk asked it, and the firing commits.
!(bind! &k (new-space))
!(bind! &log (new-space))
!(add-atom &k (r 1))
!(add-atom &k (tok 1))
!(conditions-kept (collapse (transform &k (once (, (take (tok $t)) (absent (done 1)) (unique (r $x)) (collect (r $y) $ys)
                                                   (let $_ (add-atom &log (seen $t))))) (fired $x $ys))))
!(conditions-kept-left (show &k) (show &log))

; A firing into a space commits its takes and its makes together.  The
; destination seals the head the firing makes: the firing raises the
; refusal and takes nothing, whether that atom is all it makes or follows a
; part the destination admits.
!(bind! &src (new-space))
!(bind! &dst (new-space))
!(add-atom &src (job 1))
!(add-atom &dst (vault 0))
!(let $w (seal:seal-head &dst vault vault-brand) (bind! &w4 (new-state $w)))
!(case (catch (collapse (transform &src (take (job $x)) (vault $x) &dst)))
   (((Error $c $why) (into-refused $why)) ($r (into-committed $r))))
!(into-refused-left (show &src) (show &dst))
!(case (catch (collapse (transform &src (take (job $x)) (, (made $x) (vault $x)) &dst)))
   (((Error $c $why) (part-refused $why)) ($r (part-committed $r))))
!(part-refused-left (show &src) (show &dst))
; Control: what the destination admits is made, and the job is taken.
!(into-control (collapse (transform &src (take (job $x)) (, (made $x) (also $x)) &dst)))
!(into-control-left (show &src) (show &dst))
