; What a transaction has taken before it acted outside nobody else gets until it has ended.  A rule
; that wants it rests meanwhile, whatever else it is told, and looks again when that one has ended.
!(import! &self waiting)
!(import! &self io)
!(import! &self fs)
!(bind! &desk (new-space))
!(bind! &go (new-space))
(= (file $what $n) (atom_concat "STORE_PATH/" (atom_concat $what $n)))
(= (gives $what $n) (fs:append-text (file $what $n) "x"))
(= (sees $what $n $left)
   (if (== $left 0) never
       (if (fs:exists (file $what $n)) seen (progn (io:sleep 5) (sees $what $n (- $left 1))))))
(= (when $n) (if (fs:exists (file over $n)) after-that while-it-is-kept))

; The keeper stays until the others have been told, however long that takes, if there is a
; thread for them.
(= (stays $n) (if (== (sees here $n 40) seen) (sees told $n 4000) alone))
!(whenever (transform &go (take (keeper $n $ends))
   (let $r (collapse (catch (transaction
              (let* (($_ (once (transform &desk (take (job $n)) taken)))
                     ($_ (gives kept $n)) ($_ (stays $n)) ($_ (gives over $n)))
                (if (== $ends stands) stands (empty))))))
     (add-atom &go (ended $n $r)))))
; They are told of (open $n), which each of them reads, and then of a job that they cannot have either.
!(whenever (transform &go (take (news $n $who))
   (progn (gives here $n) (sees kept $n 1000) (add-atom &desk (open $n)) (then $n $who))))
(= (then $n one)
   (let* (($_ (io:sleep 20)) ($_ (add-atom &desk (job (other $n)))) ($_ (io:sleep 20))) (gives told $n)))
(= (then $n in-line) (add-atom &desk (looked once $n)))
; Two rules come after those that wait now, and so have their turns after them.  The first tells of
; WHAT once all have looked, and the second lets the keeper end once they have looked again.
(= (behind $n $what)
   (progn (await (transform &desk (take (looked once $n))
                    (progn (add-atom &desk $what) (add-atom &desk (looked twice $n)))))
          (await (transform &desk (take (looked twice $n)) (gives told $n)))))
(= (keep $n $ends $who)
   (progn (add-atom &desk (job $n)) (add-atom &go (keeper $n $ends)) (add-atom &go (news $n $who)) ()))
(= (keep $n $ends) (keep $n $ends one))
(= (show $n)
   (let* (($r (once (transform &go (take (ended $n $x)) $x))) ($left (collapse (match &desk (job $n) here)))
          ($rules (collapse (get-atoms (waiting &desk)))) ($len (length $rules)))
     (println! (keeper $n $r left $left rules $len))))

; it fails: the job is free again, and nothing else tells of that
!(await (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (did $x $when)))))
!(keep 1 fails)
!(show 1)

; it stands: the job is gone, and the rule waits on
!(await (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (did $x $when)))))
!(keep 2 stands)
!(show 2)
!(transform (waiting &desk) (all (take $rule)) cancelled)

; two want it: the one that has waited longer gets it.  Of two that one atom tells either can look
; first where there are several threads, so the younger one comes once the older one has looked.
!(await (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (the-older $x $when)))))
!(await (transform &desk (take (looked once 3))
   (progn (await (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (the-younger $x $when)))))
          (await (transform &desk (take (looked twice 3)) (gives told 3)))
          (add-atom &desk (looked twice 3)))))
!(keep 3 fails in-line)
!(show 3)
!(transform (waiting &desk) (all (take $rule)) cancelled)

; whether the first alternative can happen is not known before the keeper has ended
(= (choice $n)
   (await (choose (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (its-first $x $when))))
                  (transform &desk (read (another-way $n)) (let $when (when $n) (println! (its-second $n $when)))))))
!(choice 4)
!(behind 4 (another-way 4))
!(keep 4 fails in-line)
!(show 4)
!(choice 5)
!(behind 5 (another-way 5))
!(keep 5 stands in-line)
!(show 5)

; one that stays has not looked at it for good
!(whenever (transform &desk (, (read (open $x)) (take (job $x))) (let $when (when $x) (println! (did $x $when)))))
!(keep 6 fails)
!(show 6)

; and what it has fired on it remembers, although a turn that ends early has not met that
!(whenever (choose (transform &desk (, (take (job $x)) (read (open $x))) (let $when (when $x) (println! (its-first $x $when))))
                   (transform &desk (read (seen $x)) (println! (has-seen $x)))))
!(add-atom &desk (seen 7))
!(keep 7 stands)
!(show 7)
