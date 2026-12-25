; Transform premise reads in extended HE: stale counts and locks invalidate
; after a firing, while pure reads and multi-branch hyperpose choices let
; every job fire once.
!(import! &self (library lib_transform))
(= (len $xs) (let $v $xs (size-atom $v)))

!(bind! &counted (new-space))
!(add-atom &counted (tok 1))
!(add-atom &counted (tok 2))
!(add-atom &counted (tok 3))
(= (how-many)
   (let $xs (collapse (hyperpose ((match &counted (tok $y) $y)
                                  (match &counted (none $y) $y))))
     (size-atom $xs)))
!(stale-count
  (let $r (collapse (transform &counted (, (let $k (how-many)) (take (tok $x))) (was $k)))
    (sort-atom $r))
  (len (collapse (get-atoms &counted))))

!(bind! &lock (new-space))
!(add-atom &lock (want 1))
!(add-atom &lock (want 2))
!(add-atom &lock (want 3))
(= (held)
   (let $xs (collapse (hyperpose ((match &lock (holds $y) $y)
                                  (match &lock (holds $z) $z))))
     (size-atom $xs)))
!(one-holder
  (len (collapse (transform &lock (, (let 0 (held)) (take (want $x))) (holds $x) &lock)))
  (len (collapse (match &lock (holds $y) $y))))

!(bind! &jobs (new-space))
!(add-atom &jobs (job 1))
!(add-atom &jobs (job 2))
!(add-atom &jobs (task 3))
!(add-atom &jobs (task 4))
(= (next) (hyperpose ((match &jobs (job $y) $y) (match &jobs (task $y) $y))))
!(every-job
  (let $r (collapse (transform &jobs (, (let $x (next)) (take ($kind $x))) (done $x)))
    (sort-atom $r))
  (len (collapse (get-atoms &jobs))))

!(bind! &more (new-space))
!(add-atom &more (job 1))
!(add-atom &more (job 2))
!(add-atom &more (job 3))
(= (following) (match &more (job $y) $y))
!(pure-match
  (let $r (collapse (transform &more (, (let $x (following)) (take (job $x))) (d $x)))
    (sort-atom $r))
  (len (collapse (get-atoms &more))))
