; Run from the repository root with ./cetta --lang petta examples/tcalc_growing_library.metta
; A library that grows (Family Library in examples/GrowingLibrary.module):
; - A proof established at Stage1 (S 0 + S 0 ~>* S (S 0)) is explicitly
;   transported to Stage3 and still holds and checks at Stage3.
; - A proof using Stage3's definition (quad (S 0) ~>* S (S (S (S 0)))) holds at
;   Stage3 and is refused at Stage1 (Quad is undeclared at Stage1).
; - Wrong variant: an extension (BrokenStage) that drops AddSucc is refused by
;   the cone checker.
!(import! &self "../lib/tcalc_gslt_family.metta")
!(import! &self (library lang))
!(lang:use lib3 "examples/GrowingLibrary.module" "Stage3")

(= (gl:mod) "examples/GrowingLibrary.module")
(= (gl:run $q) (gslt:run-family (gl:mod) "Library" $q LNil (rounds 0 0 80000)))

(= (gl:summary $ans)
   (case $ans
     (((Ok (prove "Nat" $from ~>* $to $_))
       (proved (lang:repr lib3 $from) ~>* (lang:repr lib3 $to)))
      ((gslt:refused $why $where) (refused $why $where))
      ($other $other))))

!(let* (($r1 (gslt:search-family (gl:mod) "Library" "stage1Proof" LNil (rounds 0 0 80000)))
        ($c1 (gslt:check-family (gl:mod) "Library" "stage1Proof" $r1 LNil 80000))
        ((Ok $only1 $q1) (gslt:read-family (gl:mod) "Library" "stage1Proof"))
        ((Ok (fixed $chain) $_q) (gslt:read-family (gl:mod) "Library" "carriedToStage3"))
        ($id (interpret (sorts) (operators) (judgments)))
        ($s1 (stage (gl:mod) "Stage1"))
        ($s2 (stage (gl:mod) "Stage2"))
        ($s3 (stage (gl:mod) "Stage3"))
        ($only1-d (diagram (stages $s1) (arrows) (cone $s1 (routes (word)))))
        ($move (along $only1-d (legs (via (to $s2 $id) (to $s3 $id))) $chain))
        ($carried (gslt:transport-transform-family $only1 $q1 $r1 $move LNil 80000))
        ($carried-checked (gslt:check-transform-family (postcompose $only1 $move) $q1 $carried LNil 80000))
        ($s3-at-3 (gl:run "stage3DefAtStage3"))
        ($s3-at-1 (gl:run "stage3DefAtStage1"))
        ((Ok (fixed $bad-d) $_qb) (gslt:read-family (gl:mod) "Library" "brokenStageMap"))
        ($bad-cone (case (gslt:check-transform-cone $bad-d LNil 80000)
                     (((gslt:refused $why $where) (refused $why $where))
                      ($other $other)))))
   (growing-library
     (stage1-proof (gl:summary $c1))
     (stage1-transported-to-stage3 (gl:summary $carried-checked))
     (stage3-def-at-stage3 (gl:summary $s3-at-3))
     (wrong-stage3-def-at-stage1 (gl:summary $s3-at-1))
     (wrong-broken-stage-cone $bad-cone)))
