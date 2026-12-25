; Threaded hyperpose select: with more than one worker allowed, a later cheap
; pure branch can satisfy once/select 1 before an earlier recursive branch.
; The burn count only has to exceed worker startup.

(= (burn $n)
   (if (== $n 0)
       False
       (burn (- $n 1))))

!(pragma! num-threads 2)
!(assertEqual
  (once (hyperpose ((burn 17000000000) True)))
  True)
!(assertEqual
  (select 1 (hyperpose ((burn 17000000000) ok)))
  ok)
!(assertEqual
  (once (hyperpose ((Error fair-probe fail) after-error)))
  after-error)
