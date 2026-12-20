; Hyperpose must preserve its observable bag and cancellation behavior under a
; multi-worker configuration.  Runtime receipts are constrained only by
; scheduler-independent conservation laws.

!(import! &self fs)
!(import! &self system)

(= (burn $n)
   (if (== $n 0)
       False
       (burn (- $n 1))))

!(reset-runtime-stats!)
!(pragma! num-threads 2)
!(assertEqualToResult (hyperpose ((fs:exists "tests/support/fs_fixture.txt") collapse-d)) (True collapse-d))
!(assertEqualToResult (hyperpose ((get-type (system:cwd)) system-ok)) (String system-ok))
!(assertEqualToResult (hyperpose ((superpose (collapse-a collapse-b)) collapse-c)) (collapse-a collapse-b collapse-c))
; A finite computation can finish before its peer. There must be a
; single successful witness, and it must be one of these two answers.
!(assertEqualToResult
  (let $winner (once (hyperpose ((burn 2000000) threaded-ok)))
    (or (== $winner False) (== $winner threaded-ok)))
  (True))

!(bind! &hyperpose-stats (runtime-stats!))
; Only the winner requests cancellation, even when both branches finish.
!(assertEqualToResult
  (match &hyperpose-stats
    (runtime-counter hyperpose-once-run $once)
    (match &hyperpose-stats
      (runtime-counter hyperpose-cancel-request $cancel)
      (and (> $once 0) (== $once $cancel))))
  (True))
!(assertEqualToResult
  (match &hyperpose-stats
    (runtime-counter parallel-persistent-episode-attempt $attempt)
    (match &hyperpose-stats
      (runtime-counter parallel-persistent-episode-commit $commit)
      (match &hyperpose-stats
        (runtime-counter parallel-persistent-busy-decline $busy)
        (match &hyperpose-stats
          (runtime-counter parallel-persistent-capacity-decline $capacity)
          (== $attempt (+ $commit (+ $busy $capacity)))))))
  (True))
!(assertEqualToResult
  (match &hyperpose-stats
    (runtime-counter parallel-persistent-episode-commit $commit)
    (match &hyperpose-stats
      (runtime-counter parallel-persistent-episode-complete $complete)
      (== $commit $complete)))
  (True))
