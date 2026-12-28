; The first six readings fit both models. Each predicts a seventh 1.
; One model keeps returning 1, the other adds 1 to the value four
; steps back. Their first informative position is 7, counting from 0.
!(import! &self watch)
!(import! &self skill)
!(bind! &training (quote (
  (Checked a (4 5 6 1 1 1) (Recurrence (4 5 6) (1 0 0 0)))
  (Checked b (3 2 4 0 0 0) (Recurrence (3 2 4) (0 0 0 0)))
  (Checked c (2 3 4 5 3 4 5 6) (Recurrence (2 3 4 5) (1 1 0 0 0)))
  (Checked d (5 6 7 8 7 8 9 10) (Recurrence (5 6 7 8) (2 1 0 0 0))))))
!(bind! &table (let (Batch $lib 4 0 0) (skill:record-all (skill:library-empty) &training) $lib))
!(bind! &seen (quote (0 0 0 1 1 1)))
!(bind! &test (watch:forecast-test &table &seen 2 1))
!(Proposed &test)
!(watch:after-measurement &table &seen 2 1 &test 2)
!(watch:after-measurement &table &seen 2 1 &test 3)
!(bind! &new (let (Withdrew $lib a) (skill:withdraw-source &table a) $lib))
!(watch:forecast-test &new &seen 2 1)
!(watch:after-measurement &new &seen 2 1 &test 2)
!(let (Observe $n $past $votes) &test
   (watch:after-measurement &table &seen 2 1 (Observe (- $n 1) $past $votes) 2))
