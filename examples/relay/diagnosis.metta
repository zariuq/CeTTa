; Four possible fault locations, four instruments. No fixed pair
; of columns separates all the rows. A first observation tells
; the scientist which instruments can discriminate the survivors.
!(import! &self diagnose)
!(import! &self diagnose (bright dark ReadingBit))
!(import-as! &self mathematics math)
!(import! &self consult)
!(import! &self adaptive)
!(import! &self readiness (preferReady))

!(bind! &rows (quote ((0 0 0 1) (0 1 0 0) (1 0 0 0) (1 0 1 0))))
!(diagnose:design &rows 1)
!(bind! &design (diagnose:design &rows 2))
!(let $tree &design $tree)
!(bind! &source (diagnose:program &design))
!(let $p &source (type:infer $p))
!(bind! &m (math:freeze))
; Check every scenario against the compiled client in this module.
!(bind! &proofs (diagnose:verify &m &rows &source 2))
!(let (Verified $claims) &proofs (size-atom $claims))
!(diagnose:verify &m &rows &source 1)
!(bind! &permit (quote (Has (Refl zero) (Id Nat zero zero))))
!(bind! &rank (quote (Ref preferReady Nat (fn i (ReadingBit i)) Nat)))
!(bind! &run (adaptive:start &m &source))

!(bind! &first (consult:pull &run Unbounded))
!(consult:describe &first)
!(bind! &a (consult:offer &first central (quote (dark zero)) &permit))
!(consult:submit &run &first (consult:letter &a))
!(consult:decide &run (consult:pull &run Unbounded) Continue)

; Alternatives are checked programs. A recommendation runs neither.
!(bind! &fork (consult:pull &run Unbounded))
!(consult:events &fork)
!(consult:describe &fork)
!(adaptive:suggest &fork &rank)
!(consult:choose &run &fork (adaptive:suggest &fork &rank))
!(bind! &next (consult:pull &run Unbounded))
!(consult:events &next)
!(consult:describe &next)
!(consult:offer &next west (quote (bright zero)) &permit)

; Withdrawal does not cause a switch to an unrequested instrument.
!(bind! &b (consult:offer &next west (quote (bright (succ zero))) &permit))
!(consult:submit &run &next (consult:letter &b))
!(bind! &wait (consult:pull &run Unbounded))
!(consult:withdraw &b)
!(consult:decide &run &wait Continue)
!(bind! &retry (consult:pull &run Unbounded))
!(consult:describe &retry)
!(bind! &c (consult:offer &retry west (quote (bright (succ zero))) &permit))
!(consult:submit &run &retry (consult:letter &c))
!(consult:decide &run (consult:pull &run Unbounded) Continue)
!(bind! &end (consult:pull &run Unbounded))
!(bind! &tape (let (Page ($o (Finished $x $events)) complete) &end $events))
!(let $es &tape $es)
!(adaptive:audit &m &source &tape &rank)

; Suppose the other method now returns an immediate hypothesis.
; Replay the old observations, then separately re-evaluate the strategy.
; Neither test certifies the new hypothesis or consults a participant.
!(bind! &revision
   (let (Probe $i (Either $a $b) $other) &design
      (diagnose:program (quote (Probe $i (Either $a (Identified 1)) $other)))))
!(adaptive:replay &m &revision &tape)
!(adaptive:audit &m &revision &tape &rank)
!(diagnose:verify &m &rows &revision 2)
!(consult:state &b)
!(take &run 1)
