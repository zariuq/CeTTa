; Compile the original experiment once, leaving the cells not reached
; under ANY of its strategies free in a checked dependent function.
!(import! &self repair)
!(import! &self repair (mask:declaration mask:prepare))
!(import! &self lists (nil))
!(import-as! &self mathematics math)
!(import! &self policy (Vote))
!(import! &self consult)
!(import! &self adaptive)
!(import! &self diagnose (bright dark))
!(import! &self report)
!(import! &self report (Finding))
!(include "diagnosis.metta")
!(bind! &law (mask:prepare &m &rows &source 2))
!(let (Reusable $cells $h) &law $cells)
!(let $d (mask:declaration &law stable) (add-atom &self $d))
!(bind! &live (math:freeze))
!(bind! &cite (quote (Named stable)))

(= (revise-study $rows)
    (repair:revise &live &design &cite $rows 2))
(= (summary $change)
   (case $change
      (((Adapted $how $tree $program $proof) ($how $tree))
       ($other $other))))
(= (paper $rows (Adapted $how $tree $program $proof) $events)
   (let* (($rank &rank)
          ($report (quote (StudyReport $rows $program 2 $rank $events (nil (Pi s Finding Vote))))))
     (case (report:prepare &live $report $proof)
       (((Reviewed (Edition $s $doc $id) $claim) (Explained $id))
        ($bad $bad)))))

; All six free cells change together. The original interaction still
; fits. It must be reviewed as a new edition.
!(bind! &new (quote ((0 0 1 1) (0 1 1 0) (1 1 0 1) (1 1 1 1))))
!(bind! &kept (revise-study &new))
!(summary &kept)
!(paper &new &kept &tape)

; Column 3 of row 0 now disagrees. The history never used it.
; The old client no longer works for both choices.
!(bind! &change (quote ((0 0 1 0) (0 1 1 0) (1 1 0 1) (1 1 1 1))))
!(adaptive:audit &live &source &tape &rank)
!(report:derive &live &change &source 2)
!(bind! &trimmed (revise-study &change))
!(summary &trimmed)
!(paper &change &trimmed &tape)

; A new trial of the retained program asks the second instrument
; immediately. It does not claim the earlier choice never happened.
!(bind! &trial (let (Adapted $why $d $p $h) &trimmed (adaptive:start &live $p)))
!(bind! &prompt (consult:pull &trial Unbounded))
!(consult:describe &prompt)
!(bind! &one (consult:offer &prompt central (quote (dark zero)) &permit))
!(consult:submit &trial &prompt (consult:letter &one))
!(consult:decide &trial (consult:pull &trial Unbounded) Continue)
!(bind! &second (consult:pull &trial Unbounded))
!(consult:describe &second)
!(bind! &two (consult:offer &second west (quote (bright (succ zero))) &permit))
!(consult:submit &trial &second (consult:letter &two))
!(consult:decide &trial (consult:pull &trial Unbounded) Continue)
!(bind! &complete (consult:pull &trial Unbounded))
!(bind! &after (let (Page ($o (Finished $x $events)) complete) &complete $events))
!(paper &change &trimmed &after)
!(adaptive:replay &live &source &after)

; Reordering candidate identifiers requires new leaves. Identical
; profiles cannot be distinguished by this set of instruments.
!(summary (revise-study (quote ((0 1 1 0) (0 0 1 1) (1 1 0 1) (1 1 1 1)))))
!(summary (revise-study (quote ((0 1 1 0) (0 1 1 0) (1 1 0 1) (1 1 1 1)))))
