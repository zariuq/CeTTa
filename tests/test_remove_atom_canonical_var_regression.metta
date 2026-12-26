; remove-atom must remove a theorem previously stored from one match when it is
; re-observed through a separate match in the same evaluation.

!(bind! &ab (new-space))
!(add-atom &ab (: ax-1 (→ $a (→ $b $a))))
!(bind! &ss (new-space))
!(assertEqualToResult
  (match &ab (: $x1 $t1)
    (let* (
      (() (add-atom &ss (: $x1 $t1)))
      (() (match &ab (: $x2 $t2) (remove-atom &ss (: $x2 $t2)))))
      (space-len &ss)))
  (0))

; Two variables of the atom stay two, also when both are copies of one source
; variable: the atom with two variables goes, and one that holds a variable
; twice stays.
(= (opened) (box $new))
(= (both (box $a) (box $b)) (twice $a $b))
!(bind! &two (new-space))
!(add-atom &two (twice $q $r))
!(let $atom (both (opened) (opened)) (remove-atom &two $atom))
!(assertEqualToResult (space-len &two) (0))
!(bind! &one (new-space))
!(add-atom &one (twice $q $q))
!(let $atom (both (opened) (opened)) (remove-atom &one $atom))
!(assertEqualToResult (space-len &one) (1))
