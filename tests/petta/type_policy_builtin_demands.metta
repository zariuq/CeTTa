; Each branch retains its own argument demand. The primitive evaluates;
; the authored Atom domains receive source syntax and hold their result.
(: max (-> Atom Atom Atom))
(= (max $a $b) (RawMax $a $b))
(= (policy-operand) (progn (println! operand) 3))
(= (policy-raw-caller $unused)
   (progn ignored (max (policy-operand) 4)))
!(sort-atom (collapse (policy-raw-caller unit)))

; A failing authored result guard cannot erase the primitive's answer.
(: min (-> Number Number Number))
(= (min $a $b) rejected)
(= (policy-guarded-caller $unused) (min (+ 1 1) 3))
!(collapse (policy-guarded-caller unit))

; Source reduction, dynamic heads and completed partials retain alternatives.
!(sort-atom (collapse (reduce (max 2 4))))
!(sort-atom (collapse (let $f max ($f 2 4))))
!(sort-atom (collapse (let $value (+ 1 2)
    (let $partial (max $value) ($partial 4)))))
; A written partial head completed is its call written flat: the primitive
; and the authored equation both answer, each with its own demand, as
; (max 2 4) and (min (+ 1 1) 3) do (P-APP-4).
!(sort-atom (collapse ((max 2) 4)))
!(sort-atom (collapse ((max (policy-operand)) 4)))
!(collapse ((min (+ 1 1)) 3))
; Atom-domain partial capture remains raw; completing it must not run that code.
; The primitive raises on the raw operand.  An error inside a run-time dispatch
; fails its own path alone, so no catch sees it and the authored answer, which
; shows the operand as it was captured, remains.
!(collapse (let (Error $formal $context)
    (catch (let $partial (max (+ 1 2)) ($partial 4))) raw-partial-fault))
!(collapse (let $partial (max (+ 1 2)) ($partial 4)))

; The demanded output must not prune the mutation that enables that answer.
(= (policy-late-chain)
   (progn
      (add-atom &self (: chain (-> Atom Atom Atom Atom)))
      (add-atom &self (= (chain $a $b $c) extension-value))
      (chain (quote 1) $value (quote builtin-value))))
!(collapse (let extension-value (policy-late-chain) matched))
!(sort-atom (collapse (chain (quote 1) $value (quote builtin-value))))

; Primitive operands can themselves have builtin and authored answers.
(= (+ $a $b) 7)
!(sort-atom (collapse (max (+ 1 2) 4)))

; An if test is an application as any is: a comparison the program also
; defines answers both ways, in an equation's body as at the top level, and
; the authored answer selects the branch.  A comparison it does not define
; keeps its one answer, until the program defines it.
(= (< $a $b) True)
(= (policy-test $x) (if (< $x 0) negative (empty)))
!(collapse (policy-test 5))
(= (policy-tests $x) first)
(= (policy-tests $x) (if (< $x 0) negative (empty)))
!(collapse (policy-tests 5))
!(collapse (if (< 5 0) negative (empty)))
(= (policy-plain $x) (if (> $x 0) positive (empty)))
!(collapse (policy-plain -5))
(= (> $a $b) True)
!(collapse (policy-plain -5))
