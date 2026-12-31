;; Prolog finds a proof, and three kernels judge it, all in one process.
;;
;;   make proof-checkers
;;   ./cetta --no-results --lang petta examples/prolog/group_theory.metta
;;
;; group_theory.pl has the laws of a group as facts and a search over them. The laws speak of the left side
;; only. Still x * i(x) = 1 follows, by a proof of seven steps through i(i(x)). The search is an ordinary
;; Prolog program, and nobody has to trust it: a wrong step is refused.
!(import! &self lib_prolog)
!(import! &self holkernel)
!(import! &self "../../lib/dk_session.metta")
!(import! &self "../../lib/lean_session.metta")
!(bind! &db (new-state (prolog:open swi)))
(= (ask $goal $answer) (prolog:query (get-state &db) $goal $answer))
!(let $file (checker:own-path "examples/prolog/group_theory.pl") (ask (quote (consult $file)) (quote loaded)))
(= (text $kind $name)
   (let ($text) (ask (quote (once (text $kind $name $text))) (quote $text)) $text))

;; ----- HOL Light -----
;; The proof comes as rows, one for each primitive step of the logic. Only the kernel makes a theorem.
(= (premises none) ())
(= (premises (one $p)) ($p))
(= (premises (two $p $q)) ($p $q))
(= (request $request) (case $request (((inst $new $old) (INST (($new $old)))) (TRANS (TRANS)) (MK_COMB (MK_COMB)) (EQ_MP (EQ_MP)) ($_ $request))))
(= (node (row $id $request $premises))
   (let* (($r (request $request)) ($p (premises $premises))) (HolNode $id $r $p)))
(= (hol-light $name)
   (let* (($_found (ask (quote (steps $name)) (quote ok)))
          ($rows (ask (quote (row $i $r $q)) (quote (row $i $r $q))))
          ($nodes (map-atom $rows $x (node $x)))
          ($last (- (size-atom $rows) 1)))
     (hol:check-dag (hol:kernel) $nodes $last)))

;; What the theorem says, with the types left out.
(= (said $term)
   (case $term
     (((A (A (c "=" $_t) $l) $r) (let* (($a (said $l)) ($b (said $r))) ($a = $b)))
      ((A (A (v "mul" $_t) $l) $r) (let* (($a (said $l)) ($b (said $r))) ($a * $b)))
      ((A (v "inv" $_t) $x) (let $a (said $x) (inverse $a)))
      ((v $name $_t) $name)
      ((L (v $name $_t) $body) (let $b (said $body) (for all $name $b))))))
(= (sequent $theorem)
   (let* (((thm $hypotheses $conclusion) (hol:sequent $theorem))
          ($laws (map-atom $hypotheses $x (said $x))) ($then (said $conclusion)) ($axioms (hol:axioms $theorem)))
     (theorem $then from $laws axioms $axioms)))

;; ----- Dedukti and Lean -----
;; Here the kernels are the definitions of the two logics, compiled to inferences of the Transform calculus.
(= (kernel $name)
   (let $file (str:concat "runtime/checkers/" (str:concat $name ".inferences.tcalc"))
     (checker:definition (checker:own-path $file))))
(= (dedukti $text)
   (let $program (kernel "dedukti") (dk-session:check-by $program (Text "group" $text))))
(= (lean $text)
   (let* (($lines (str:split "\n" $text)) ($program (kernel "lean")))
     (lean-session:check-by Session $program (Lines $lines))))

;; Each question can use the answers to those before it. The kernels get the proof by the laws alone.
(= (judged $name)
   (let* (($told (text told $name)) ($_told (println! $told))
          ($th (hol-light $name)) ($s (sequent $th)) ($_h (println! (HOL-Light $s)))
          ($d (text dedukti $name)) ($v (dedukti $d)) ($_d (println! (Dedukti $v)))
          ($l (text lean $name)) ($w (lean $l)))
     (println! (Lean $w))))
!(judged right_inverse)
!(judged right_unit)
!(judged double_inverse)
