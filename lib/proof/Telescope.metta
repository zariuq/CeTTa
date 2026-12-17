; A telescope is a dependent sequence. The view of its next binder
; supplies the domain and a function computing the rest. The visitor
; can check the incoming value and return any evidence needed there.
(= (proof:walk $view $visit $type $values)
   (if (== $values ()) (Walk $type ())
       (let* (((DomainBody $a $b) ($view $type))
              (($x $xs) (decons-atom $values))
              ($here ($visit $x $a $b))
              ((Walk $rest $steps) (proof:walk $view $visit ($b $x) $xs)))
         (Walk $rest (append $here $steps)))))

(= (proof:skip $_x $_a $_b) ())

(= (proof:specialize $view $type $values)
   (let (Walk $result ()) (proof:walk $view proof:skip $type $values) $result))
