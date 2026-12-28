; What makes the recursive proof depend on this implementation?
; The family Reply, &law and &neutral are written in reply_depth.
!(include "reply_depth.metta")
!(import! &self interface)
!(import! &self principle)
!(import-as! &self mathematics math)
!(bind! &m (math:freeze))

; Check the whole method equation at arbitrary inputs, including the
; function which supplies both a horizon and a child at that horizon.
!(let (Equations $T $rules) (principle:equations &m Reply 0 Declared)
   (map-atom $rules (Law $label $n $rule $claim)
      (let (Judged $key $goal $result) (math:review &m $claim)
         (Equation $label (verdict $result)))))

(= (inspect-law $claim)
   (let* (((Abstract $key $slots $problem) (interface:abstract &m $claim))
          ($route (interface:translate-one &m $claim 3000000))
          ((Translation $sig $used $src (Has $term $T) $article) $route)
          ((Normal $A $proof) (type:normal (Ann $T $term))))
     (At (car-atom $problem)
         (Replayed (== $route (interface:replay &m $claim $route 3000000)))
         (Unchanged (== $claim (Has $term $T)))
         (refl-summary (Contextual 0 $proof)))))

; Two forks compute four successors of an arbitrary input. One fork
; with an unknown child opens once and keeps the remaining elimination.
!(inspect-law &law)
!(inspect-law &neutral)

; Instantiating the proof at two values uses one checked interpretation.
!(let* (($p (interface:translate-one &m &law 3000000))
        ((Ready $run) (interface:runner &m &law $p 3000000)))
   (map-atom (quote (zero (succ zero))) $n
     (let (Judged $sig $q (Normal $T $result)) (App $run (cons-atom $n ())) $result)))

; A different observer needs the original equation with the argument
; substituted, not its normal form. Both sides retain the elimination.
!(let* (($path (interface:translate-one &m &law 3000000))
        ((Ready $make) (interface:instances &m &law $path 3000000))
        ((Instance $key $args (Has $t $T) (Has $u $U)) (App $make (quote (zero)))))
   (InstanceAt $args $u (car-atom (index-atom $T 2)) (car-atom (index-atom $U 2))))
