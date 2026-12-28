; The host supplies two snapshots: a GSLT module and the experiment.
; The two monoids have distinct law instances but share their carrier.
!(import! &self algebra)
!(import! &self json)
!(bind! &module (algebra:parse-module "Algebra" (document:text &laws)))
!(bind! &ring (algebra:instance-theory &module "FreeRing"))
!(bind! &settings (json:parse (document:text &experiment)))
!(bind! &n (json:get &settings "modulus"))
!(bind! &values (json:array-items (json:get &settings "domain")))

(= (plus-n $x $y) (% (+ $x $y) &n))
(= (times-n $x $y) (% (* $x $y) &n))
(= (neg-n $x) (% (- &n $x) &n))
(= (test $op)
   (let* (($operations (("Zero" 0) ("One" 1) ("Plus" plus-n) ("Mult" $op) ("Neg" neg-n)))
          ($carrier (Carrier "Residues" &self $operations)))
     (case (algebra:check-finite-model &ring $carrier &values)
       (((CheckedFiniteModel $theory $table $stats) (RingTable &n $stats))
        ((ModelRefuted $theory $name $law $env $a $b) (Failed $law $env $a $b))
        ($other $other)))))

!(test times-n)
; Addition cannot silently serve as multiplication.
!(test plus-n)
