!(include "../allocation_law.metta")

; The program now checks only the cost before spending.
!(bind! &original (allocation-source &self))
!(remove-atom &self (quote (= (allocate $k $cap $used)
   (if (== $k 0) $used
     (chain (bid $cap) $amount
       (if (<= (+ $used $amount) $cap)
         (allocate (- $k 1) $cap (+ $used $amount))
         (empty)))))))
!(add-atom &self (quote (= (allocate $k $cap $used)
   (if (== $k 0) $used
     (chain (bid $cap) $amount
       (if (<= $used $cap)
         (allocate (- $k 1) $cap (+ $used $amount))
         (empty)))))))
!(check-allocation (allocation-source &self))
!(check-allocation &original)
!(allocate 1 4 3)
!(settle 1 4 3)
