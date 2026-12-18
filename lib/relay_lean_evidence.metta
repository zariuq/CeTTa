!(import! &self lib_lean)

; Keep the exact request and the mathematical judgment distinct. The
; hashes identify documents for inspection; they do not prove anything.
(= (lean:replay $source $mmb $policy)
   (case (lean:check-receipt $source $mmb $policy)
     (((Replayed $selected $basis $judgment)
         (Evidence (document:info $source) (document:info $mmb)
                   $basis $selected $judgment))
      ($other $other))))

; Ask for the final declaration under a particular name. Reconstruct
; the judgment from the documents before observing the returned root.
(= (lean:replay-for $source $mmb $policy $requested)
   (let $review (lean:replay $source $mmb $policy)
      (case $review
        (((Evidence $s $p $base $chosen
            (Checked (Root $actual) $statement $proof $count $assumptions $engine))
          (if (== $actual $requested) $review (DifferentRoot $requested $actual)))
         ($other $other)))))
