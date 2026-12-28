!(import! &self (library lib_memo))

!(memoize emit)
(= (emit $x) (add-atom &self (seen $x)))

; Computing the function writes once. Replaying its result does not.
!(emit 1)
!(emit 1)
!(collapse (match &self (seen 1) hit))
!(get-memoize-stats)

;; Extended observes later data writes. Both profiles replay a
;; completed memo without repeating the generator's own effects.
(drink tea)
!(memoize drinks 1)
(= (drinks $x)
   (let $_ (add-atom &self (checked $x)) (collapse (match &self (drink $y) $y))))
!(drinks a)
!(drinks a)
!(add-atom &self (drink juice))
!(drinks a)
!(drinks a)
!(collapse (match &self (checked $x) $x))
