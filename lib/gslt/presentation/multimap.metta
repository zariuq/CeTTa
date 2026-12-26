; A declaration can have an instantiated (non-string) head. Only its
; string-keyed part enters this ordered multimap. The term index owns
; the remaining declarations and their lookup policy.
(= (gslt:str-map-build $pairs)
   (let (AstStrMap $cap $buckets) (ast:str-map-build-skip $pairs)
     (StrMap $cap $buckets)))
; A map is built above and nowhere else, so a lookup trusts its shape.
(= (gslt:str-map-get $map $key) (if (langdef:host-value? "string" $key) (gslt:text-map-get $map $key) LNil))
; The same for a key that is known to be a string
(= (gslt:text-map-get (StrMap $cap $buckets) $text)
   (gslt:bucket-get $text (index-atom $buckets (ast-internal:slot $text $cap))))
(= (gslt:bucket-get $key LNil) LNil)
(= (gslt:bucket-get $key (LCons ($k $values) $bucket))
   (if (== $k $key) $values (gslt:bucket-get $key $bucket)))
(= (gslt:str-map-buckets (StrMap $cap $buckets)) $buckets)
