; A declaration can have an instantiated (non-string) head. Only its
; string-keyed part enters this ordered multimap. The term index owns
; the remaining declarations and their lookup policy.
(= (gslt:str-map-build $pairs)
   (let (AstStrMap $cap $buckets) (ast:str-map-build-skip $pairs)
     (StrMap $cap $buckets)))
(= (gslt:str-map-get (StrMap $cap $buckets) $key)
   (ast:str-map-get-all (AstStrMap $cap $buckets) $key))
(= (gslt:str-map-buckets (StrMap $cap $buckets)) $buckets)
