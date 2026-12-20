; Immutable string-keyed multimap backed by a flat Expression tuple of hash
; buckets. No mutable space is allocated, so repeated construction in one
; session is reclaimed with ordinary expressions.
;
;   (gslt:str-map-build PAIRS)  PAIRS is an LCons/LNil list of ($key $value).
;   (gslt:str-map-get MAP KEY)  returns an LCons/LNil list of matching values
;                               in exact source order, LNil when absent or for
;                               non-String keys. Expected O(1) lookup with full
;                               key equality checks on every bucket entry.

!(import! &self str)

(= (strmap:reverse LNil $acc) $acc)
(= (strmap:reverse (LCons $x $rest) $acc) (strmap:reverse $rest (LCons $x $acc)))

(= (strmap:to-tuple LNil) ())
(= (strmap:to-tuple (LCons $x $rest))
   (let $tail (strmap:to-tuple $rest) (cons-atom $x $tail)))

(= (strmap:pow2 $target $cap)
   (if (>= $cap $target) $cap (strmap:pow2 $target (* $cap 2))))

(= (strmap:slot $key $cap)
   (let $r (% (str:siphash13 0 0 $key) $cap)
     (if (< $r 0) (+ $r $cap) $r)))

; An entry's payload cannot be part of the sort key. HE can order
; compound values by their size before comparing the first field.
; Positions are strictly below the capacity, so each bucket has
; its own interval and the ranks within it follow source order.
(= (strmap:tag $cap $pos LNil) ())
(= (strmap:tag $cap $pos (LCons ($k $v) $rest))
   (let $tail (strmap:tag $cap (+ $pos 1) $rest)
     (if (== (get-type $k) String)
         (let $rank (+ (* (strmap:slot $k $cap) $cap) $pos)
           (cons-atom $rank $tail))
         $tail)))

; Group entries within one hash bucket by full key equality, accumulating each
; key's values in reverse and restoring exact source order once per bucket.
(= (strmap:group-push $k $v LNil) (LCons ($k (LCons $v LNil)) LNil))
(= (strmap:group-push $k $v (LCons ($k0 $vs) $rest))
   (if (== $k $k0)
       (LCons ($k0 (LCons $v $vs)) $rest)
       (LCons ($k0 $vs) (strmap:group-push $k $v $rest))))

(= (strmap:finish-bucket LNil) LNil)
(= (strmap:finish-bucket (LCons ($k $vs) $rest))
   (LCons ($k (strmap:reverse $vs LNil)) (strmap:finish-bucket $rest)))

; Each bucket ends just before LIMIT. A rank at or beyond this bound
; stays at the cursor for the next bucket. END follows every input
; rank and closes even the final run of empty buckets.
(= (strmap:build-buckets $cap $end $entries $sorted $idx $limit $acc)
   (if (> $limit $end) ()
       (let $rank (index-atom $sorted $idx)
         (if (< $rank $limit)
             (let ($k $v) (index-atom $entries (% $rank $cap))
               (strmap:build-buckets $cap $end $entries $sorted (+ $idx 1) $limit
                 (strmap:group-push $k $v $acc)))
             (let* (($bucket (strmap:finish-bucket $acc))
                    ($tail (strmap:build-buckets $cap $end $entries $sorted $idx (+ $limit $cap) LNil)))
               (cons-atom $bucket $tail))))))

(= (gslt:str-map-build $pairs)
   (let* (($entries (strmap:to-tuple $pairs))
          ($cap (strmap:pow2 (+ (size-atom $entries) 1) 8))
          ($end (* $cap $cap))
          ($tags (strmap:tag $cap 0 $pairs))
          ($tagged (cons-atom $end $tags))
          ($sorted (sort-atom $tagged)))
     (StrMap $cap (strmap:build-buckets $cap $end $entries $sorted 0 $cap LNil))))

(= (strmap:bucket-get $key LNil) LNil)
(= (strmap:bucket-get $key (LCons ($k $vs) $rest))
   (if (== $key $k) $vs (strmap:bucket-get $key $rest)))

(= (gslt:str-map-get (StrMap $cap $buckets) $key)
   (if (== (get-type $key) String)
       (strmap:bucket-get $key (index-atom $buckets (strmap:slot $key $cap)))
       LNil))
