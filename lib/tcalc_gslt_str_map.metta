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

(= (strmap:length LNil $acc) $acc)
(= (strmap:length (LCons $_ $rest) $acc) (strmap:length $rest (+ $acc 1)))

(= (strmap:reverse LNil $acc) $acc)
(= (strmap:reverse (LCons $x $rest) $acc) (strmap:reverse $rest (LCons $x $acc)))

(= (strmap:to-tuple LNil) ())
(= (strmap:to-tuple (LCons $x $rest)) (cons-atom $x (strmap:to-tuple $rest)))

(= (strmap:pow2 $target $cap)
   (if (>= $cap $target) $cap (strmap:pow2 $target (* $cap 2))))

(= (strmap:slot $key $cap)
   (let $r (% (str:siphash13 0 0 $key) $cap)
     (if (< $r 0) (+ $r $cap) $r)))

(= (strmap:tag $cap $pos LNil) LNil)
(= (strmap:tag $cap $pos (LCons ($k $v) $rest))
   (if (== (get-type $k) String)
       (LCons ((strmap:slot $k $cap) $pos $k $v) (strmap:tag $cap (+ $pos 1) $rest))
       (strmap:tag $cap (+ $pos 1) $rest)))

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

(= (strmap:collect-slot $slot $sorted $idx $len $acc)
   (if (>= $idx $len) (Pair $idx (strmap:finish-bucket $acc))
       (let ($s $pos $k $v) (index-atom $sorted $idx)
         (if (== $s $slot)
             (strmap:collect-slot $slot $sorted (+ $idx 1) $len (strmap:group-push $k $v $acc))
             (Pair $idx (strmap:finish-bucket $acc))))))

(= (strmap:build-buckets $slot $cap $sorted $idx $len)
   (if (>= $slot $cap) LNil
       (let (Pair $next $bucket) (strmap:collect-slot $slot $sorted $idx $len LNil)
         (LCons $bucket (strmap:build-buckets (+ $slot 1) $cap $sorted $next $len)))))

(= (gslt:str-map-build $pairs)
   (let* (($n (strmap:length $pairs 0))
          ($cap (strmap:pow2 (+ $n 1) 8))
          ($tagged (strmap:to-tuple (strmap:tag $cap 0 $pairs)))
          ($sorted (sort-atom $tagged))
          ($len (size-atom $sorted))
          ($buckets (strmap:to-tuple (strmap:build-buckets 0 $cap $sorted 0 $len))))
     (StrMap $cap $buckets)))

(= (strmap:bucket-get $key LNil) LNil)
(= (strmap:bucket-get $key (LCons ($k $vs) $rest))
   (if (== $key $k) $vs (strmap:bucket-get $key $rest)))

(= (gslt:str-map-get (StrMap $cap $buckets) $key)
   (if (== (get-type $key) String)
       (strmap:bucket-get $key (index-atom $buckets (strmap:slot $key $cap)))
       LNil))
