; Fixed two-block typing question across three immutable module versions:
;   - Block 1: (Id Nat (Ref f (Ref a1)) (Ref f (Ref a2)))   [defs: f, a1, a2]
;   - Block 2: (Id Nat (Ref g (Ref b1)) (Ref g (Ref b2)))   [defs: g, b1, b2]
; Versions:
;   - &v1 : f=const 0, a1=0, a2=1; g=const 0, b1=0, b2=0
;           -> reasons (f g), (f b1 b2); (Without (f)) is Unresolved.
;   - &v2 : edit a2 := 0 (old proofs still carry & replay; (Without (f)) reopens
;           to yield new reasons (g a1 a2) and (a1 a2 b1 b2)).
;   - &v3 : edit f := id (kills old proofs (f g), (f b1 b2); reopened proofs survive).

!(import! &self interface)
!(import! &self reasons)

(= (make-ver $f-body $a2-val)
   (module:install (quote (Source
     (Record (: a1 (Definition Nat zero)))
     (Record (: a2 (Definition Nat $a2-val)))
     (Record (: f  (Definition (Pi x Nat Nat) $f-body)))
     (Record (: b1 (Definition Nat zero)))
     (Record (: b2 (Definition Nat zero)))
     (Record (: g  (Definition (Pi x Nat Nat) (fn x zero))))))))

!(bind! &v1 (make-ver (quote (fn x zero)) (quote (succ zero))))
!(bind! &v2 (make-ver (quote (fn x zero)) zero))
!(bind! &v3 (make-ver (quote (fn x x))    zero))

!(bind! &claim (quote (Has
  (Pair (Refl (Ref f (Ref a1))) (Refl (Ref g (Ref b1))))
  (Sigma p (Id Nat (Ref f (Ref a1)) (Ref f (Ref a2)))
           (Id Nat (Ref g (Ref b1)) (Ref g (Ref b2)))))))

(= (show-row $row)
   (case $row
     (((Reason $ns $_p) (Via $ns))
      ((Unresolved $u $why) (Unresolved $u $why))
      ($bad $bad))))

(= (carry-status $res)
   (case $res
     (((Reason $ns $_p) (Kept $ns))
      ((Rejected $why) (Rejected $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (replayed-in $m $res)
   (case $res
     (((Reason $_ns $pkt) (== $pkt (interface:replay $m &claim $pkt 500000)))
      ($other False))))

(= (drain-reasons $w)
  (case (App $w Next)
     ((Done $w)
      ((Yield $row $next) (drain-reasons $next)))))

; --- SUMMARY ---
!(let* (($s1 (reasons:search &v1 &claim 500000))
        ((Page ($r1-first) $st1a) (take $s1 1))
        ((Page $r1-rest $st1b)    (take $s1 20))
        ($s2 (reasons:search &v2 &claim 500000))
        ((Page ($r2-first) $st2a) (take $s2 1))
        ((Page ($r2-second) $st2b) (take $s2 1))
        ((Page $r2-rest $st2c)    (take $s2 20))
        ($s3 (reasons:search &v3 &claim 500000))
        ((Page ($r3-first) $st3a) (take $s3 1))
        ((Page $r3-rest $st3b)    (take $s3 20))
        ($c12-first  (reasons:carry &v1 &v2 &claim $r1-first 500000))
        ($c13-first  (reasons:carry &v1 &v3 &claim $r1-first 500000))
        ($c23-old    (reasons:carry &v2 &v3 &claim $r2-first 500000))
        ($c23-reopen (reasons:carry &v2 &v3 &claim $r2-second 500000))
        ((Has $ct $cT) &claim)
        ((Answers ($u1-no-f)) (module:query &v1 (quote (type:uses $ct $cT (Without (f))))))
        ((Answers ($u2-no-f)) (module:query &v2 (quote (type:uses $ct $cT (Without (f)))))))
   (ReopeningReasons
     (V1 (First $st1a (show-row $r1-first)) (Rest $st1b (map-atom $r1-rest $x (show-row $x))))
     (V2 (First $st2a (show-row $r2-first))
         (Second $st2b (show-row $r2-second))
         (Rest $st2c (map-atom $r2-rest $x (show-row $x))))
     (V3 (First $st3a (show-row $r3-first)) (Rest $st3b (map-atom $r3-rest $x (show-row $x))))
     (WithoutF
       (InV1 (case $u1-no-f (((Residual $why $_q) (Residual $why)) ($o $o))))
       (InV2 $u2-no-f))
     (Carry
       (OldV1ToV2 (carry-status $c12-first) (Replayed (replayed-in &v2 $c12-first)))
       (OldV1ToV3 (carry-status $c13-first))
       (OldV2ToV3 (carry-status $c23-old))
       (ReopenedV2ToV3 (carry-status $c23-reopen) (Replayed (replayed-in &v3 $c23-reopen))))))

; Keep one investigation through the same two edits. Each new
; receiver first checks the old articles and reopens the gaps.
!(let* (((Ready $root) (reasons:retain &v1 &claim 500000))
        ($old (drain-reasons $root))
        ((Revised $a $b $p) (App $old (At &v2 500000)))
        ($second (drain-reasons $p))
        ((Revised $c (Lost $d) $q) (App $second (At &v3 500000)))
        ($third (drain-reasons $q)))
  (Saved (App $old View) $a $b (App $p View) (App $second View)
        $c (map-atom $d (Drop $s $why) $s) (App $third View)))
