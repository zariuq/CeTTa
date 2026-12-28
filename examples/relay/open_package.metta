; A packet carries its type and a value of that type. The value in
; this one is a function. Its domain is supplied by the packet.
!(import! &self interface)
!(import-as! &self mathematics math)
(: unpack (Definition (Pi p (Sigma T (Sort 0) T) (Fst p)) (fn p (Snd p))))
!(bind! &m (math:freeze))
!(bind! &head (quote (Call (Ref unpack) () ())))
!(bind! &packet (quote (Pair (Pi x Nat (Id Nat (App (fn y Nat y) x) x))
                            (fn x (Refl x)))))

; Inspect what the first two arguments require, without reducing
; the calculation inside the identity type. A third has no place.
!(let* (($p &packet)
        ((Answers ((Spine $path $out $reason)))
           (module:query &m (quote (type:spine (Ref unpack) ($p zero extra))))))
   (Domains (map-atom $path $step
       (case $step
         (((Input $x $A) $A)
          ((Opened $x $type)
            (let (Children ($_ (Contextual 0 $A) $_body)) (scope:view (Contextual 0 $type)) $A)))))
     $reason))

; A wrong argument leaves the package open. Repair just that argument.
!(let* (((Prepared $plan $start) (interface:prepare-prefix &m &head 2000000))
        ($p &packet)
        ((Paused (ArgumentRefused $why) $left (Prepared $kept $use))
          (App $start (Supply (quote ($p Nat)))))
        ((Prepared $proof $done) (App $use (Supply (quote (zero)))))
        ((Application $key $call $exact (Has $term $T)) (App $done View))
        ((Judged $sig $q (Normal $U $v)) (App $done Run)))
   (Repair $left (Written $T) (Normal $U $v)
     (Replay (== (App $done View)
                 (interface:replay-application &m $call $proof (App $done View) 2000000)))))
