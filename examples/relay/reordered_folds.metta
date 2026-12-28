; Two independently declared indexed families (Tape and Gate) combined in one
; theorem with a higher-order fold step and a Sort 0 -> Sort 1 path lift:
;   - Tape: parameterized Nat-indexed sequence (tnil, tcons) folded with step
;     and transparent base init : Nat := zero.
;   - Gate: proof-indexed higher-order dispatch tree (halt, ask) at w : Id (Sort 1) Nat Nat,
;     supplying the head element of Tape via open path p : Id (Sort 0) Nat Nat.
; Revisions test block reordering + unused insertion vs an actual dependency edit:
;   - &v1:         (Tape, Gate, init=0)
;   - &with-spare: (spare, Tape, Gate, init=0)
;   - &reordered:  (spare, Gate, init=0, Tape) — reordered blocks, same per-family ctor order
;   - &changed:    (Tape, Gate, init=1) — breaks the computational theorem

!(import! &self interface)
!(import-as! &self mathematics math)

!(bind! &tape-rec (quote (Record (: Tape (Inductive 1 (Pi A (Sort 0) (Pi n Nat (Sort 0)))
  (Constructors
    (tnil (Pi A (Sort 0) (Tape A zero)))
    (tcons (Pi A (Sort 0) (Pi n Nat (Pi hd A (Pi tl (Tape A n) (Tape A (succ n)))))))))))))

!(bind! &gate-rec (quote (Record (: Gate (Inductive 0 (Pi w (Id (Sort 1) Nat Nat) (Sort 2))
  (Constructors
    (halt (Pi w (Id (Sort 1) Nat Nat) (Pi out Nat (Gate w))))
    (ask (Pi w (Id (Sort 1) Nat Nat) (Pi key Nat (Pi next (Pi k Nat (Gate w)) (Gate w)))))))))))

!(bind! &init-v1 (quote (Record (: init (Definition Nat zero)))))
!(bind! &init-v2 (quote (Record (: init (Definition Nat (succ zero))))))
!(bind! &spare-rec (quote (Record (: spare (Definition Nat (succ (succ zero)))))))

!(bind! &v1 (module:install (Source &tape-rec &gate-rec &init-v1)))
!(bind! &with-spare (module:install (Source &spare-rec &tape-rec &gate-rec &init-v1)))
!(bind! &reordered (module:install (Source &spare-rec &gate-rec &init-v1 &tape-rec)))
!(bind! &changed (module:install (Source &tape-rec &gate-rec &init-v2)))

!(bind! &theorem (quote (Has
  (fn p (Id (Sort 0) Nat Nat)
    (fn step (Pi v Nat (Pi acc Nat Nat))
      (fn x Nat
        (Refl (App (App step (succ (succ x))) (App (App step x) zero))))))
  (Pi p (Id (Sort 0) Nat Nat)
    (Pi step (Pi v Nat (Pi acc Nat Nat))
      (Pi x Nat
        (Id Nat
          (IndG Tape (Params Nat) (fn k (fn t Nat))
            (Cases
              (Case tnil (Ref init))
              (Case tcons (fn k (fn hd (fn tl (fn ih (App (App step hd) ih)))))))
            (Indices (succ (succ zero)))
            (tcons Nat (succ zero)
              (IndG Gate (Params) (fn u (fn g Nat))
                (Cases
                  (Case halt (fn u (fn out out)))
                  (Case ask (fn u (fn key (fn next (fn ih (succ (App ih key))))))))
                (Indices p)
                (ask p x (fn k Nat (halt p (succ k)))))
              (tcons Nat zero x (tnil Nat))))
          (App (App step (succ (succ x))) (App (App step x) zero)))))))))

(= (verdict $res)
   (case $res
     (((Rejected $why $_q) (Rejected $why))
      ((Residual $why $_q) (Residual $why))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (check-in $mod)
   (let* (((Has $t $T) &theorem)
          ((Judged $_k $_g $r) (math:review $mod (quote (type:check $t $T)))))
     (verdict $r)))

(= (summarize-route $mod $route)
   (case $route
     (((Translation $_k $slots $_src $dst $_art)
       (Ok (not (== &theorem $dst))
           (== $route (interface:replay $mod &theorem $route 5000000))
           (map-atom $slots (Slot $label $_md $_t) $label)))
      ($other (if (== (get-metatype $other) Expression) (car-atom $other) $other)))))

(= (summarize-carry $origin $target $res)
   (let (Translation $ok $_osl $_os $od $oa) $origin
     (case $res
       (((Translation $k $_slots $_src $dst $art)
         (Carried (not (== $ok $k)) (== $oa $art) (== $od $dst)
                  (== $res (interface:replay $target &theorem $res 5000000))))
        ((SourceRefused $_why) SourceRefused)
        ($other $other)))))

; --- SUMMARY ---
!(NativeChecks
   (V1 (check-in &v1))
   (WithSpare (check-in &with-spare))
   (Reordered (check-in &reordered))
   (Changed (check-in &changed)))

!(bind! &tr-v1 (interface:translate-one &v1 &theorem 5000000))
!(bind! &tr-re (interface:translate-one &reordered &theorem 5000000))
!(bind! &tr-ch (interface:translate-one &changed &theorem 5000000))

!(let* (((Translation $_k1 $_s1 $_src1 $d1 $_a1) &tr-v1)
        ((Translation $_kr $_sr $_srcr $dr $_ar) &tr-re)
        ((Has $dt $dT) $d1)
        ($add (quote (fn v Nat (fn acc Nat (IndG Nat (Params) (fn k Nat)
                (Cases (Case zero acc) (Case succ (fn k (fn ih (succ ih))))) (Indices) v)))))
        ((Judged $_jk $_jg (Normal $_nt $val))
         (math:review &reordered (quote (type:normal (App (App (App (Ann $dT $dt) (Refl Nat)) $add) (succ zero)))))))
   (TranslationChecks
     (V1 (summarize-route &v1 &tr-v1))
     (Reordered (summarize-route &reordered &tr-re))
     (SameDst (== $d1 $dr))
     (Changed (summarize-route &changed &tr-ch))
     (ConcreteEval $val)))

!(let (Ready $send) (interface:carrier &v1 &theorem &tr-v1 5000000)
   (CarryChecks
     (CarrySpare (summarize-carry &tr-v1 &with-spare (App $send &with-spare)))
     (CarryReordered (summarize-carry &tr-v1 &reordered (App $send &reordered)))
     (CarryChanged (summarize-carry &tr-v1 &changed (App $send &changed)))))
