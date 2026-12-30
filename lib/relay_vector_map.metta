!(import! &self vectors (Cons Nil Vec))
!(import-as! &self mathematics math)
!(import! &self identity (cong))

(: vmap (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi f (Pi x A B)
    (Pi n Nat (Pi v (Vec A n) (Vec B n))))))
  (fn A (fn B (fn f (fn n (fn v
    (IndG Vec (Params A) (fn k (fn xs (Vec B k)))
      (Cases (Case Nil (Nil B))
        (Case Cons (fn k (fn x (fn tail (fn rest (Cons B k (App f x) rest)))))))
      (Indices n) v))))))))

(: vcompose (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
     (Pi f (Pi x A B) (Pi g (Pi y B C) (Pi a A C))))))
  (fn A (fn B (fn C (fn f (fn g (fn x (App g (App f x))))))))))

; A fusion witness for each vector; this is not equality of programs.
(: vmap-fusion (Definition
  (Pi A (Sort 0) (Pi B (Sort 0) (Pi C (Sort 0)
    (Pi f (Pi x A B) (Pi g (Pi y B C) (Pi n Nat (Pi v (Vec A n)
      (Id (Vec C n)
        (Ref vmap B C g n (Ref vmap A B f n v))
        (Ref vmap A C (Ref vcompose A B C f g) n v)))))))))
  (fn A (fn B (fn C (fn f (fn g (fn n (fn v
    (IndG Vec (Params A)
      (fn k (fn xs
        (Id (Vec C k)
          (Ref vmap B C g k (Ref vmap A B f k xs))
          (Ref vmap A C (Ref vcompose A B C f g) k xs))))
      (Cases
        (Case Nil (Refl (Nil C)))
        (Case Cons
          (fn k (fn x (fn tail (fn ih
            (Ref cong (Vec C k) (Vec C (succ k))
              (fn rest (Cons C k (App g (App f x)) rest))
              (Ref vmap B C g k (Ref vmap A B f k tail))
              (Ref vmap A C (Ref vcompose A B C f g) k tail)
              ih)))))))
      (Indices n) v))))))))))

; Review once at arbitrary length and data. A consumer that reads the
; source or the intermediate vector can distinguish the two programs.
(= (vmap:plan $A $B $C $f $g)
   (let* (($source (quote (fn n (fn v (Ref vmap $B $C $g n (Ref vmap $A $B $f n v))))))
          ($target (quote (fn n (fn v (Ref vmap $A $C (Ref vcompose $A $B $C $f $g) n v)))))
          ($proof (quote (Ref vmap-fusion $A $B $C $f $g))))
     (VectorPlan $A $C $source $target $proof)))

(= (vmap:judge (VectorPlan $A $C $source $target $proof))
   (let $claim (quote
      (Pi n Nat (Pi v (Vec $A n) (Id (Vec $C n)
         (App (App (Ann (Pi k Nat (Pi x (Vec $A k) (Vec $C k))) $source) n) v)
         (App (App (Ann (Pi k Nat (Pi x (Vec $A k) (Vec $C k))) $target) n) v)))))
     (type:check $proof $claim)))

(= (vmap:observe $observer $plan $size $xs)
   (case $plan
     (((VectorPlan $A $C $source $target $proof)
       (case $observer
         ((source $source)
          (proposal $target)
          (witness $proof)
          (result
            (case (vmap:judge $plan)
              (((Checked $T)
                 (type:normal (App (App
                   (Ann (Pi k Nat (Pi x (Vec $A k) (Vec $C k))) $target) $size) $xs)))
               ((Rejected $why $where) (NotLicensed $why))
               ($waiting (Unresolved $waiting)))))
          ($other (UnknownObservation $observer)))))
      ($bad InvalidPlan))))

; Materialize source, target and open proof in one immutable theory.
; Nat is supplied by the receiver's ordinary basis. Keep all other
; mathematical dependencies. No caller equation or grant is imported.
(= (vmap:document (VectorPlan $A $C $src $dst $proof))
   (let* (($sig (quote (Pi n Nat (Pi v (Vec $A n) (Vec $C n)))))
          ($goal (quote (Pi n Nat (Pi v (Vec $A n) (Id (Vec $C n)
             (Ref vmap-original n v) (Ref vmap-fused n v))))))
          ($tail (quote ((Record (: vmap-original (Definition $sig $src)))
                         (Record (: vmap-fused (Definition $sig $dst)))
                         (Record (: vmap-agree (Definition $goal $proof)))))))
     (math:document $tail)))

(= (vmap:install $plan) (module:install (vmap:document $plan)))

(= (vmap:run $module $n $xs)
   (module:query $module (quote (type:normal (Ref vmap-fused $n $xs)))))
