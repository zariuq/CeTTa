; Replace the first matching value in a directory with arbitrary
; keys and values. The selector can identify a whole group of keys.
!(import! &self develop (develop))

!(develop &self (quote (
  (given (K V : Type))
  (data Match hit miss)
  (data (Directory (Key Value : Type)) none (line Key Value (Directory Key Value)))
  (data (Reply (A : Type)) absent (found A))
  (choose : Match -> V -> Reply V -> Reply V)
  (= (choose hit $v $rest) (found $v))
  (= (choose miss $v $rest) $rest)
  (next : Match -> K -> V -> V -> Directory K V -> Directory K V -> Directory K V)
  (= (next hit $k $v $new $before $after) (line $k $new $before))
  (= (next miss $k $v $new $before $after) (line $k $v $after))
  (lookup : Directory K V -> (K -> Match) -> Reply V)
  (= (lookup none $p) absent)
  (= (lookup (line $k $v $xs) $p) (choose ($p $k) $v (lookup $xs $p)))
  (change : Directory K V -> (K -> Match) -> V -> Directory K V)
  (= (change none $p $new) none)
  (= (change (line $k $v $xs) $p $new)
     (next ($p $k) $k $v $new $xs (change $xs $p $new)))
  (amend : Reply V -> V -> Reply V)
  (= (amend absent $new) absent)
  (= (amend (found $v) $new) (found $new))
)))
!(import! &self identity (cong trans sym))

; A single step shares the result of the query on this key between
; the lookup and the update. A hit stops. A miss uses the older proof.
(: change-step (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Pi p (Pi k K Match) (Pi k K (Pi old V (Pi v V
   (Pi xs (Directory K V) (Pi ys (Directory K V)
    (Pi ih (Id (Reply V) (Ref lookup K V ys p)
              (Ref amend V (Ref lookup K V xs p) v))
     (Pi b Match (Pi e (Id Match (App p k) b)
       (Id (Reply V)
         (Ref lookup K V (Ref next K V b k old v xs ys) p)
         (Ref amend V (Ref choose V b old (Ref lookup K V xs p)) v)))))))))))))
  (fn K (fn V (fn p (fn k (fn old (fn v (fn xs (fn ys (fn ih (fn b
    (IndG Match (Params)
      (fn flag (Pi e (Id Match (App p k) flag)
       (Id (Reply V)
         (Ref lookup K V (Ref next K V flag k old v xs ys) p)
         (Ref amend V (Ref choose V flag old (Ref lookup K V xs p)) v))))
      (Cases
        (Case hit (fn e (Ref cong Match (Reply V)
          (fn f (Ref choose V f v (Ref lookup K V xs p))) (App p k) hit e)))
        (Case miss (fn e (Ref trans (Reply V)
          (Ref choose V (App p k) old (Ref lookup K V ys p))
          (Ref lookup K V ys p)
          (Ref amend V (Ref lookup K V xs p) v)
          (Ref cong Match (Reply V)
            (fn f (Ref choose V f old (Ref lookup K V ys p))) (App p k) miss e)
          ih))))
      (Indices) b)))))))))))))

(: lookup-change (Definition
  (Pi K (Sort 0) (Pi V (Sort 0)
    (Pi p (Pi k K Match) (Pi v V (Pi xs (Directory K V)
      (Id (Reply V)
        (Ref lookup K V (Ref change K V xs p v) p)
        (Ref amend V (Ref lookup K V xs p) v)))))))
  (fn K (fn V (fn p (fn v (fn xs
    (IndG Directory (Params K V)
      (fn ds (Id (Reply V)
        (Ref lookup K V (Ref change K V ds p v) p)
        (Ref amend V (Ref lookup K V ds p) v)))
      (Cases
        (Case none (Refl (absent V)))
        (Case line (fn k (fn old (fn tail (fn ih
          (Ref change-step K V p k old v tail (Ref change K V tail p v) ih
                            (App p k) (Refl (App p k)))))))))
      (Indices) xs))))))))


; Disjoint selectors cannot both choose one key. No decidable
; equality or total order on the whole key type is required.
(: Disjoint (Definition
  (Pi K (Sort 0) (Pi p (Pi k K Match) (Pi q (Pi k K Match) (Sort 0))))
  (fn K (fn p (fn q (Pi k K (Pi e (Id Match (App p k) hit)
                                      (Id Match (App q k) miss))))))))

(: untouched-step (Definition
  (Pi K (Sort 0) (Pi V (Sort 0) (Pi p (Pi k K Match) (Pi q (Pi k K Match)
   (Pi apart (Ref Disjoint K p q) (Pi k K (Pi old V (Pi v V
   (Pi xs (Directory K V) (Pi ys (Directory K V)
    (Pi ih (Id (Reply V) (Ref lookup K V ys q) (Ref lookup K V xs q))
     (Pi b Match (Pi e (Id Match (App p k) b)
       (Id (Reply V)
         (Ref lookup K V (Ref next K V b k old v xs ys) q)
         (Ref lookup K V (line K V k old xs) q)))))))))))))))
  (fn K (fn V (fn p (fn q (fn apart (fn k (fn old (fn v (fn xs (fn ys (fn ih (fn b
    (IndG Match (Params)
      (fn flag (Pi e (Id Match (App p k) flag)
       (Id (Reply V)
         (Ref lookup K V (Ref next K V flag k old v xs ys) q)
         (Ref lookup K V (line K V k old xs) q))))
      (Cases
        (Case hit (fn e (J Match miss
          (fn f (fn path (Id (Reply V)
            (Ref choose V f v (Ref lookup K V xs q))
            (Ref choose V f old (Ref lookup K V xs q)))))
          (Refl (Ref lookup K V xs q))
          (App q k) (Ref sym Match (App q k) miss (App (App apart k) e)))))
        (Case miss (fn e (Ref cong (Reply V) (Reply V)
          (fn r (Ref choose V (App q k) old r))
          (Ref lookup K V ys q) (Ref lookup K V xs q) ih))))
      (Indices) b)))))))))))))))

(: untouched (Definition
  (Pi K (Sort 0) (Pi V (Sort 0)
    (Pi p (Pi k K Match) (Pi q (Pi k K Match) (Pi apart (Ref Disjoint K p q)
      (Pi v V (Pi xs (Directory K V)
        (Id (Reply V)
          (Ref lookup K V (Ref change K V xs p v) q)
          (Ref lookup K V xs q)))))))))
  (fn K (fn V (fn p (fn q (fn apart (fn v (fn xs
    (IndG Directory (Params K V)
      (fn ds (Id (Reply V)
        (Ref lookup K V (Ref change K V ds p v) q)
        (Ref lookup K V ds q)))
      (Cases
        (Case none (Refl (absent V)))
        (Case line (fn k (fn old (fn tail (fn ih
          (Ref untouched-step K V p q apart k old v tail (Ref change K V tail p v) ih
                            (App p k) (Refl (App p k)))))))))
      (Indices) xs))))))))))

(= (checked-body $name)
   (match &self (: $name (Definition $T $p)) (car-atom (type:check $p $T))))

!(checked-body lookup-change)
!(checked-body untouched)

(= (alice? $k) (if (== $k alice) hit miss))
(= (bob? $k) (if (== $k bob) hit miss))
(= (carol? $k) (if (== $k carol) hit miss))
!(bind! &old (line bob 2 (line alice 1 (line alice 0 none))))
!(bind! &new (change &old alice? 3))
!(Updated &new (lookup &new alice?))
!(Other (lookup &old bob?) (lookup &new bob?))
!(Missing (lookup (change &old carol? 7) carol?))

; A concrete inhabitant of the side condition for every selector.
; The opposite selector fails exactly where the original succeeds.
(: opposite (Definition (Pi b Match Match)
   (fn b (IndG Match (Params) (fn _ Match)
           (Cases (Case hit miss) (Case miss hit)) (Indices) b))))
(: other-keys (Definition
   (Pi K (Sort 0) (Pi p (Pi k K Match)
     (Ref Disjoint K p (fn k (Ref opposite (App p k))))))
   (fn K (fn p (fn k (fn e (Ref cong Match Match (Ref opposite) (App p k) hit e)))))))
!(checked-body other-keys)

; No unconditional preservation. At a shared key, the new value is
; observable, and an attempted disjointness proof fails.
!(car-atom (type:check (fn k (fn e (Refl hit)))
   (Ref Disjoint Nat (fn k hit) (fn k hit))))
!(Overlap (lookup &old alice?) (lookup &new alice?))
