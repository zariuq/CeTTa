import!(&self, develop, [by-cases])
import!(&self, lists, [List, nil, cons, append])
import!(&self, identity, [cong, sym, trans])
import-as!(&self, numerals, nat)

by-cases(&self, @[add, [[a, Nat], [b, Nat]], a, Nat,
    [[zero, [], b], [succ, [k, ih], succ(ih)]]])

by-cases(&self, @[add-assoc, [[a, Nat], [b, Nat], [c, Nat]], a,
    Id(Nat, Ref(add, Ref(add, a, b), c), Ref(add, a, Ref(add, b, c))),
    [[zero, [], Refl(Ref(add, b, c))],
     [succ, [k, ih], Ref(cong, fn(v, succ(v)), ih)]]])

Item :: Inductive{0, Sort{0}, Constructors{apple{Item}, bread{Item}, milk{Item}}}

by-cases(&self, @[total, [[p, Pi(i, Item, Nat)], [xs, List(Item)]], xs, Nat,
    [[nil, [], zero],
     [cons, [x, tail, ih], Ref(add, App(p, x), ih)]]])

by-cases(&self, @[total-append,
    [[p, Pi(i, Item, Nat)], [xs, List(Item)], [ys, List(Item)]], xs,
    Id(Nat, Ref(total, p, Ref(append, Item, xs, ys)),
            Ref(add, Ref(total, p, xs), Ref(total, p, ys))),
    [[nil, [], Refl(Ref(total, p, ys))],
     [cons, [x, tail, ih],
      Ref(trans,
        Ref(cong, fn(v, Ref(add, App(p, x), v)), ih),
        Ref(sym, Ref(add-assoc, App(p, x), Ref(total, p, tail), Ref(total, p, ys))))]]])

atom price{apple, 3}
atom price{bread, 5}
atom price{milk, 4}

def price-fn():
    let* $a = nat:term([$va for price{apple, $va} in &self]),
         $b = nat:term([$vb for price{bread, $vb} in &self]),
         $m = nat:term([$vm for price{milk, $vm} in &self]) in
        @fn(i, Item, IndG(Item, Params(), fn(k, Item, Nat),
            Cases(Case(apple, $a), Case(bread, $b), Case(milk, $m)), Indices(), i))

def eval-total($pf, $xs):
    let Normal($T, $val) = type:normal(Ref(total, $pf, $xs)) in nat:read($val)

bind!(&cart1, @cons(Item, apple, cons(Item, bread, nil(Item))))
bind!(&cart2, @cons(Item, milk, nil(Item)))

# Before price change
let* $p1 = price-fn(),
     $c1 = &cart1,
     $c2 = &cart2,
     $eight = nat:term(8),
     $law1 = car-atom(type:check(Ref(total-append, $p1, $c1, $c2),
         Id(Nat, Ref(total, $p1, Ref(append, Item, $c1, $c2)),
                 Ref(add, Ref(total, $p1, $c1), Ref(total, $p1, $c2))))),
     $bill1 = car-atom(type:check(Refl($eight),
         Id(Nat, Ref(total, $p1, $c1), $eight))) in
    Before(eval-total($p1, $c1), eval-total($p1, Ref(append, Item, $c1, $c2)),
           Law($law1), OldBillIs8($bill1))

# Change apple's price from 3 to 10 in &self
let* $old = [$vo for price{apple, $vo} in &self],
     $r = remove-atom(&self, @price{apple, $old}),
     $a = add-atom(&self, @price{apple, 10}) in
    Changed(apple, $old, 10)

# After price change: old bill=8 is Rejected, additivity law STILL HOLDS!
let* $p2 = price-fn(),
     $c1 = &cart1,
     $c2 = &cart2,
     $eight = nat:term(8),
     $fifteen = nat:term(15),
     $law2 = car-atom(type:check(Ref(total-append, $p2, $c1, $c2),
         Id(Nat, Ref(total, $p2, Ref(append, Item, $c1, $c2)),
                 Ref(add, Ref(total, $p2, $c1), Ref(total, $p2, $c2))))),
     $bill-old = car-atom(type:check(Refl($eight),
         Id(Nat, Ref(total, $p2, $c1), $eight))),
     $bill-new = car-atom(type:check(Refl($fifteen),
         Id(Nat, Ref(total, $p2, $c1), $fifteen))) in
    After(eval-total($p2, $c1), eval-total($p2, Ref(append, Item, $c1, $c2)),
          LawStillHolds($law2), OldBillIs8($bill-old), NewBillIs15($bill-new))
