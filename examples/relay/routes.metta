!(import-as! &self effects program)
!(import! &self effects (AskFor handle Return))

; Both routes certify the same endpoint. Route is a family of records,
; not an identity axiom between the people or the observations.
(: Route (Inductive 0 (Pi dest Nat (Sort 0))
     (Constructors (North (Pi n Nat (Route n))) (South (Pi n Nat (Route n))))))

(= (directions $n) (amb (North $n) (South $n)))
(= (travel $n)
   (let $route (quote (fn target Nat (Route target)))
     (quote (AskFor Nat $route (Route $n) $n
               (fn proof (Return Nat $route (Route $n) proof))))))
!(handle directions (travel (succ zero)))

; A second client needs only the destination. There are still two
; occurrences; it may forget the route without merging the occurrences.
(= (arrival $n)
   (let (Normal $type $p)
      (program:bind (travel $n) Nat
        (quote (fn proof (Return Nat (fn target Nat (Route target)) Nat $n))))
     $p))
!(handle directions (arrival (succ zero)))
!(type:equal (Route (succ zero)) (North (succ zero)) (South (succ zero)))
!(type:check (North zero) (Route (succ zero)))
