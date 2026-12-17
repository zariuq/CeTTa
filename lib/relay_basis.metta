; Closed declarations visible to the pure checker in every Relay theory.
; Their constructors and recursive positions use the ordinary family rules.
(Declarations
  (: Nat (Inductive 0 (Sort 0)
     (Constructors
       (zero Nat)
       (succ (Pi n Nat Nat))))))
