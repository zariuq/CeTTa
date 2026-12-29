!(import! &self identity (sym cong trans))
(: path (Definition (Id Nat zero zero) (Refl zero)))
(: other-path (Definition (Id Nat (succ zero) (succ zero)) (Refl (succ zero))))
(: step (Definition (Pi n Nat Nat) (fn n (succ n))))

; The unqualified question still asks for a function. With an equality
; as target the endpoints follow from the supplied paths.
!(let (Typed $T) (type:infer (Ref sym (Ref path))) (car-atom $T))
!(type:check (Ref sym (Ref path)) (Id Nat zero zero))
!(type:check (Ref trans (Ref path) (Ref path)) (Id Nat zero zero))
!(type:check (Ref cong Nat (Ref step) (Ref path)) (Id Nat (succ zero) (succ zero)))
!(type:normal (Ann (Id Nat zero zero) (Ref trans (Ref path) (Ref path))))
!(car-atom (type:check (Ref trans (Ref path) (Ref other-path)) (Id Nat zero (succ zero))))
!(car-atom (type:check (Ref cong Nat (Ref step) (Ref path)) (Id Nat zero zero)))

; A path can be composed with its reverse. Repeating the same path
; does not work at arbitrary endpoints.
!(type:check (fn a (fn b (fn p (Ref trans p (Ref sym p)))))
    (Pi a Nat (Pi b Nat (Pi p (Id Nat a b) (Id Nat a a)))))
!(car-atom (type:check (fn a (fn b (fn p (Ref trans p p))))
    (Pi a Nat (Pi b Nat (Pi p (Id Nat a b) (Id Nat a a))))))
!(type:check (fn a (fn b (fn p (Ref cong Nat (Ref step) p))))
    (Pi a Nat (Pi b Nat (Pi p (Id Nat a b) (Id Nat (succ a) (succ b))))))
!(type:check (fn a (fn b (fn p (Ref sym p))))
    (Pi a Nat (Pi b Nat (Pi p (Id Nat a b) (Id Nat b a)))))

; One proof about a position supplies the index, even under a binder.
(: Mark (Inductive 0 (Pi i Nat (Sort 0))
   (Constructors (first (Mark zero)) (later (Pi m Nat (Mark (succ m)))))))
(: number (Definition (Pi i Nat (Pi x (Mark i) Nat)) (fn i (fn x i))))
!(type:normal (Ref number (later zero)))
!(type:check (fn i (fn x (Ref number x))) (Pi i Nat (Pi x (Mark i) Nat)))
!(car-atom (type:check (Ref number first) Bool))
!(type:infer (Ref number zero))

; No occurrence in a later domain determines this missing argument.
(: ignore (Definition (Pi i Nat (Pi x Nat Nat)) (fn i (fn x x))))
!(type:infer (Ref ignore zero))
!(car-atom (type:check (Ref ignore zero) Nat))
!(car-atom (type:check (Ref trans (Ref other-path) (Ref other-path)) (Id Nat zero zero)))
