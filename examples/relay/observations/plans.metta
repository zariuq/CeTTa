; Plans with consent. A plan asks, acts, does one thing after another, or
; does two things side by side. There are infinitely many plans, and the
; laws say which of them are the same plan.
!(import-as! &self observed-types obs)
!(import! &self observed-types (apart? example forget keep lawful? respects?
                                same? subtype? typed?))

!(include "plan_world.metta")

; 1. The types respect the laws, so they are sets of plans, not of texts.
!(lawful? (plans))
; => (Always 4)

; 2. Types combine like sets, and inclusion is decided for every plan.
!(subtype? (plans) Consented Asks)
; => (Except done)
!(subtype? (plans) (And (Not Asks) (Not Consented)) (Not (Or Asks Consented)))
; => (Always 4)
!(example (plans) (And Asks (Not Consented)))
; => (Example (both act ask))

; 3. Three programs over all plans. The checker reads these equations.
(= (ask-first $p) (then ask $p))
!(typed? (plans) ask-first Any (And Consented Asks))
; => (Always 4)

!(typed? (plans) hurry Consented Consented)
; => (Except (then ask act) gives (both ask act))

!(typed? (plans) careful Consented Consented)
; => (Always 4)
!(careful (then ask (then act (then ask act))))
; => (then ask (both act (then ask act)))

; 4. The exception to hurry is a plan. Run it: one order acts unasked.
(= (orders done) ())
(= (orders ask) (ask))
(= (orders act) (act))
(= (orders (then $p $q)) (obs:append (orders $p) (orders $q)))
(= (orders (both $p $q)) (weave (orders $p) (orders $q)))
(= (weave $xs $ys)
   (if (== $xs ()) $ys (if (== $ys ()) $xs
     (let* ((($x $more) (decons-atom $xs)) (($y $rest) (decons-atom $ys)))
       (amb (cons-atom $x (weave $more $ys)) (cons-atom $y (weave $xs $rest)))))))
!(orders (then ask act))
; => (ask act)
!(orders (hurry (then ask act)))
; => (ask act), (act ask)

; 5. For which plans is hurry safe? That question is again a type.
!(subtype? (plans) (Before hurry Consented) Consented)
; => (Always 5)
!(example (plans) (And Consented (Not (Before hurry Consented))))
; => (Example (then ask act))
!(typed? (plans) hurry (And Consented (Not Asks)) Consented)
; => (Always 5)

; 6. A program must treat equal plans alike. leader reads the left branch,
; which the laws do not distinguish from the right one.
(= (leader done) done)
(= (leader ask) ask)
(= (leader act) act)
(= (leader (then $p $q)) (leader $p))
(= (leader (both $p $q)) (leader $p))
!(respects? (plans) careful)
; => (Always 4)
!(respects? (plans) leader)
; => (Breaks (then done ask) ask gives done ask)

; 7. What has to be remembered of a plan to answer Consented, now and
; inside any larger plan? Three kinds, with the reason for each pair.
!(keep (plans) (Consented))
; => (Keep 3 (done ask act) ((Tell done act Here Consented) (Tell ask act Here Consented) (Tell done ask (then Here act) Consented)))
!(forget (plans) (Consented) (then act (both ask (then ask act))))
; => act

; 8. Equality of plans is finer than any of this. Normal forms decide it;
; the table can only tell plans apart.
!(same? (plans) (both act (both ask (then (then ask act) done))) (both (both (then ask act) ask) act))
; => (Same (both ask (both act (then ask act))))
!(same? (plans) ask (then ask ask))
; => (Undetermined (DistinctReducts ask (then ask ask)))
!(apart? (plans) ask (then ask ask))
; => Alike
!(apart? (plans) act (then ask act))
; => Apart

; 9. No verdict without a reading: peek looks inside a part.
(= (peek $p) (if (== $p ask) done $p))
!(typed? (plans) peek Consented Consented)
; => (Outside (peek ==))
