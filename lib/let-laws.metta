; Ordered producer expressions with lexical binders.
!(import! &self (library receiver))

(: let-laws:receive (-> Atom Atom %Undefined%))
(= (let-laws:receive $term $request) (receiver:ask let-laws $term $request))
(: let-laws:meaning (-> Atom %Undefined%))
(= (let-laws:meaning $term) (let-laws:receive $term Meaning))
(: let-laws:prove (-> Atom %Undefined%))
(= (let-laws:prove $term) (let-laws:receive $term Step))
(: let-laws:check (-> Atom Atom Atom %Undefined%))
(= (let-laws:check $left $right $proof) (let-laws:receive $left (Check $right $proof)))
