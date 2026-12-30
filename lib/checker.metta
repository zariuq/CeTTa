; Ask the ordinary Relay proof receiver. All operands are data.
!(import! &self (library receiver))

(: checker:receive (-> Atom Atom %Undefined%))
(= (checker:receive $page $request)
   (receiver:ask checker $page $request))

(: checker:check (-> Atom Atom Atom %Undefined%))
(= (checker:check $page $claim $budget)
   (checker:receive $page (For $claim $budget)))

(: checker:infer (-> Atom Atom Atom %Undefined%))
(= (checker:infer $page $inputs $budget)
   (checker:receive $page (Infer $inputs $budget)))
