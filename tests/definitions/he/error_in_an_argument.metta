; an argument that became an error ends the call, also where the function does not look at it
(: drop (-> %Undefined% %Undefined%))
(= (bad) (Error here reason))
(= (drop $x) dropped)
!(drop (bad))
