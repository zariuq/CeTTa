; Send a closed term or judgment to the ordinary Relay article library.
!(import! &self (library receiver))

(: article:receive (-> Atom Atom %Undefined%))
(= (article:receive $page $request)
   (receiver:ask article $page $request))

(: article:derive (-> Atom Atom Atom Atom %Undefined%))
(= (article:derive $page $term $passes $budget)
   (article:receive $page (Derive $term $passes $budget)))

(: article:certify (-> Atom Atom Atom %Undefined%))
(= (article:certify $page $claim $budget)
   (article:receive $page (Certify $claim $budget)))
