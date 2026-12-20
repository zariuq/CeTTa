; Select the third pending occurrence on a free scheduling turn.
; The two equal answers remain separate.
!(import! &self work)
!(import! &self (library lib_transform))
(= (choices) a)
(= (choices) a)
(= (choices) b)
(= (choices) c)

!(let* (($h (work-new (choices)))
        (() (work-route $h ratio))
        (() (work-budget $h 2))
        ((taken () paused) (work-take $h 1))
        ($view (work:view $h))
        ($proposal (add-atom $view (Preferred "3"))))
   (let (Proposed $ticket)
      (transform $view
         (, (Preferred $id) (Work:Pending $pick $id $parent Work:Select))
         (Proposed $pick))
      (let* ((() (work:select $h $ticket))
             (() (work-budget $h 0)))
        (work-take $h 8))))
