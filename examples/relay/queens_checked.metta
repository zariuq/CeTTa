; Return the ordinary board beside the verdict for its own route.
!(include "queens.metta")
!(include "observations/queens_routes.metta")

(= (checked-queens $n)
   (let $board (place $n $n nil)
      (Solution $board (review $n $board))))

!(checked-queens 8)
