!(include "square_law.metta")
!(bind! &answer (square:proof))
!(review &answer)
!(bind! &article
   (let (Page ((Proved (Definition $_t $p))) $_) &answer
     (reading:square &self &measure $p)))
!(reading:check &article)
