; The same experiment, programmed over two inspectable models.
!(import! &self science (explain investigate revise synthesize))

; Draw a fair bit once, then keep it. The repeated rows are deliberate.
(Edge early start read 0 zero)
(Edge early start read 1 one)
(Edge early zero read 0 zero)
(Edge early zero read 0 zero)
(Edge early one read 1 one)
(Edge early one read 1 one)

; Draw afresh on each read.
(Edge late start read 0 start)
(Edge late start read 1 start)

!(explain 2 early late (quote (read)))
!(explain 2 early late (quote (read read)))
!(synthesize 2 early late (quote (read)) 1)

; The recorded instrument can be sampled only once at each step.
!(bind! &trial (world:new (quote ((State first) (Next first read 0 second) (Next second read 0 last)))))
!(investigate &trial 2 early late (quote (read)) 3)
!(world:facts &trial)
!(investigate &trial 2 early late (quote (read)) 3)
!(revise 2 early late (quote (read read)) (quote (1 0)))
!(revise 2 early late (quote (read read)) (quote (1 2)))
