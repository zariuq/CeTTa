; Three experiments share one instrument. Each returns it before
; another uses it. The reports may be published as a single round.
!(bind! &lab (world:new (quote ((Instrument) (Job a) (Job b) (Job c)))))
!(bind! &a (world:grant &lab (quote (Transform
  ((step one) (transform experiment (take (Instrument) (Job a))
                              (make (Instrument) (Report a)))) (observe Instrument Job Report)))))
!(bind! &b (world:grant &lab (quote (Transform
  ((step one) (transform experiment (take (Instrument) (Job b))
                              (make (Instrument) (Report b)))) (observe Instrument Job Report)))))
!(bind! &c (world:grant &lab (quote (Transform
  ((step one) (transform experiment (take (Instrument) (Job c))
                              (make (Instrument) (Report c)))) (observe Instrument Job Report)))))

; Inspect both certificates. They have different check counts and
; identical next stores. A change to just one permission blocks both.
!(bind! &short (Joint (cover 3) &a &b &c))
!(bind! &long (Joint 12 &a &b &c))
!(bind! &u (propose &short))
!(bind! &v (propose &long))
!(preview &u)
!(preview &v)
!(world:revoke &lab &c)
!(commit &short &u)
!(commit &long &v)
!(world:facts &lab)

; Publish a fresh proposal using the remaining grants.
!(bind! &approved (Joint (cover 2) &a &b))
!(commit &approved (propose &approved))
!(world:facts &lab)
