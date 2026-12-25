; A station can report high, low or no reading. Whether missing
; information calls for waiting or for review is a revisable policy.
!(import! &self build)
!(import! &self image)
(= (station $type $value)
   (module:install (quote (Source
       (Record (: Reading (Inductive 0 (Sort 0)
                   (Constructors (low Reading) (high Reading) (unknown Reading)))))
       (Record (: Response (Inductive 0 (Sort 0)
                   (Constructors (wait Response) (review Response)))))
       (Record (: fallback (Definition $type $value)))))))
!(bind! &initial (station Response wait))
!(bind! &new (station Response review))
!(bind! &rules (quote ((On Reading (Source
    (Record (: rec.advise (Pi r Reading Response)))
    (Record (= (rec.advise unknown) (Ref fallback)))
    (Record (= (rec.advise high) review))
    (Record (= (rec.advise low) wait)))))))
!(bind! &first (build:start &initial &rules))
!(build:report &first)
!(module:query (build:module &first) (quote (rec.advise unknown)))

; Same methods, new meaning. Recheck even the branches not called.
!(bind! &later (build:revise &first &new &rules))
!(build:report &later)
!(module:query (build:module &later) (quote (rec.advise unknown)))
!(module:query (build:module &later) (quote (Ref rec.advise unknown)))
!(build:report (build:revise &later (station Nat zero) &rules))

; Revise a single equation. Continue to refer to the first module.
!(bind! &all (quote ((On Reading (Source
    (Record (: rec.advise (Pi sample Reading Response)))
    (Record (= (rec.advise low) review))
    (Record (= (rec.advise high) review))
    (Record (= (rec.advise unknown) (Ref fallback))))))))
!(bind! &last (build:revise &later &new &all))
!(build:report &last)
!(module:query (build:module &last) (quote (rec.advise low)))
!(module:query (build:module &first) (quote (rec.advise low)))

; Retain the expected source and output keys separately from the image.
!(bind! &pin (build:pin &later))
!(bind! &image (image:pack (module:inspect (build:module &later))))
!(bind! &restored (build:restore &pin &new &rules &image))
!(module:query &restored (quote (rec.advise unknown)))
!(build:restore &pin &initial &rules &image)
!(build:restore &pin &new &rules (image:pack (module:inspect (build:module &last))))
