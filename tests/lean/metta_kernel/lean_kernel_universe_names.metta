; Universe labels are shared across an inductive block. The numbers in a
; record index its exported names, so two numbers can denote the same name.
!(import! &self "lean_kernel_writer.metta")
!(start)

(= (level-name $i $part)
   (hear-entry "in" $i "str" (JsonObject ((JsonPair "pre" 0) (JsonPair "str" $part)))))
!(level-name 1 "u")
!(level-name 2 "u_1")
!(level-name 3 "u_2")
!(level-name 4 "v")
!(level-name 5 "u")

; Only the header fields read before normalization are included.
(= (header $params) (JsonObject ((JsonPair "levelParams" (JsonArray $params)))))
(= (group $sib $ctor $rec)
   (JsonObject ((JsonPair "types" (JsonArray ((header (1 2)) (header $sib))))
                (JsonPair "ctors" (JsonArray ((header $ctor))))
                (JsonPair "recs" (JsonArray ((header $rec)))))))
(= (headers $sib $ctor $rec)
   (collapse (kernel:family-records (group $sib $ctor $rec))))
(= (expected $sib $ctor $rec)
   (Of (JsonArray ((header (1 2)) (header $sib))) (JsonArray ((header $ctor)))
       (JsonArray ((header $rec)))))

!(answers "small elimination" (headers (1 2) (1 2) (1 2)) (expected (1 2) (1 2) (1 2)))
!(answers "an alias and the first unused name" (headers (5 2) (5 2) (3 5 2))
          (expected (5 2) (5 2) (3 5 2)))
!(refused "a reordered sibling" (headers (2 1) (1 2) (3 1 2)))
!(refused "a renamed constructor" (headers (1 2) (4 2) (3 1 2)))
!(refused "a renamed recursor" (headers (1 2) (1 2) (3 1 4)))
!(refused "a fresh but noncanonical motive" (headers (1 2) (1 2) (4 1 2)))
!(refused "the motive reuses a parameter" (headers (1 2) (1 2) (1 1 2)))
!(refused "two extra levels" (headers (1 2) (1 2) (4 3 1 2)))
!(refused "duplicate input keys" (collapse (kernel:level-names
   (JsonObject ((JsonPair "levelParams" (JsonArray (1))) (JsonPair "levelParams" (JsonArray (1))))))))

(= (next-u $xs) (kernel:eliminator-name (kernel:each Name $xs) 0))
!(answers "u is available" (collapse (next-u (("v")))) (kernel:name ("u")))
!(answers "an earlier suffix is missing"
          (collapse (next-u (("u_2") ("u")))) (kernel:name ("u_1")))
!(answers "the first two-digit suffix"
          (collapse (next-u (("u") ("u_1") ("u_2") ("u_3") ("u_4")
                             ("u_5") ("u_6") ("u_7") ("u_8") ("u_9"))))
          (kernel:name ("u_10")))
!(summary universe-names)
