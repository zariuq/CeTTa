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

; The written names and their positional replacements must be in bijection.
(= (one-level) ((Param 0)))
(= (one-name) ((kernel:name ("u"))))
!(answers "one name gets one position"
          (collapse (kernel:renamed (one-name) (one-level)))
          (Levels ((Param (kernel:name ("u")))) (one-level)))
!(refused "a name without a position"
          (collapse (kernel:renamed (one-name) ())))
!(refused "a position without a name"
          (collapse (kernel:renamed () (one-level))))
!(refused "a repeated name with the right number of positions"
          (collapse (kernel:renamed ((kernel:name ("u")) (kernel:name ("u"))) (kernel:params 2))))

; A family in Prop with one universe parameter and one nullary constructor.
; Change just the parameters carried by the submitted constant.
(= (family-name) (kernel:name ("F")))
(= (ctor-name) (kernel:name ("F" "mk")))
(= (own-family $written)
   (let* (($i (step (Sort Zero Zero))) ($t (kernel:do LeftOf $i)) ($c (family-name))
          ($row (Type $c (Constant $c $written $t) ((ctor-name)) (Says ($c) 0 0 0 false false))))
     (kernel:do (OwnFamily (one-level) ()) (Pair 0 (Pair $row $i)))))
!(holds "the declared family at its universe parameter"
  (collapse (let (Family $_h $e 0 Zero) (own-family (one-level))
              (== (kernel:form $e) (Const (family-name) (one-level))))))
!(refused "the family constant lost its universe parameter" (collapse (own-family ())))
!(refused "the family constant uses the wrong position" (collapse (own-family ((Param 1)))))

(= (own-ctor $written)
   (let* (((Family $h $e 0 Zero) (own-family (one-level))) ($c (family-name)) ($k (ctor-name))
          ($row (Ctor $k (Constant $k $written $e) $e 0 (Says $c 0 0))))
     (kernel:do (OwnConstructor (one-level) () (Put -1 ($e) ($h)) ($row)) (Listed 0 $k $c 0))))
!(holds "the constructor returns the local family"
  (collapse (let* (((Constructor 0 $g 0 $t ()) (own-ctor (one-level)))
                   ((Local 0 $type) (kernel:form $t)) ((Sort Zero) (kernel:form $type)))
              (== (kernel:form $g) (Const (ctor-name) (one-level))))))
!(refused "the constructor constant lost its universe parameter" (collapse (own-ctor ())))
!(refused "the constructor constant uses the wrong position" (collapse (own-ctor ((Param 1)))))


!(summary universe-names)
