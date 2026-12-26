; Premise checks that must run before indexing, subtraction or insertion.
; A caught evaluation error differs from a refusal with no solutions.
!(import! &self "lean_kernel_writer.metta")
!(start)
!(answers "a name is not an integer" (collapse (catch (kernel:do Number "x"))) false)
!(answers "a symbol is not a natural" (collapse (catch (kernel:do Natural unknown))) false)
!(answers "negative numbers are not natural" (collapse (catch (kernel:do Natural -1))) false)
!(answers "zero is a natural" (collapse (catch (kernel:do Natural 0))) true)
!(refused "a field requires a natural" (collapse (catch (kernel:read Number -1))))
!(answers "the first line has index zero" (collapse (kernel:hear (Step (Sort Zero Zero)))) 0)
!(refused "a variable level must be natural" (collapse (catch (kernel:derive (Var unknown 0)))))
!(answers "compatible sparse scopes"
  (collapse (kernel:join ((Free 5 17) (Free 1 3)) ((Free 4 6) (Free 1 3))))
  ((Free 5 17) (Free 4 6) (Free 1 3)))
!(refused "different assumptions at a common level"
  (collapse (kernel:join ((Free 5 17) (Free 1 3)) ((Free 4 6) (Free 1 4)))))

(= (invalid-recursion)
   (let* (($a (kernel:node (Sort Zero))) ($pi (kernel:node (Pi $a $a))))
     (kernel:recursion (Reading (Put 0 () ()) Zero ()) () 0 0 $pi (At 0 unknown ()))))
!(refused "recursion requires a natural number of binders" (collapse (catch (invalid-recursion))))

(= (same-name)
   (let* (($x (kernel:name ("X"))) ($a (kernel:node (Sort Zero)))
          ($facts ((Constant $x () $a))) ((true) (kernel:declare $facts)))
     (kernel:declare $facts)))
!(refused "the name is no longer fresh" (collapse (same-name)))
; Freshness of each individual name is insufficient for a mutual block.
(= (batch)
   (let* (($x (kernel:name ("Duplicate"))) ($a (kernel:node (Sort Zero)))
          ($u (kernel:node (Sort (Succ Zero)))))
     (kernel:declare ((Constant $x () $a) (Constant $x () $u)))))
!(refused "a block cannot publish two entries at one name" (collapse (batch)))
!(holds "a failed block installs neither entry" (collapse (kernel:do Fresh (kernel:name ("Duplicate")))))
!(answers "numbering starts at the offset and visits every item"
  (collapse (kernel:numbered 1 (A B C))) ((Pair 1 A) (Pair 2 B) (Pair 3 C)))
; Universe instantiation preserves the two different connectives.
!(answers "maximum after substitution"
  (collapse (kernel:do (Level ((Param 0)) ((Succ Zero))) (Max (Param 0) Zero)))
  (Max (Succ Zero) Zero))
!(answers "impredicative maximum after substitution"
  (collapse (kernel:do (Level ((Param 0)) ((Succ Zero))) (IMax (Param 0) Zero)))
  (IMax (Succ Zero) Zero))

; An empty family with one parameter has no constructors to enqueue.
; Visiting a new occurrence adds it after any earlier discoveries.
(= (new-container)
   (let* (($c (kernel:name ("EmptyFamily"))) ($a (kernel:node (Sort Zero)))
          ($x (kernel:node (Local 0 $a))) ($y (kernel:node (Local 1 $a)))
          ($_i (kernel:do Add (Inductive $c (Says ($c) 1 0 0 false false) ())))
          ($u (kernel:do (Member () ($x)) $c)) ($v (kernel:do (Member () ($y)) $c))
          ($found (kernel:containers 0 ($v) ($u))))
     (== $found ($u $v))))
!(holds "nested discovery retains earlier and later occurrences" (collapse (new-container)))
!(summary admission)
