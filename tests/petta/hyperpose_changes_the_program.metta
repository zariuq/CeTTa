; What a branch of hyperpose adds to the program, takes out of it or imports
; into it holds for every later question, however many threads the branches had.
!(hyperpose ((add-atom &self (= (g) 1)) two))
!(g)
!(let $x (g) (got $x))
!(collapse (g))
(= (ask) (g))
!(ask)
; The same change outside hyperpose.
!(add-atom &self (= (h) 1))
!(h)
!(let $x (h) (got $x))
; Two branches with equations of one name, twice.
!(hyperpose ((add-atom &self (= (k) 1)) (add-atom &self (= (k) 2))))
!(msort (collapse (k)))
!(hyperpose ((add-atom &self (= (k) 3)) (add-atom &self (= (k) 4))))
!(msort (collapse (k)))
; An equation beside those that stand there already.
(= (m 1) one)
!(hyperpose ((add-atom &self (= (m 2) other)) two))
!(m 2)
!(m 1)
; What a branch takes out is gone.
!(hyperpose ((remove-atom &self (= (g) 1)) two))
!(collapse (g))
; One branch imports a file, another one adds an equation to the same space.
!(hyperpose ((import! &self hyperpose_changes_the_program_lib) (add-atom &self (= (beside) 5))))
!(imported 4)
!(beside)
!(collapse (match &self (imported-fact $x) $x))
; The change and the question in one body: a running body sees the new
; definition (DIFF-14).
(= (change-and-ask) (let $done (collapse (hyperpose ((add-atom &self (= (late) 6)) two))) (late)))
(= (change-and-ask-alone) (let $done (add-atom &self (= (later) 6)) (later)))
!(change-and-ask)
!(change-and-ask-alone)
!(late)
!(later)
