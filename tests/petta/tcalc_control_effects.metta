!(import! &self (library lib_tcalc_control))
!(bind! &inventory (new-space))
!(bind! &ledger (new-space))
!(add-atom &inventory (item a))
!(add-atom &inventory (item b))
!(add-atom &inventory (eligible b))

; A rejected match has already consumed and written to a second space when the
; last read fails. Only the complete branch publishes.
!(sale (collapse (tcalc:commit-first
    ((take &inventory (item $x)) (make &ledger (sold $x)) (read &inventory (eligible $x))) $x)))
!(stock (sort-atom (collapse (get-atoms &inventory))))
!(ledger (collapse (get-atoms &ledger)))

; Even a left branch that finishes its own body can fail in the shared suffix.
!(choice (tcalc:commit-first
    ((choose ((take &inventory (item a)) (make &ledger (leak)))
             ((make &ledger (kept))))
     (read &ledger (kept))) winner))
!(stock (sort-atom (collapse (get-atoms &inventory))))
!(ledger (sort-atom (collapse (get-atoms &ledger))))

; Failure of the whole call keeps both spaces unchanged.
!(no-sale (collapse (tcalc:commit-first
    ((take &inventory (item a)) (make &ledger (tentative)) (fail)) bad)))
!(stock (sort-atom (collapse (get-atoms &inventory))))
!(ledger (sort-atom (collapse (get-atoms &ledger))))

; Tests of absence see private writes. The output value and stored term remain data.
!(absent (collapse (tcalc:commit-first
    ((make &ledger (tentative)) (absent &ledger (tentative))) bad)))
!(held (tcalc:commit-first ((make &ledger (+ 1 2))) (+ 1 2)))
!(ledger (sort-atom (collapse (get-atoms &ledger))))

; A malformed alternative invalidates the plan before either path can publish.
!(invalid (collapse (tcalc:commit-first ((choose ((make &ledger (leak))) ((misspelled)))) bad)))
!(stock (sort-atom (collapse (get-atoms &inventory))))
!(ledger (sort-atom (collapse (get-atoms &ledger))))

; A plan can read the destination from a live rule operand. One alias sees
; the other alias's working copy, and a negative guard can use a bound value.
!(bind! &routes (new-space))
!(add-atom &routes (route &ledger))
!(alias (collapse (tcalc:commit-first
    ((read &routes (route $where)) (make $where (alias a)) (take &ledger (alias $x))
     (absent $where (alias $x))) $x)))
!(ledger (sort-atom (collapse (get-atoms &ledger))))

; An exceptional write after a take unwinds the working image.
!(exception (case (catch (tcalc:commit-first ((take &inventory (item a)) (make 3 (broken))) bad))
              (((Error $why $where) caught) ($other $other))))
!(stock (sort-atom (collapse (get-atoms &inventory))))

; An enclosing transaction may still roll back a successful inner call.
; Once a top-level call has committed, discarding its answer does not undo it.
!(bind! &scope (new-space))
!(outer-fail (collapse (transaction (let $_ (tcalc:commit-first ((make &scope inner)) done) (empty)))))
!(outer-left (collapse (get-atoms &scope)))
!(discard-answer (collapse (let $_ (tcalc:commit-first ((make &scope public)) done) (empty))))
!(public-left (collapse (get-atoms &scope)))

; Independent callers contend for one occurrence. All publications belong to the same winner.
!(bind! &ticket (new-space))
!(bind! &receipts (new-space))
!(add-atom &ticket (last))
(= (reserve $buyer)
   (tcalc:commit-first ((take &ticket (last)) (make &receipts (reserved $buyer))) accepted))
!(winners (collapse (hyperpose ((reserve alice) (reserve bob) (reserve carol) (reserve dave)))))
!(ticket-left (collapse (get-atoms &ticket)))
!(receipt-count (size-atom (collapse (get-atoms &receipts))))

; The same stored Horn clause supplies two different substitutions.
!(bind! &clauses (new-space))
!(bind! &kb (new-space))
!(add-atom &clauses (implies (p $v) (q $v)))
!(add-atom &kb (p a))
!(add-atom &kb (p b))
(= (derive $n)
   (tcalc:commit-first
     ((read &clauses (implies $premise (q $n))) (take &kb $premise) (make &kb (q $n)))
     (derived $premise (q $n))))
!(derive b)
!(derive a)
!(collapse (derive c))
!(sort-atom (collapse (get-atoms &kb)))
!(collapse (get-atoms &clauses))
