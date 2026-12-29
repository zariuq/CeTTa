; Read the normalized operation declarations with their generated query
; effects. Keep the public enumeration order and the two whole-term tests.
!(import! &self system)
!(import! &self str)

(= (tests:bad $problem)
   (let $message (system:write stderr (str:concat (repr $problem) "\n"))
     (system:exit 1)))

(= (tests:declarations)
   (collapse
     (match &self
       (cesta-operation/1 $key $spelling $symbol
         (Dispatch "special")
         (Forms (Form (Arg "atom" $demand "borrow")))
         (Footprint (Reads bindings) (Writes))
         (Context "no" "no" $progress (Charges step))
         (Result "fresh")
         (Declared "yes" "no" $allow (Replay "refused") (Through))
         (Profiles iso iso_strict swi))
       ($spelling $demand $progress $allow))))

(= (tests:queries)
   (collapse (match &self (query-head $name relational-query) (str:symbol->string $name))))

(= (tests:check)
   (let* (($all (collapse (match &self
                      (cesta-operation/1 $k $s $id $dispatch $forms $effects $ctx $result $permit $profiles)
                      $s)))
          ($rows (tests:declarations))
          ($queries (tests:queries))
          ($names ("var" "nonvar" "atom" "atomic" "compound" "number" "integer" "float"
                   "acyclic_term" "ground" "callable"))
          ($expected (map-atom $names $s
                        (if (or (== $s "acyclic_term") (== $s "ground"))
                            ($s "structure" "steps" "no") ($s "shape" "single" "yes")))))
     (if (and (== (repr $all) (repr $names))
              (and (== (repr $rows) (repr $expected)) (== (repr $queries) (repr $names))))
         (system:write stdout "PASS: 11 unary term tests, nine tag guards, two structural checks\n")
         (tests:bad (term-tests $all $rows $queries $expected)))))

!(tests:check)
