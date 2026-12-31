; Print a policy for Journey. Each robot rule lives in a theory of
; the same name. The terrain imports all weather moves unconditionally.
!(import! &self oslf)
!(import! &self fs)
!(import! &self system)
!(import! &self str)
!(import! &self json)
!(import! &self (library list))

(= (win) "(mu X (or (is Home) (or (and (typed Robot) (dia X)) (and (typed Weather) (and (dia top) (box X))))))")
(= (must) "(mu X (or (is Home) (and (dia top) (box X))))")

; Read only the proof just produced for this source. In oslf-proof/1 the
; formula and term numbers start at one. Premise indices start at zero.
(= (op $ops $row) (index-atom $ops (- (index-atom $row 0) 1)))
(= (subject $terms $row)
   (json:array-items (index-atom $terms (- (index-atom $row 1) 1))))
(= (proved $row) (== (index-atom $row 3) 2))

; A diamond may have tried a losing successor before finding a winner.
(= (selected-child $ops $nodes $row)
   (let* (($children (map-atom (list:drop 4 $row) $i (index-atom $nodes $i)))
          (($winner) (filter-atom $children $c (and (proved $c) (== (op $ops $c) "X")))))
     $winner))

; Journey has one named rule per pair of endpoints.
(= (move $observations $from $to)
   (let* ((($record) (filter-atom $observations $r (== (json:get $r "term") $from)))
          ((JsonArray $edges) (json:get $record "edges"))
          ($moves (map-atom $edges $edge
            (let (edge (prove $_ $lhs ~> $rhs (witness (rewrite $label (at) $_term)))) (parse $edge)
              (if (and (== $lhs (parse $from)) (== $rhs (parse $to))) $label none))))
          (($name) (filter-atom $moves $m (not (== $m none)))))
     $name))

(= (policy $receipt)
   (let* (($proof (json:parse-at $receipt ("proof")))
          ("oslf-proof/1" (json:get $proof "format"))
          ((JsonArray $ops) (json:get $proof "operators"))
          ((JsonArray $terms) (json:get $proof "terms"))
          ((JsonArray $rows) (json:get $proof "nodes"))
          ($nodes (map-atom $rows $r (json:array-items $r)))
          ((JsonArray $obs) (json:parse-at $receipt ("observations")))
          ($choices (filter-atom $nodes $r
            (and (proved $r) (and (== (op $ops $r) "dia")
                                  (== (car-atom (subject $terms $r)) "Robot"))))))
     (foldl-atom $choices "J.Terrain()" $body $r
       (let* ((("Robot" $from) (subject $terms $r))
              (($_sort $to) (subject $terms (selected-child $ops $nodes $r)))
              ($name (move $obs $from $to)))
         (format-args "J.{}({})" ($name $body))))))

(= (journey)
   (case (system:args)
     ((() (str:concat (system:entry-directory) "/Journey.module"))
      (($path) (str:concat $path "")))))

; Ask again with a universal quantifier before publishing the chosen rules.
!(let* (($source (fs:read-text (journey)))
        ($proof (oslf:evidence $source "" (win) "Start" 12 ()))
        (established (oslf:replay $source "" (win) "Start" $proof ()))
        ($body (policy $proof))
        ($page (format-args "import \"Journey.module\" as J\nModule Controlled { Theory Picked { {} } theory Picked }\n" ($body)))
        ($catalog (("Policy.module" $page) ("Journey.module" $source)))
        ($check (oslf:evidence $catalog "" (must) "Start" 12 ()))
        (established (oslf:replay $catalog "" (must) "Start" $check ()))
        ($_ (system:write stdout $page)))
   (system:exit 0))
!(system:write stderr "No checked policy for Start.\n")
!(system:exit 1)
