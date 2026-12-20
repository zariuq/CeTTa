; Each lab carries a named rule, a queue of future rules, its own
; evidence and a map. Applying the rule can leave a new room around
; the updated lab. The receiver follows the same operation through
; all existing rooms. A closed gate refuses before visiting its child.
;
; The language of maps binds the names in its telescope. A free "X"
; supplied to a template under a binder named "X" must remain free.
!(import! &self (library lib_transform))
!(import! &self (library langdef))

(= (atlas:grant standing) standing)
(= (atlas:grant (visits $n))
   (if (> $n 0) (visits (- $n 1)) (empty)))

(= (atlas:next (script $law () $enclosure)) (script $law () $enclosure))
(= (atlas:next (script $law $later $enclosure))
   (if (== $later ()) (empty)
     (let ($head $tail) (decons-atom $later) (script $head $tail $enclosure))))

(= (atlas:instantiate (law $parameter $body) $data)
   (langdef:substitute-names
     (AbtSignatures (AbtNames (StringInitial "A" "Z"))
        (AbtSignature fn (Fields telescope body)
           (BindTelescope telescope (Scope body) (Annotated param 1 2))))
     (($parameter $data)) $body))

(= (atlas:install open $lab) $lab)
(= (atlas:install (enclose $permit) $lab) (room $permit 0 $lab))

(= (atlas:one (lab (script $rule $later $enclosure) $book $data))
   (let* (($out (atlas:instantiate $rule $data))
          ($next (atlas:next (script $rule $later $enclosure)))
          ($evidence (cons-atom (entry $rule $data $out) $book)))
     (atlas:install $enclosure (lab $next $evidence $out))))
(= (atlas:one (room $right $id $child))
   (let* (($renewed (atlas:grant $right))
          ($after (atlas:one $child)))
     (room $renewed (+ $id 1) $after)))

; The existing ticket and its evidence leave together. An unsuccessful
; visit does not consume them. The destination is the same public desk.
(= (atlas:advance $desk $client)
   (collapse (transform $desk
     (, (take (vessel $client $id $world))
        (let $next (atlas:one $world))
        (let $key (+ $id 1)))
     (vessel $client $key $next) $desk)))

(= (atlas:chart (room $_right $_id $world)) (atlas:chart $world))
(= (atlas:chart (lab $_script $book $data))
   (let $free (langdef:free-names
     (AbtSignatures (AbtNames (StringInitial "A" "Z"))
        (AbtSignature fn (Fields telescope body)
           (BindTelescope telescope (Scope body) (Annotated param 1 2))))
     $data)
     (journal (size-atom $book) (free $free) $data)))

(= (atlas:depth (lab $_script $_book $_data)) 1)
(= (atlas:depth (room $_right $_id $world)) (+ 1 (atlas:depth $world)))
(= (atlas:inspect $desk $client)
   (match $desk (vessel $client $id $world)
     (atlas $client (ticket $id) (depth (atlas:depth $world)) (atlas:chart $world))))

!(bind! &dock (new-space))
!(add-atom &dock
   (vessel lark 0 (lab
      (script (law "Z" (fn ((param "X" island)) (view "X" "Z"))) () (enclose standing))
      () "X")))
!(add-atom &dock
   (vessel wren 0 (room (visits 2) 0 (lab
      (script (law "Z" (signal "Z")) ((law "Y" (answer "Y"))) open)
      () sky))))

!(atlas:inspect &dock lark)
!(atlas:advance &dock lark)
!(atlas:advance &dock lark)
!(atlas:advance &dock lark)
!(atlas:inspect &dock lark)
!(atlas:inspect &dock wren)
!(atlas:advance &dock wren)
!(atlas:inspect &dock wren)
!(atlas:advance &dock wren)
!(atlas:inspect &dock wren)
!(atlas:advance &dock wren)
!(atlas:inspect &dock wren)
!(atlas:inspect &dock lark)
