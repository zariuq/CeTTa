; An explorer carries a city, including its local rule. Each descent keeps
; the entire parent and an unexplored address. The two paths are values.
; Run with ./cetta examples/nested_observatory.metta
!(import! &self (library lib_transform))

(= (city:compass)
   (Law 3 (, (take (origin $place))) (gates (east $place) (west $place))))
(= (city:tides)
   (Law 2 (, (take (origin $place))) (gates (high $place) (low $place))))

; Fire the rule carried by this cabin in a private space. The outer
; transaction sees its price and both answers. Only the two laws above
; are used here. The private space is not a boundary for untrusted code.
(= (city:private (Cabin $place (Law $weight $sources $output) $map))
   (let* (($room (new-space))
          ($_ (add-atom $room (origin $place)))
          ($reply (collapse (transform $room $sources $output))))
     (priced $weight $reply)))

(= (city:enter $dock $key $allowance)
  (collapse (transform $dock
    (, (take (vessel $key $world))
       (let (priced $charge ((gates $left $right))) (city:private $world))
       (let True (<= $charge $allowance))
       (let (Cabin $here $law $memory) $world))
    (vessel $key (Cabin $left $law (entry $charge $right $world))) $dock)))

(= (city:up $dock $key)
  (collapse (transform $dock
    (, (take (vessel $key (Cabin $here $law (entry $price $other $parent)))))
    (vessel $key $parent) $dock)))

; The original is read, the single permission is consumed. A second
; attempt cannot manufacture another explorer from the same permission.
(= (city:fork $dock $key $new)
  (collapse (transform $dock
    (, (vessel $key $world)
       (take (permit copy $key $new))
       (absent (vessel $new $_)))
    (vessel $new $world) $dock)))

(= (city:at $dock $key)
  (match $dock (vessel $key (Cabin $place $law $memory)) $place))

; An edit changes only the current law. Returning restores the parent's
; law along with its map. Neither a read nor a copy ticket permits an edit.
(= (city:edit $dock $key)
  (collapse (transform $dock
    (, (take (vessel $key (Cabin $place $old $memory)))
       (take (permit replace $key $new)))
    (vessel $key (Cabin $place $new $memory)) $dock)))

; Search the path selected by enter. An unvisited suffix remains pending.
(= (city:search (Cabin $place $law $memory) $target $limit)
  (if (== $place $target) (found $place)
    (if (== $limit 0) (pending $place)
      (let (priced $p ((gates $l $r))) (city:private (Cabin $place $law $memory))
         (city:search (Cabin $l $law (entry $p $r (Cabin $place $law $memory)))
                      $target (- $limit 1))))))

!(bind! &dock (new-space))
!(let $law (city:compass) (add-atom &dock (vessel lark (Cabin home $law ()))))
!(let $law (city:tides) (add-atom &dock (vessel tern (Cabin home $law ()))))
!(low-allowance (city:enter &dock lark 2))
!(still-home (city:at &dock lark))
!(other-law (city:enter &dock tern 2))
!(tern-at (city:at &dock tern))
!(descend (city:enter &dock lark 3))
!(again (city:enter &dock lark 3))
!(lark-at (city:at &dock lark))
!(without-permission (city:fork &dock lark wren))
!(add-atom &dock (permit copy lark wren))
!(with-permission (city:fork &dock lark wren))
!(spent (collapse (match &dock (permit copy lark wren) present)))
!(ascend (city:up &dock lark))
!(ascend (city:up &dock lark))
!(home (city:at &dock lark))
!(wren-at (city:at &dock wren))
!(match &dock (vessel lark $c) (city:search $c (east (east (east home))) 2))
!(match &dock (vessel lark $c) (city:search $c (east (east (east home))) 3))
!(locked (city:edit &dock wren))
!(let $law (city:tides) (add-atom &dock (permit replace wren $law)))
!(edit (city:edit &dock wren))
!(new-tide (city:enter &dock wren 2))
!(wren-now (city:at &dock wren))
!(home-unchanged (city:at &dock lark))
