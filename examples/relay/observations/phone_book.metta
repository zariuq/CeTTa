; A self-contained association-list phone directory in ordinary Relay.
; Supports insert, find, and replacing an existing entry.

(= (find $name nil) NotFound)
(= (find $name (entry $k $num $rest))
   (if (== $k $name)
       (Found $num)
       (find $name $rest)))

(= (insert $name $num nil) (entry $name $num nil))
(= (insert $name $num (entry $k $v $rest))
   (if (== $k $name)
       (entry $name $num $rest)
       (entry $k $v (insert $name $num $rest))))

(= (replace $name $num nil) nil)
(= (replace $name $num (entry $k $v $rest))
   (if (== $k $name)
       (entry $name $num $rest)
       (entry $k $v (replace $name $num $rest))))

; 1. Empty book: lookup misses and replacing changes nothing.
!(bind! &empty nil)
!(Empty (find alice &empty) (replace alice "555-0100" &empty))

; 2. Insert two different people and look up both (plus an absent name).
!(bind! &two (insert bob "555-0102" (insert alice "555-0101" &empty)))
!(Two &two (find alice &two) (find bob &two) (find carol &two))

; 3. Replace the first person's number without changing the second.
!(bind! &updated (replace alice "555-0199" &two))
!(ReplacedFirst &updated
   (find alice &updated)
   (find bob &updated)
   (BobUnchanged (== (find bob &updated) (find bob &two))))

; 4. Negative check: replacing an absent name leaves the book unchanged.
!(MissingReplace
   (== (replace carol "555-0188" &updated) &updated)
   (find carol (replace carol "555-0188" &updated)))
