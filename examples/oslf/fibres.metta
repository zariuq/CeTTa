; Read finite nullary sorts and their step relation from a presentation.
; The client chooses the two sorts. Only verified observations are consumed.
!(import! &self json)
!(import! &self str)

(= (points $signature $sort $prefix)
   (let (JsonArray $ctors) (json:parse-at $signature ("constructors"))
     (let $selected (filter-atom $ctors $c (== (json:get $c "result") $sort))
       (foldl-atom $selected () $xs $c
         (let* (((JsonArray ()) (json:get $c "arguments"))
                ($i (size-atom $xs))
                ($field (str:string->symbol (format-args "{}{}" ($prefix $i))))
                ($name (json:get $c "head")))
           (union-atom $xs (quote ((Point $name $field $i)))))))))

(= (checked $receipt $status)
   (if (== $status established)
       (let (JsonArray $rows) (json:parse-at $receipt ("observations"))
         (map-atom $rows $r
           (let* ((True (json:get $r "complete"))
                  ("forward" (json:get $r "direction"))
                  ($from (parse (json:get $r "term")))
                  ((JsonArray $targets) (json:get $r "targets")))
             (Row $from (map-atom $targets $to (parse $to))))))
       Unverified))

(= (row $rows $from)
   (let ((Row $from $targets)) (filter-atom $rows $r (== (index-atom $r 1) $from))
     $targets))

(= (targets $rows $from $points)
   (let $values (row $rows $from)
     (filter-atom $points $p
       (foldl-atom $values False $seen $v
         (or $seen (== $v (cons-atom (index-atom $p 1) ())))))))

(= (constructors $sort $points)
   (cons-atom Constructors (map-atom $points (Point $_ $name $_i) (quote ($name $sort)))))

(= (enumerate $points)
   (cons-atom Cases (map-atom $points (Point $_ $name $i) (quote (Case $name $i)))))
