; Supply one JSON result as an argument. Never evaluate its text as source.
!(import! &self (library system))
!(import! &self (library str))
!(import! &self (library code-index))

; Select in MeTTa, keeping any unreadable rows visible.
(= (select-kind $rows $wanted)
   (filter-atom $rows $row
      (case $row
        (((Entry $id $kind $name $via) (== $kind $wanted))
         ($bad True)))))

(= (select-page $page $wanted)
   (case $page
     (((Links $source $rel $rows $other)
       (Links $source $rel (select-kind $rows $wanted) $other))
      ((Search $q $rows $more)
       (Search $q (select-kind $rows $wanted) $more))
      ($error $error))))

!(case (system:args)
   ((($text) (code-index:read (str:symbol->string $text)))
    (($text $kind)
     (select-page (code-index:read (str:symbol->string $text)) (str:symbol->string $kind)))
    ($other (Usage one-code-index-page optional-kind))))
