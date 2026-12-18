; Random access to the occurrence order of an exposed inspection.
; Sizes include the parent. A second use of an edge has a new ordinal
; even when it follows the very same field path.
!(import! &self relay_inspection)
!(import! &self relay_levels)

(= (inspect:measure (Visit $name $order $children))
    (let* (($items (map-atom $children ($key $tree)
                     (let $item (inspect:measure $tree) (quote ($key $item)))))
           ($sizes (map-atom $items ($key (Span $n $tag $uses $edges)) $n))
           ($length (foldl-atom $order 1 $total $i (+ $total (index-atom $sizes $i)))))
       (quote (Span $length $name $order $items))))

(= (inspect:index $report)
   (case $report
      (((Exposed $tree) (inspect:measure $tree))
       ((Obstructed $path $tree) (Obstructed $path))
       ($other $other))))

(= (inspect:skip $children $slot $state)
   (case $state
     (((Later $i)
       (let ($key (Span $n $tag $uses $edges)) (index-atom $children $slot)
          (if (< $i $n)
              (quote (Here $key $i (Span $n $tag $uses $edges)))
              (Later (- $i $n)))))
      ($found $found))))

(= (inspect:seek (Span $n $tag $order $children) $i)
   (if (== $i 0) (quote (VisitAt () $tag))
      (case (foldl-atom $order (Later (- $i 1)) $prior $slot
              (inspect:skip $children $slot $prior))
        (((Here $key $within $child)
           (let (VisitAt $path $name) (inspect:seek $child $within)
             (let $full (cons-atom $key $path) (quote (VisitAt $full $name)))))
         ($past PastEnd)))))

(= (inspect:at $index $i)
   (case $index
      (((Span $n $tag $order $children)
         (if (level:natural $i)
             (if (< $i $n) (inspect:seek $index $i) PastEnd)
             ExpectedOrdinal))
       ($other $other))))
