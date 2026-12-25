; What the texts of a page are read as. TEXTS holds a sort and a text each, and
; for each one answer is printed, (read KEY I TERM) or (refused KEY I REASON).
; Before them (page KEY read), or why the page has no notation. Then random terms
; of all sorts are written and read again, as corpus/round_trip.metta tells.
!(import! &self corpus/round_trip.metta)

(= (random:page $key $path $texts)
   (case (gslt:read-theory-in $path "" LNil)
     (((gslt:theory-document $name $value $blocks)
       (case (concrete:notation $value True)
         (((gslt:refused $why $detail) (println! (page $key $why $detail)))
          ($c (let* (($_ (println! (page $key read))) ($_1 (random:texts $key $c $texts 0)) ($_2 (concrete:close $c)))
                (corpus:read $key $value (concrete:conflicts $value) 6))))))
      ($refused (println! (page $key $refused))))))
(= (random:texts $key $c LNil $i) done)
(= (random:texts $key $c (LCons ($sort $text) $texts) $i)
   (let $_ (case (concrete:read-term $c $sort $text)
             (((gslt:refused $why $detail) (println! (refused $key $i $why)))
              ($term (println! (read $key $i $term)))))
     (random:texts $key $c $texts (+ $i 1))))
