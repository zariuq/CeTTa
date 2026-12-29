; Grant the program text as &source and pass its syntax as the sole argument.
; Printing and reading a document never runs its queries.
!(import! &self str)
!(import! &self system)

(= (widths $text)
   (let* (($lines (str:split "\n" $text))
          ($end (if (or (== $text "") (str:ends-with $text "\n")) 1 0))
          ((Lines $n $wide $longest)
           (foldl-atom $lines (Lines 0 0 0) $stats $line
             (let* (((Lines $i $count $best) $stats)
                    ($w (str:char-length $line)))
               (Lines (+ $i 1) (if (> $w 96) (+ $count 1) $count)
                      (if (> $w $best) $w $best))))))
     (Layout (- $n $end) $wide $longest)))

(= (layout $syntax $input)
   (let* (($source (source:read $syntax $input))
          ($text (source:write indent $source)))
     (case ($source $text)
       ((((Unreadable $why) $any) $source)
        (($any (Unreadable $why)) $text)
        ($ok
          (let $back (source:read indent $text)
            (if (== (source:write atoms $source) (source:write atoms $back))
              (if (== $text (source:write indent $back)) (widths $text) Unstable)
              Changed)))))))

!(case (system:args)
  ((($syntax) (layout $syntax (document:text &source)))
   ($other (Usage source-syntax))))
