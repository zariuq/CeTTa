!(import! &self relay_consultation)

(: Direction (Inductive 0 (Sort 0) (Constructors (Left Direction) (Right Direction))))

; Sites are ordinals of the actual interactions, including choices.
; Neither the source traversal nor an unselected arm contributes one.
(= (adaptive:start $m $program)
    (case (module:query $m (quote (type:normal $program)))
      (((Answers ((Normal (Program $Q $R $A) $client)))
         (consult:launch (quote (Cursor $m Dialogue Path $client ()))))
       ($bad (quote (NotProgram $bad))))))

(= (adaptive:suggest $page $policy)
   (case (consult:prompt $page)
     (((Page ((Junction $i $m $client $slot)) waiting)
        (consult:rank $m $client $policy))
      ($other NotChoosing))))

(= (adaptive:replay $m $program $events)
    (adaptive:review $m $program $events Path))
(= (adaptive:audit $m $program $events $policy)
    (adaptive:review $m $program $events (quote (By $policy))))
(= (adaptive:review $m $program $events $mode)
   (if (and (== (get-metatype $events) Expression) (pattern:closed $events))
     (case (module:query $m (quote (type:normal $program)))
       (((Answers ((Normal (Program $Q $R $A) $client)))
          (consult:read $m Dialogue $mode 0 $client $events))
        ($bad (quote (NotProgram $bad)))))
     MalformedHistory))
