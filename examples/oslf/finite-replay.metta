; The receiver supplies either an explicit frame or a closed page.
; An article is a settled native answer or a term exported by emit.
!(import! &self fs)
!(import! &self system)
!(import-as! &self oslf-evidence proof)

(= (check-article $frame $request)
   (let $text (fs:read-text &article)
     (case (system:args)
       ((() (proof:replay $frame $request $text))
        ((emit) (proof:propose $frame $request $text))
        ((term) (proof:check $frame $request (parse $text)))
        ($_ Rejected)))))

(= (use-request $source $default)
   (case (fs:exists &question)
     ((file-grant-required (check-article $source $default))
      (True (check-article $source (parse (fs:read-text &question))))
      ($_ Rejected))))

; Check closure before matching the declaration of a closed frame.
; A logical variable cannot supply permission by unifying with Closed.
!(let $input (parse (fs:read-text &expect))
   (case (scope:generalize $input)
     (((Contextual 0 $_)
       (case $input
         (((Receive $source $default)
           (case ((fs:exists &page) $source)
             (((file-grant-required (Frame $_n $_s $_p $_e)) (use-request $source $default))
              ((True (Page $entry Closed)) (use-request (Page (fs:read-text &page) $entry Closed) $default))
              ((True (Page $entry Closed (Expand $budget)))
               (use-request (Page (fs:read-text &page) $entry Closed (Expand $budget)) $default))
              ($_ Rejected))))
          ($_ Rejected))))
      ($_ Rejected))))
