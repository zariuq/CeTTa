; --lang he --no-results --run-observation FILE tests/tcalc/guest_suite_he.metta IMAGE FILE...
; The reader receives unmodified guest files and a compiled method table.
!(import! &self "../../langdef/definitions/ho/MeTTa.backend_he.metta")
!(import! &self fs)
!(import! &self str)
!(import! &self system)
(: document (-> String Number Atom GuestObservation))

; Credit a closed call tree only when every application is accounted for
; by the installed methods, including its arity. Unresolved declarations
; and calls through an open head still run and are compared separately.
(: suite:covered (-> SpaceType Atom Bool))
(= (suite:covered $ops $t)
   (if (== (get-metatype $t) Variable) False
       (if (and (== (get-metatype $t) Expression) (not (=alpha $t ())))
           (let* (((GuestTerm ($h $args)) (guest:split $t))
                  ($n (size-atom $args)))
             (if (or (== (get-metatype $h) Variable) (== (get-metatype $h) Expression))
                 False
                 (case (match $ops (method $h $n $modes) found)
                   ((found (suite:fields $ops $args))
                    (Empty False)))))
           True)))

(: suite:fields (-> SpaceType Atom Bool))
(= (suite:fields $ops $args)
   (if (=alpha $args ()) True
       (let (GuestTerm ($arg $tail)) (guest:split $args)
         (if (suite:covered $ops $arg) (suite:fields $ops $tail) False))))

(: suite:scope (-> SpaceType Atom Number Number))
(= (suite:scope $ops $forms $seen)
   (if (=alpha $forms ()) $seen
       (let (GuestTerm ($h $t)) (guest:split $forms)
         (if (=alpha $h !)
             (let (GuestTerm ($q $rest)) (guest:split $t)
               (if (suite:covered $ops $q)
                   (let $next (if (and (== (get-metatype $q) Expression)
                                        (not (=alpha $q ()))) 1 $seen)
                     (suite:scope $ops $rest $next))
                   0))
             0))))

(: suite:doc (-> Atom Atom GuestObservation))
(= (suite:doc $image $name)
   (let* (($path (str:symbol->string $name))
          ($_begin (println! (checking $path)))
          ($text (fs:read-text $path))
          ((GuestSession $s $ops $tag) (guest:open $image))
          ((GuestTerm $forms) (guest:read $text))
          ($covered (suite:scope $ops $forms 0))
          ((GuestTerm $bags) (guest:forms $s $ops $tag $forms)))
     (document $path $covered ($bags))))

!(let* (($args (system:args))
        (($file $files) (decons-atom $args))
        ($path (str:symbol->string $file))
        ($image (parse (fs:read-text $path)))
        ($name (superpose $files)))
   (suite:doc $image $name))
