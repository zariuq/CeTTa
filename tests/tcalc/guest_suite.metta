; --lang petta --no-results --run-observation FILE tests/tcalc/guest_suite.metta PeTTa FILE...
; One immutable checked image, a fresh guest and a fresh equation space per file.
; The comparison program observes the typed values produced by this file.
!(import! &self "../../langdef/definitions/ho/MeTTa.backend.metta")
!(import! &self fs)
!(import! &self system)

; Conservative evidence for dispatch. A match with native output alone
; cannot establish that the module owns the calls. Only closed trees of
; bound arithmetic calls earn full credit here. Other programs still run.
(= (suite:closed $idx $atom)
   (if (is-var $atom) false
       (if (mil-core:is-nonempty-expr $atom)
           (if (== (size-atom $atom) 3)
               (let ($h $x $y) $atom
                 (case (guest:lookup $idx $h 2)
                   (((Call (strict strict) ("Compute" $n $a $b)) (and (suite:closed $idx $x) (suite:closed $idx $y)))
                    ($other false))))
               false)
           true)))

(= (suite:classify $idx $forms $saw)
   (if (== $forms ()) $saw
       (let ($h $rest) (decons-atom $forms)
         (if (== $h !)
             (let ($q $tail) (decons-atom $rest)
               (if (suite:closed $idx $q)
                   (suite:classify $idx $tail (if (mil-core:is-nonempty-expr $q) 1 $saw))
                   0))
             0))))

(= (suite:doc $image $name)
   (let* (($path (str:symbol->string $name))
          ($_begin (println! (checking $path)))
          ($text (fs:read-text $path))
          ($env (guest:instantiate $image))
          ((GuestSpace $d $code $idx $id) $env)
          ($forms (guest:read $text))
          ($coverage (suite:classify $idx $forms 0))
          ($observed (collapse (catch (guest:document $env $text $forms)))))
     (document $path $coverage $observed)))

!(let* ((($language $files) (decons-atom (system:args)))
        ($path (format-args "langdef/definitions/ho/{}.module" ($language)))
        ($image (guest:plan (mil:load-module $path "Instructions" LNil))))
   (if (mil-core:has-head $image GuestImage)
       (let $name (superpose $files) (suite:doc $image $name))
       (unverified (mil-core:head $image))))
