; Pass --relay-text source a.module and one of the requests below.
; The first interval includes parsing and resolving imports. The second
; begins with the resolved definition and ends with the generated text.
!(import! &self guest)
!(import! &self system)
!(import! &self str)

(= (observe $result)
   (case $result
      (((Compiled $rules $frames $text)
         (Compiled $rules $frames (str:byte-length $text) (sha256 $text)))
       ((Presented $name $language $named) (Presented $name))
       ($other $other))))

(= (read-definition $what)
   (let* (($text (document:text &source))
          ($start (system:monotonic-ns))
          ((Book $select) (guest:book $text))
          ($read (system:monotonic-ns))
          ($result (if (== $what Read) Read ($select $what)))
          ($end (system:monotonic-ns)))
     (ElapsedNs (Read (- $read $start)) (Build (- $end $read)) (observe $result))))

!(case (system:args)
   (((read) (read-definition Read))
    ((present $entry) (read-definition (Presentation (str:concat $entry ""))))
    ((compile $entry) (read-definition (Compile (str:concat $entry ""))))
    ((direct $entry) (read-definition (Firings (str:concat $entry ""))))
    ((proofs $entry) (read-definition (Firings (str:concat $entry "") Proofs)))
    ($other (Usage read-or-stage-and-theory))))
