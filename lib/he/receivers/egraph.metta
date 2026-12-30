; Prototype. Closed equations are assumptions of a single batch. The caller and
; other batches supply no implicit equations.
!(import! &self (library egraph))
!(bind! &base (new-space))

(: receive (-> Atom Atom %Undefined%))
(= (receive $operation $commands)
   (if (== $operation batch)
       (case (eq:batch &base $commands)
         (((Answers $answers) (function (return (Delivered (Answers $answers)))))
          (InvalidCommands (Outside data))
          (InvalidCommand (Outside data))
          (DuplicateAssumption (Outside DuplicateAssumption))
          (UnbalancedScope (Outside UnbalancedScope))
          (EqualityResourceFailure (Outside EqualityResourceFailure))
          ($other (Outside response))))
       (Outside operation)))
