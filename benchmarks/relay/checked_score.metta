; Compare two ways of asking the same arithmetic question. Time each
; stage within one installed development. The first search checks its
; candidate. Replay the term and check the connection to the caller
; separately before writing the document.
; Supply --relay-text measure examples/relay/observations/Measure.ndjson.
!(include "../../examples/relay/observations/square_law.metta")
!(include "../../examples/relay/observations/natural_operators.metta")
!(import! &self system)

(: tile (-> Nat Nat Nat))
(= (tile $x $y) (* $x $y))
(: pair-count (-> Nat Nat Nat))
(= (pair-count $a $b) (+ (+ (tile $a $a) (+ (tile $a $b) (tile $a $b))) (tile $b $b)))
!(bind! &infix (quote (theorem square-sum (l r : Nat)
    (== (pair-count l r) (* (+ l r) (+ l r)))
    (using times-over-plus times-add-right times-comm plus-assoc plus-comm plus-swap))))

(= (trial $label $claim $fuel)
   (let* (($start (system:monotonic-ns))
          ($question (plan:interpret &self $claim))
          ($ready (system:monotonic-ns))
          ($page (plan:proof &book $question $fuel))
          ($found (system:monotonic-ns))
          ((Page ((Proved (Definition $T $p))) $_) $page)
          (Checked (car-atom (type:check $p $T)))
          ($checked (system:monotonic-ns))
          ((Input $f $body $rhs) (plan:input &self $claim))
          ((Has $live $goal) (plan:evidence $f $body $rhs $p))
          (Checked (car-atom (type:check $live $goal)))
          ($linked (system:monotonic-ns))
          ((Article $_names $doc) (plan:article &self &measure $f $body $rhs $p $live))
          ($written (system:monotonic-ns))
          ($received (reading:check $doc))
          ($finished (system:monotonic-ns)))
     (ElapsedNs $label (Read (- $ready $start)) (FirstChecked (- $found $ready))
                (Replay (- $checked $found) Checked) (Live (- $linked $checked) Checked)
                (Transport (- $written $linked)) (Lean (- $finished $written) $received))))

!(SameQuestion (== (plan:interpret &self &goal) (plan:interpret &self &infix)))
!(trial Named &goal 20000000)
!(trial Operators &infix 20000000)
