; Closed module texts, resolved only among the supplied documents.
; A source is one module string or a sequence of (name text) pairs.
; The first pair selects the root. The empty theory selects its entry.
; Options are a sequence of (work N), (allocate "RELATION"),
; (reflect "RULE"), (via "RELATION:REQUEST") or (definitions "TEXT").

(: oslf:decide (-> %Undefined% String String String Number %Undefined% Atom))
(: __cetta_lib_oslf_decide (-> Atom Atom Atom Atom Atom Atom Atom))
(= (oslf:decide $source $theory $goal $subject $rounds $options)
   (function (chain (eval (__cetta_lib_oslf_decide $source $theory $goal $subject $rounds $options)) $result (return $result))))

; A closed statement supplies its own subjects.
(: oslf:ask (-> %Undefined% String String Number %Undefined% Atom))
(= (oslf:ask $source $theory $goal $rounds $options)
   (function (chain (eval (__cetta_lib_oslf_decide $source $theory $goal "" $rounds $options)) $result (return $result))))

; Questions are (formula term rounds) triples, in answer order.
(: oslf:decide-many (-> %Undefined% String %Undefined% Number %Undefined% Atom))
(: __cetta_lib_oslf_decide_many (-> Atom Atom Atom Atom Atom Atom))
(= (oslf:decide-many $source $theory $questions $workers $options)
   (function (chain (eval (__cetta_lib_oslf_decide_many $source $theory $questions $workers $options)) $result (return $result))))

; Each stage is (source theory rounds options). The search lives for this call.
(: oslf:refine (-> String String %Undefined% Atom))
(: __cetta_lib_oslf_refine (-> Atom Atom Atom Atom))
(= (oslf:refine $goal $subject $stages)
   (function (chain (eval (__cetta_lib_oslf_refine $goal $subject $stages)) $result (return $result))))

(: oslf:evidence (-> %Undefined% String String String Number %Undefined% Atom))
(: __cetta_lib_oslf_evidence (-> Atom Atom Atom Atom Atom Atom Atom))
(= (oslf:evidence $source $theory $goal $subject $rounds $options)
   (function (chain (eval (__cetta_lib_oslf_evidence $source $theory $goal $subject $rounds $options)) $result (return $result))))

; Supply the expected query separately. Use "" for the subject of a closed statement.
(: oslf:replay (-> %Undefined% String String String String %Undefined% Atom))
(: __cetta_lib_oslf_replay (-> Atom Atom Atom Atom Atom Atom Atom))
(= (oslf:replay $source $theory $goal $subject $evidence $options)
   (function (chain (eval (__cetta_lib_oslf_replay $source $theory $goal $subject $evidence $options)) $result (return $result))))

(: oslf:image (-> %Undefined% String %Undefined% Atom))
(: __cetta_lib_oslf_image (-> Atom Atom Atom Atom))
(= (oslf:image $source $theory $options)
   (function (chain (eval (__cetta_lib_oslf_image $source $theory $options)) $result (return $result))))

(: oslf:program (-> %Undefined% String %Undefined% Atom))
(: __cetta_lib_oslf_program (-> Atom Atom Atom Atom))
(= (oslf:program $source $theory $options)
   (function (chain (eval (__cetta_lib_oslf_program $source $theory $options)) $result (return $result))))

; A self-contained .module. It can be passed back as the source of a question.
(: oslf:predicates (-> %Undefined% String %Undefined% Atom))
(: __cetta_lib_oslf_predicates (-> Atom Atom Atom Atom))
(= (oslf:predicates $source $theory $options)
   (function (chain (eval (__cetta_lib_oslf_predicates $source $theory $options)) $result (return $result))))
