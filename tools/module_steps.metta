; Pass module text, the theory name, a sort, a closed pattern and a work limit.
!(import! &self (library system))
!(import! &self (library str))
!(import! &self (library receiver))

(= (outgoing $module $name $sort $term $limit)
   (let $digits (str:concat $limit "")
     (if (and (> (str:char-length $digits) 0) (str:is-all-in digit $digits))
         (let* (($text (str:concat $module ""))
                ($page (str:concat $name ""))
                ($type (str:concat $sort ""))
                ($subject (str:concat $term ""))
                ($budget (str:string->number $digits)))
            (receiver:ask (petta module) $page (Outgoing $text $type $subject $budget)))
         (Outside budget))))

!(case (system:args)
   ((($source $page $type $subject $work) (outgoing $source $page $type $subject $work))
    ($other (Usage module-text theory sort subject budget))))
