;; Query a native database, send just the text to SWI's SGML package,
;; then query the native database for the pair.
;;
;;   make BUILD=core ENABLE_LIB_PROLOG=1 cetta
;;   ./cetta --lang petta --no-results examples/prolog/xml_text.metta

!(import! &self lib_prolog)

(= (escape-message $db)
   (let* (($_in (prolog:assertz $db (quote (message "one < two & three"))))
          (($source) (prolog:query $db (quote (message $x)) (quote $x)))
          ($escaped (prolog:query (quote (xml_quote_cdata $source $y utf8)) (quote $y))))
     (case $escaped
       ((($text)
         (let $_out (prolog:assertz $db (quote (encoded $source $text)))
           (prolog:query $db (quote (encoded $a $b)) (quote (XML $a $b)))))
        ($other (SGML $other))))))

(= (xml-example)
   (case (prolog:query (quote (use_module (prolog:compound (library sgml)))) (quote loaded))
     (((loaded)
       (let* (($db (prolog:open swi)) ($answer (escape-message $db)) ($_ (prolog:close $db)))
         $answer))
      ($other (SGML $other)))))

!(println! (if (prolog:available?) (xml-example) (Skipped "Use a build linked to SWI-Prolog")))
