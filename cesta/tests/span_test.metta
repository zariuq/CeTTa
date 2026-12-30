; A single element table drives the checked declarations, their C
; controls and the independent interface checks.
(= (span:elements)
   (("bool" "bool" "true")
    ("u8" "uint8_t" "251")
    ("u16" "uint16_t" "65531")
    ("u32" "uint32_t" "4294967291")
    ("u64" "uint64_t" "18446744073709551611")
    ("usize" "size_t" "131071")))

(= (span:descriptor $e)
   (if (== $e "u8") "cesta_read_bytes" (format-args "cesta_read_{}_span" ($e))))

(= (span:type $e $mode) (format-args "(span {} {})" ($e $mode)))

(= (span:fill $template $fields)
   (foldl-atom $fields $template $text ($key $value)
      (let* (($_present (ct:require (ct:contains $text $key) (MissingPlaceholder $key))))
        (ct:replace $text $key $value))))

(= (span:functions $template ($e $_c $number))
   (let* (($value (if (== $e "bool") "true" (format-args "({} {})" ($e $number))))
          ($zero (if (== $e "bool") "false" (format-args "({} 0)" ($e)))))
     (span:fill $template
                (("{e}" $e) ("{value}" $value) ("{zero}" $zero)
                 ("{r}" (span:type $e "read")) ("{w}" (span:type $e "write"))
                 ("{own}" (span:type $e "own"))))))

(= (span:module $name $imports $functions)
   (str:join "" ("(cesta checked-c/1 (module " $name ") (word-bits 64)\n"
                 "      (failure spans_failure) (allocator spans_allocate spans_release)\n"
                 "      " $imports " " $functions ")")))

(= (span:document $functions) (span:module "spans" "" $functions))

(= (span:source)
   (let* (($template (ct:read (ck:fixture "span_functions.cesta.inc")))
          ($bodies (map-atom (span:elements) $type (span:functions $template $type))))
     (ck:save "spans.cesta" (span:document (str:join "\n" $bodies)))))
