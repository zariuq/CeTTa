; Generalized UTF-8 lone-surrogate handling across all string operations
; (str_codepoint_count, str_codepoints, str_spelled, str_codepoint_values,
; str_siphash13, str_case_map, str_props_test, str_trim_by text & chars,
; and str_split_props_by).
!(import! &self str)

!(cp-count (str:codepoint-count "x\xed\xb3\xbf"))
!(codepoints (str:codepoints "x\xed\xb3\xbf"))
!(spelled (str:is-all-in ascii "x\xed\xb3\xbf"))
!(cp-values (str:codepoint-values "x\xed\xb3\xbf"))
!(siphash (str:siphash13 0 0 "x\xed\xb3\xbf"))
!(case-map (str:case-map "upper" "x\xed\xb3\xbf"))
!(props-all (str:props-all 1 "x\xed\xb3\xbf"))
!(trim-text (str:trim-chars "x" "left" "x\xed\xb3\xbf"))
!(trim-chars (str:trim-chars "\xed\xb3\xbf" "right" "x\xed\xb3\xbf"))
!(split-props (str:split-props (str:code-props 32) -1 "a \xed\xb3\xbf b"))
