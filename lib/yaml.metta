; YAML 1.1 read through libyaml, as PyYAML 6's safe loader reads it.
; yaml:safe-load gives the value of a document (YamlNullV1 for an empty one),
; yaml:safe-load-all (YamlDocumentsV1 (VALUE ...)), those of every document in
; the text.  Strings, integers, floats and booleans are ordinary data; a
; collection is (YamlSeqV1 (VALUE ...)), (YamlMapV1 ((YamlPairV1 KEY VALUE)
; ...)) in document order, (YamlSetV1 (VALUE ...)), or (YamlPairsV1 ...) with
; pairs as a mapping's for !!omap and !!pairs; a date or time is
; (YamlTemporalV1 date|datetime|datetime-offset TEXT), TEXT as Python's
; isoformat writes it; !!binary is (YamlBinaryV1 BYTES).
;
; Merge keys, aliases and repeated keys resolve as PyYAML resolves them: a
; repeated key keeps its first place and takes its last value, and keys that
; are equal in Python (1, 1.0 and true) are one.  What the loader refuses
; answers (yaml:failed KIND DETAIL), and so does a value that holds itself.
(: __cetta_lib_yaml (-> Atom Atom Atom))
(: yaml:safe-load (-> %Undefined% Atom))
(: yaml:safe-load-all (-> %Undefined% Atom))

(= (yaml:safe-load $text)
   (function (chain (eval (__cetta_lib_yaml safe-load ($text))) $value (return $value))))

(= (yaml:safe-load-all $text)
   (function (chain (eval (__cetta_lib_yaml safe-load-all ($text))) $value (return $value))))
