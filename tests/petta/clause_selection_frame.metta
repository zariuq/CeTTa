; The import and its caller each have a first variable. Neither
; position identifies the other variable or supplies its value.
!(import! &self clause_selection_frame_module)
!(let $outside 17 (result $outside (lookup-record (record a b) "one")))
!(let $outside 17 (result $outside (lookup-record (record retry c) "two")))
!(let $outside (record a b) (collapse (lookup-record (other a b) "one")))
!(let $outside 5 (lookup-record (record a b) (label first)))
