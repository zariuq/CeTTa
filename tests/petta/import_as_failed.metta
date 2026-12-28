; A module that has failed is not loaded, also where its file was loaded into a space before.
!(change-state! broken 0)
!(import! &elsewhere import_as_failed_lib)
!(change-state! broken 1)
!(case (catch (import-as! &self import_as_failed_lib k)) (((Error $what $where) fails) ($_ loaded)))
!(case (catch (import-as! &self import_as_failed_lib k)) (((Error $what $where) fails) ($_ loaded)))
!(collapse (k:price 2))
!(change-state! broken 0)
!(import-as! &self import_as_failed_lib k)
!(k:price 2)
!(k:late 2)
; What was loaded before is there as ever, once.
!(import! &elsewhere import_as_failed_lib)
!(collapse (match &elsewhere (= (late $x) $y) once))
