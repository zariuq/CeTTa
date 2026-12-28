; A module that fails is not loaded.  The one that it has loaded is; in the compatibility
; profile that goes, too, as in the reference, and is loaded anew.
!(let $_ (collapse (import! &self import_fails/outer)) (println! "the outer module has failed"))
!(import! &self import_fails/inner)
!(println! (inner))
