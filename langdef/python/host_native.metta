; What the runtime asks of lowered code (the native lane, Lower.module's C), on
; the PeTTa lane, where no code is lowered: the frames of lowered code in
; progress, innermost first from depth D, each (c:fr FRAME SPAN), are none,
; and a frame's code (m:frame LOCALS GLOBALS NAMESPACE CODE) has no lowered
; function to run it: (m:none), and the machine runs it; nor has a module's,
; nor is a module lowered (native:lower) or its kept tables bound to an object
; (native:bind, native:bind-image), nor are modules or exec'd texts on the
; machine tiered (native:note, native:note-text, native:tick).  A host that
; runs lowered code answers native: itself, a call it runs with (m:val V) or
; (m:err E).
(= (native:frames $d) ())
(= (native:run $frame) (m:none))
(= (native:run-module $code) (m:none))
(= (native:lower $code) (m:none))
(= (native:lower-kept $code) (m:none))
(= (native:bind $code $tables) false)
(= (native:bind-image) false)
(= (native:note $entry $code) false)
(= (native:note-text $entry $code $size) false)
(= (native:tick $code $id) true)
