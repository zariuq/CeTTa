; A bare module selects Relay. A pair selects a named dialect and module.
; Resolve computed values with let before calling.
(: __cetta_lib_receive (-> Atom Atom Atom Atom))
(: receiver:ask (-> Atom Atom Atom Atom))
(= (receiver:ask $module $topic $request)
   (function (chain (eval (__cetta_lib_receive $module $topic $request)) $r (return $r))))
