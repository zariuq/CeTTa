; Optional in-process native Chroma storage library backed by the pinned
; Chroma C ABI (vendor/chroma). No HTTP or TCP listener is opened. Live owners
; are tracked in CeTTa's native handle registry, share state across aliases,
; close deterministically on chroma:close, and release automatically on exit.
;
; Versioned inert data replies:
;   (ChromaInfoV1 available upstream-version abi-version)
;   (ChromaOpenedV1 owner)
;   (ChromaReplyV1 json-string)
;   (ChromaClosedV1)
;   (ChromaErrorV1 reason status-code json-string)

(: __cetta_lib_chroma_info (-> Atom Atom))
(: __cetta_lib_chroma_open (-> Atom Atom))
(: __cetta_lib_chroma_request (-> Atom Atom Atom))
(: __cetta_lib_chroma_close (-> Atom Atom))
(: chroma:info (-> Atom))
(: chroma:open (-> %Undefined% Atom))
(: chroma:request (-> %Undefined% %Undefined% Atom))
(: chroma:close (-> %Undefined% Atom))

(= (chroma:info)
   (function (chain (eval (__cetta_lib_chroma_info ())) $result (return $result))))
(= (chroma:open $config-json)
   (function (chain (eval (__cetta_lib_chroma_open $config-json)) $result (return $result))))
(= (chroma:request $owner $request-json)
   (function (chain (eval (__cetta_lib_chroma_request $owner $request-json)) $result (return $result))))
(= (chroma:close $owner)
   (function (chain (eval (__cetta_lib_chroma_close $owner)) $result (return $result))))
