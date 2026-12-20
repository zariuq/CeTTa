; POSIX/USTAR/GNU/PAX tar archives with optional RFC 1952 gzip compression.
; Owned handles (tar-reader, tar-stream, tar-writer) release descriptors and
; compression state automatically when the evaluation context exits.
; All refusals remain structured data: (tar:failed KIND CODE DETAIL).

(: __cetta_lib_tar (-> Atom Atom Atom))
(: tar:open-read (-> %Undefined% %Undefined% Atom))
(: tar:members (-> %Undefined% Atom))
(: tar:extract-open (-> %Undefined% %Undefined% Atom))
(: tar:extract-read (-> %Undefined% %Undefined% Atom))
(: tar:open-write (-> %Undefined% %Undefined% %Undefined% Atom))
(: tar:add-file (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: tar:close (-> %Undefined% Atom))

; Open an archive for reading. Compression is gz, none, or auto.
; Returns (tar:reader HANDLE) or (tar:failed KIND CODE DETAIL).
(= (tar:open-read $path $compression)
   (function (chain (eval (__cetta_lib_tar open-read ($path $compression))) $value (return $value))))

; Scan and list all archive members in archive order:
; (tar:member-list ((tar:member INDEX NAME TYPE SIZE MODE MTIME LINKNAME) ...)).
; No path or type policy filtering is applied.
(= (tar:members $reader)
   (function (chain (eval (__cetta_lib_tar members ($reader))) $value (return $value))))

; Open a streaming reader for member INDEX of READER.
; Returns (tar:stream HANDLE), tar:no-data (for directories/devices/fifos),
; or (tar:failed KIND CODE DETAIL).
(= (tar:extract-open $reader $index)
   (function (chain (eval (__cetta_lib_tar extract-open ($reader $index))) $value (return $value))))

; Read up to MAX-BYTES (or all remaining bytes when MAX-BYTES < 0) from STREAM.
; Returns (tar:chunk RAW-BYTES), tar:eof, or (tar:failed KIND CODE DETAIL).
(= (tar:extract-read $stream $max-bytes)
   (function (chain (eval (__cetta_lib_tar extract-read ($stream $max-bytes))) $value (return $value))))

; Open an archive for writing. Compression is gz or none; mode is truncate or
; exclusive. Returns (tar:writer HANDLE) or (tar:failed KIND CODE DETAIL).
(= (tar:open-write $path $compression $mode)
   (function (chain (eval (__cetta_lib_tar open-write ($path $compression $mode))) $value (return $value))))

; Add SRC-PATH to WRITER under ARCNAME (stripping leading slashes). When
; RECURSIVE is True, directories descend in sorted order. Returns tar:added.
(= (tar:add-file $writer $src-path $arcname $recursive)
   (function (chain (eval (__cetta_lib_tar add-file ($writer $src-path $arcname $recursive))) $value (return $value))))

; Finish and close a tar-writer, tar-reader, or tar-stream handle.
(= (tar:close $handle)
   (function (chain (eval (__cetta_lib_tar close ($handle))) $value (return $value))))
