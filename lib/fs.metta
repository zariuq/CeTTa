;; Inspect the kernel ABI and apply an authored filesystem plan to the
;; calling thread. Rules for existing sibling threads and open file
;; descriptors are outside this operation's scope.
(: __cetta_lib_fs_landlock_abi (-> Atom Atom))
(: __cetta_lib_fs_landlock_apply (-> Atom Atom Atom))
(: fs:landlock-abi (-> Atom))
(: fs:landlock-apply (-> Number Atom Atom))
(= (fs:landlock-abi)
   (function (chain (eval (__cetta_lib_fs_landlock_abi ())) $result (return $result))))
(= (fs:landlock-apply $handled $rules)
   (function (chain (eval (__cetta_lib_fs_landlock_apply $handled $rules)) $result (return $result))))

(= (fs:read-text $path)
   (function (chain (eval (__cetta_lib_fs_read_text $path)) $result
     (return $result))))

; Structured results: ("ok" text), ("limit" max-bytes), ("missing" cwd),
; ("directory" ""), ("denied" ""), or ("error" class detail).
; 0 means unlimited. Raw preserves bytes; replace repairs malformed UTF-8.
(= (fs:read-text-result $path $max-bytes $errors)
   (function (chain (eval (__cetta_lib_fs_read_text_result $path $max-bytes $errors)) $result
     (return $result))))

(= (fs:write $path $text)
   (function (chain (eval (__cetta_lib_fs_write $path $text)) $result
     (return $result))))

; POSIX rename changes directory entries, not an open reader's inode. Within
; one filesystem, replacing a name publishes the complete new file at once.
; Cross-filesystem moves fail; there is no copy/delete fallback. The source's
; metadata moves with it. This is visibility atomicity, not crash durability.
(: __cetta_lib_fs_rename (-> Atom Atom Atom))
(: fs:rename (-> %Undefined% %Undefined% Atom))
(= (fs:rename $source $target)
   (function (chain (eval (__cetta_lib_fs_rename $source $target)) $result
     (return $result))))

(= (fs:append-text $path $text)
   (function (chain (eval (__cetta_lib_fs_append_text $path $text)) $result
     (return $result))))

(= (fs:exists $path)
   (function (chain (eval (__cetta_lib_fs_exists $path)) $result
     (return $result))))

(= (fs:canonical-path $path)
   (function (chain (eval (__cetta_lib_fs_canonical_path $path)) $result
     (return $result))))

(= (fs:try-canonical-path $path)
   (function (chain (eval (__cetta_lib_fs_try_canonical_path $path)) $result
     (return $result))))

; Resolve a relative path against the directory containing a base file, then
; canonicalize the existing target. Absolute requested paths are accepted
; unchanged. Failure remains data rather than an evaluator error.
(= (fs:try-canonical-from-file $base-file $requested-path)
   (function (chain (eval (__cetta_lib_fs_try_canonical_from_file $base-file $requested-path)) $result
     (return $result))))

; Resolve a relative path beneath an explicit directory, then canonicalize
; the existing target. This operation performs no environment-variable or
; working-directory search.
(= (fs:try-canonical-under $directory $requested-path)
   (function (chain (eval (__cetta_lib_fs_try_canonical_under $directory $requested-path)) $result
     (return $result))))

(= (fs:read-lines $path)
   (function (chain (eval (__cetta_lib_fs_read_lines $path)) $result
     (return $result))))

; The complete lines within bytes [start, end) of a file (end -1: its end).
; A range starting inside the file begins at the next line.
(= (fs:read-lines-between $path $start $end)
   (function (chain (eval (__cetta_lib_fs_read_lines_between $path $start $end)) $result
     (return $result))))

; Streaming numbered window: ("window" start count more numbered-text empty).
; Tree page: ("page" text more next-offset) or ("not-directory" path).
; Grep page: ("matches" text more next-offset files-scanned errors).
; Page sizes, offsets, recursion depth and skipped names are caller choices.
; Read errors are ("error" detail). Search uses PCRE2 when available.
; Update: ("written" absolute-path bytes sha256-prefix backup-path),
; ("count" occurrences path) for a non-unique edit, or ("error" detail).
; Updates preserve bytes on append, normalize newlines on a strict UTF-8 edit,
; and atomically replace with a collision-free backup in the supplied directory.
; Operation replace is an atomic state-file update without a backup.
(= (fs:line-window $path $start $count)
   (function (chain (eval (__cetta_lib_fs_line_window $path $start $count)) $result
     (return $result))))

(= (fs:tree-page $path $depth $limit $offset $skips)
   (function (chain (eval (__cetta_lib_fs_tree_page $path $depth $limit $offset $skips)) $result
     (return $result))))

(= (fs:grep-page $pattern $path $limit $offset $skips)
   (function (chain (eval (__cetta_lib_fs_grep_page $pattern $path $limit $offset $skips)) $result
     (return $result))))

(= (fs:update-text $path $operation $first $second $backup-directory)
   (function (chain (eval (__cetta_lib_fs_update_text $path $operation $first $second $backup-directory)) $result
     (return $result))))

(= (fs:is-file $path)
   (function (chain (eval (__cetta_lib_fs_is_file $path)) $result
     (return $result))))

; Seek to the requested tail, repairing invalid UTF-8 as read-text-result does.
; Returns (fs:tail total-bytes truncated text). 0 requests the whole file.
(= (fs:tail-text $path $bytes)
   (function (chain (eval (__cetta_lib_fs_tail_text $path $bytes)) $result
     (return $result))))

; Names only, excluding . and ..; errors stay explicit. No implicit page cap.
(= (fs:entries $path)
   (function (chain (eval (__cetta_lib_fs_entries $path)) $result
     (return $result))))

; Entry kind is an enumeration hint. Use metadata for a resolved observation:
; (fs:info KIND SIZE (fs:identity DEVICE INODE)) for the policy follow or
; no-follow; follow-modified and no-follow-modified add (fs:modified SECONDS
; NANOSECONDS), follow-permissions and no-follow-permissions add
; (fs:permissions BITS), Python's stat.S_IMODE of the mode.
; HE's Atom result contract preserves the observation's constructor fields.
; Public operands are computed once; the native receives their data intact.
(: __cetta_lib_fs_metadata (-> Atom Atom Atom))
(: __cetta_lib_fs_open_directory (-> Atom Atom))
(: __cetta_lib_fs_next_entry (-> Atom Atom))
(: __cetta_lib_fs_open_read (-> Atom Atom))
(: __cetta_lib_fs_open_read (-> Atom Atom Atom))
(: __cetta_lib_fs_read_chunk (-> Atom Atom Atom))
(: __cetta_lib_fs_read_chunk (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_seek (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_read_until (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_with_open_read (-> Atom Atom Atom))
(: __cetta_lib_fs_close (-> Atom Atom))
(: fs:metadata (-> %Undefined% %Undefined% Atom))
(: fs:open-directory (-> %Undefined% Atom))
(: fs:next-entry (-> %Undefined% Atom))
(: fs:open-read (-> %Undefined% Atom))
(: fs:open-read (-> %Undefined% %Undefined% Atom))
(: fs:read-chunk (-> %Undefined% %Undefined% Atom))
(: fs:read-chunk (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:seek (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:read-until (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:read-line (-> %Undefined% %Undefined% Atom))
(: fs:with-open-read (-> %Undefined% %Undefined% Atom))
(: fs:close (-> %Undefined% Atom))
(: __cetta_lib_fs_stat (-> Atom Atom Atom))
(: __cetta_lib_fs_remove_directory (-> Atom Atom))
(: fs:stat (-> %Undefined% %Undefined% Atom))
(: fs:remove-directory (-> %Undefined% Atom))
(= (fs:stat $path $links)
   (function (chain (eval (__cetta_lib_fs_stat $path $links)) $result
     (return $result))))
(= (fs:remove-directory $path)
   (function (chain (eval (__cetta_lib_fs_remove_directory $path)) $result
     (return $result))))


(= (fs:metadata $path $links)
   (function (chain (eval (__cetta_lib_fs_metadata $path $links)) $result
     (return $result))))

; os.path.getsize: the size in bytes of what PATH names, symbolic links
; followed, or the failure fs:metadata reports, such as
; (fs:failed fs:missing ...).
(= (fs:size $path)
   (case (fs:metadata $path follow)
     (((fs:info $kind $size $identity) $size)
      ($failure $failure))))

(= (fs:open-directory $path)
   (function (chain (eval (__cetta_lib_fs_open_directory $path)) $result
     (return $result))))

(= (fs:next-entry $owner)
   (function (chain (eval (__cetta_lib_fs_next_entry $owner)) $result
     (return $result))))

(= (fs:open-read $path)
   (function (chain (eval (__cetta_lib_fs_open_read $path)) $result
     (return $result))))

; Passing file as a second argument checks the opened descriptor with fstat(2)
; and rejects directories with EISDIR without altering the one-argument form.
(= (fs:open-read $path $kind)
   (function (chain (eval (__cetta_lib_fs_open_read $path $kind)) $result
     (return $result))))

; A zero-size request is an empty chunk, not an end observation. Aliases share
; position; independently opened owners do not. Faults retain known progress.
(= (fs:read-chunk $owner $count)
   (function (chain (eval (__cetta_lib_fs_read_chunk $owner $count)) $result
     (return $result))))

; An explicit byte offset observes the same owned file without changing the
; sequential cursor. The chunk's position is that offset; a short read is
; progress, not EOF. Counts and offsets must be nonnegative integers.
(= (fs:read-chunk $owner $count $offset)
   (function (chain (eval (__cetta_lib_fs_read_chunk $owner $count $offset)) $result
     (return $result))))

; Reposition an owned reader or writer atomically via lseek(2). whence is set,
; current or end; offset is a signed integer. Answers (fs:offset new-offset) on
; success or (fs:failed ...) leaving the file position unchanged. Aliases share
; the descriptor and updated cursor immediately.
(= (fs:seek $owner $offset $whence)
   (function (chain (eval (__cetta_lib_fs_seek $owner $offset $whence)) $result
     (return $result))))

; Buffered delimited read up to and including delimiter byte (0..255), bounded
; by max-bytes (>= 1). Returns (fs:record bytes offset), (fs:end offset), or
; (fs:failed fs:limit-exceeded|... ...).
(= (fs:read-until $owner $delimiter $max-bytes)
   (function (chain (eval (__cetta_lib_fs_read_until $owner $delimiter $max-bytes)) $result
     (return $result))))

(= (fs:read-line $owner $max-bytes)
   (function (chain (eval (__cetta_lib_fs_read_until $owner 10 $max-bytes)) $result
     (return $result))))

; Scoped file-reader bracket: opens path, calls ($fn $owner), and always closes
; $owner on return, empty, error, raise, or interruption.
(= (fs:with-open-read $path $fn)
   (function (chain (eval (__cetta_lib_fs_with_open_read $path $fn)) $result
     (return $result))))

(= (fs:close $owner)
   (function (chain (eval (__cetta_lib_fs_close $owner)) $result
     (return $result))))

; A writer owns a descriptor opened as Python's os.open opens one for writing.
; flags lists "append", "create", "truncate" and "exclusive"; mode is the
; creation mode, which the umask narrows (384 is 0o600, 438 is 0o666).
; write-all writes every byte of a text and answers (fs:written bytes); a
; fault keeps the owner open and its progress counts the owner's bytes in all.
; sync is fsync, including an owned directory after publishing a rename.
; lock takes exclusive or shared, waiting for a conflicting
; holder, as fcntl.flock does; exclusive-nowait and shared-nowait answer
; fs:held at once instead. unlock releases it. set-mode is os.fchmod,
; answering fs:mode-set; given a path instead of an owner it is os.chmod, which
; follows a symbolic link. Syncing, setting the mode, locking and closing accept
; readers too. Closing, the last holder's release, or the
; process's end closes the descriptor, which releases its lock.
(: __cetta_lib_fs_open_write (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_write_all (-> Atom Atom Atom))
(: __cetta_lib_fs_sync (-> Atom Atom))
(: __cetta_lib_fs_lock (-> Atom Atom Atom))
(: __cetta_lib_fs_unlock (-> Atom Atom))
(: __cetta_lib_fs_set_mode (-> Atom Atom Atom))
(: fs:open-write (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:write-all (-> %Undefined% %Undefined% Atom))
(: fs:sync (-> %Undefined% Atom))
(: fs:lock (-> %Undefined% %Undefined% Atom))
(: fs:unlock (-> %Undefined% Atom))
(: fs:set-mode (-> %Undefined% %Undefined% Atom))
(= (fs:open-write $path $flags $mode)
   (function (chain (eval (__cetta_lib_fs_open_write $path $flags $mode)) $result
     (return $result))))

(= (fs:write-all $owner $text)
   (function (chain (eval (__cetta_lib_fs_write_all $owner $text)) $result
     (return $result))))

(= (fs:sync $owner)
   (function (chain (eval (__cetta_lib_fs_sync $owner)) $result
     (return $result))))

(= (fs:lock $owner $mode)
   (function (chain (eval (__cetta_lib_fs_lock $owner $mode)) $result
     (return $result))))

(= (fs:unlock $owner)
   (function (chain (eval (__cetta_lib_fs_unlock $owner)) $result
     (return $result))))

(= (fs:set-mode $owner $mode)
   (function (chain (eval (__cetta_lib_fs_set_mode $owner $mode)) $result
     (return $result))))

; os.unlink: () or (fs:failed ...) with the errno, a directory included.
; os.access: True when access(2) grants the real user every named permission,
; "read", "write" and "execute", or, naming none, when the path exists. A
; refusal is False, never a failure.
(: __cetta_lib_fs_remove (-> Atom Atom))
(: __cetta_lib_fs_access (-> Atom Atom Atom))
(: fs:remove (-> %Undefined% Atom))
(: fs:access (-> %Undefined% %Undefined% Atom))
(= (fs:remove $path)
   (function (chain (eval (__cetta_lib_fs_remove $path)) $result
     (return $result))))

(= (fs:access $path $permissions)
   (function (chain (eval (__cetta_lib_fs_access $path $permissions)) $result
     (return $result))))

; Path.mkdir(mode, parents, exist_ok) as Python 3.12 runs it: 2-arg form uses
; parents=True, exist_ok=True; 4-arg form passes explicit booleans. Missing
; parents get mode 0777 (511) and the last directory the given mode, both
; narrowed by the umask. Any refusal is (fs:failed ...) naming the directory.
(: __cetta_lib_fs_make_directories (-> Atom Atom Atom))
(: __cetta_lib_fs_make_directories (-> Atom Atom Atom Atom Atom))
(: fs:make-directories (-> %Undefined% %Undefined% Atom))
(: fs:make-directories (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(= (fs:make-directories $path $mode)
   (function (chain (eval (__cetta_lib_fs_make_directories $path $mode)) $result
     (return $result))))
(= (fs:make-directories $path $mode $parents $exist-ok)
   (function (chain (eval (__cetta_lib_fs_make_directories $path $mode $parents $exist-ok)) $result
     (return $result))))

; Resolve PATH to an absolute path following symbolic links, as Python 3.12
; does. MODE strict is os.path.realpath(strict=True) and
; Path.resolve(strict=True): a missing name fails, and a symbolic-link cycle
; fails with fs:loop naming the revisited link. non-strict is
; Path.resolve(strict=False): missing names are kept, and a cycle, kept
; unresolved, fails with fs:loop when a stat of the result meets ELOOP.
; keep-cycles is os.path.realpath(strict=False): the cycle stays unresolved,
; the rest of the path appended and normalized. Returns (fs:resolved
; CANONICAL) or (fs:failed ...).
(: __cetta_lib_fs_resolve_path (-> Atom Atom Atom))
(: fs:resolve-path (-> %Undefined% %Undefined% Atom))
(= (fs:resolve-path $path $mode)
   (function (chain (eval (__cetta_lib_fs_resolve_path $path $mode)) $result
     (return $result))))

; A walker owns every open directory in its traversal. current observes the
; pending entry without advancing; step applies one explicit descent decision.
(: __cetta_lib_fs_walk_open (-> Atom Atom))
(: __cetta_lib_fs_walk_current (-> Atom Atom))
(: __cetta_lib_fs_walk_step (-> Atom Atom Atom))
(: __cetta_lib_fs_walk_metadata (-> Atom Atom Atom))
(: fs:walk-open (-> %Undefined% Atom))
(: fs:walk-current (-> %Undefined% Atom))
(: fs:walk-step (-> %Undefined% %Undefined% Atom))
(: fs:walk-metadata (-> %Undefined% %Undefined% Atom))
(= (fs:walk-open $path)
   (function (chain (eval (__cetta_lib_fs_walk_open $path)) $result
     (return $result))))
(= (fs:walk-current $owner)
   (function (chain (eval (__cetta_lib_fs_walk_current $owner)) $result
     (return $result))))
(= (fs:walk-step $owner $action)
   (function (chain (eval (__cetta_lib_fs_walk_step $owner $action)) $result
     (return $result))))
(= (fs:walk-metadata $owner $links)
   (function (chain (eval (__cetta_lib_fs_walk_metadata $owner $links)) $result
     (return $result))))

; exclusions is a tuple of basenames. Only missing entries are skipped after
; a metadata/descent race; other faults remain observations for the caller.
; Structural decomposition keeps callable observation constructors inert.
(: fs:walk-next (-> %Undefined% %Undefined% Atom %Undefined%))
(= (fs:walk-next $owner $links $exclusions)
  (if (or (== $links follow) (== $links no-follow))
    (let $current (fs:walk-current $owner)
      (fs:walk-follow-current $owner $links $exclusions $current))
    (fs:walk-metadata $owner $links)))
(: fs:walk-excluded (-> Atom Atom %Undefined%))
(= (fs:walk-excluded $name $exclusions)
  (case $exclusions
    ((() False)
     ($nonempty (let ($first $rest) (decons-atom $nonempty)
       (if (== $first $name) True (fs:walk-excluded $name $rest)))))))
(: fs:walk-follow-current (-> Atom Atom Atom Atom %Undefined%))
(: fs:walk-publish (-> Atom %Undefined%))
(= (fs:walk-publish $current)
  (let ($head $fields) (decons-atom $current) (fs:walk-cons $head $fields)))
(: fs:walk-cons (-> Atom Atom Atom))
(= (fs:walk-cons $head $fields)
  (function (chain (eval (cons-atom $head $fields)) $result (return $result))))
(: fs:walk-advance (-> Atom %Undefined% Atom Atom %Undefined%))
(= (fs:walk-advance $owner $action $links $exclusions)
  (let $next (fs:walk-step $owner $action)
    (fs:walk-selected $owner $links $exclusions $next)))
(= (fs:walk-follow-current $owner $links $exclusions $current)
  (if (== $current fs:walk-ready)
    (fs:walk-advance $owner skip $links $exclusions)
    (let ($head $fields) (decons-atom $current)
      (case $head
        ((fs:walk-entry
          (let ($path $relative $name $hint $index) $fields
            (if (fs:walk-excluded $name $exclusions)
              (fs:walk-advance $owner skip $links $exclusions)
              (let $info (fs:walk-metadata $owner $links)
                (let ($kind $details) (decons-atom $info)
                  (case $kind
                    ((fs:info
                      (let ($type $size $identity) $details
                        (fs:walk-advance $owner
                            (if (== $type directory)
                              (if (== $links follow) descend-follow descend) skip)
                          $links $exclusions)))
                     (fs:failed
                      (let ($reason $operation $failed-path $code $progress $message) $details
                        (if (== $reason fs:missing)
                          (fs:walk-advance $owner skip $links $exclusions)
                          (fs:walk-publish $info)))))))))))
         ($other (fs:walk-publish $current)))))))
(: fs:walk-selected (-> Atom Atom Atom Atom %Undefined%))
(= (fs:walk-selected $owner $links $exclusions $current)
  (let ($head $fields) (decons-atom $current)
    (case $head
      ((fs:walk-entry
        (let ($path $relative $name $hint $index) $fields
          (if (fs:walk-excluded $name $exclusions)
            (fs:walk-advance $owner skip $links $exclusions)
            (fs:walk-publish $current))))
       (fs:failed
        (let ($reason $operation $path $code $progress $message) $fields
          (let ($progress-head $progress-fields) (decons-atom $progress)
            (let ($observed $position) $progress-fields
              (if (and (== $reason fs:missing) (== $position known-position))
                (fs:walk-advance $owner skip $links $exclusions)
                (fs:walk-publish $current))))))
       ($other (fs:walk-publish $current))))))

; A versioned metadata observation; old fs:metadata tuples are unchanged.
; The extra fields are modification/change times, permissions and allocated
; blocks in POSIX 512-byte units. Follow policy is explicit.
(: fs:metadata-v2 (-> %Undefined% %Undefined% Atom))
(= (fs:metadata-v2 $path $links)
   (function (chain (eval (__cetta_lib_fs_metadata $path (fs:observed-v2 $links))) $result
     (return $result))))
; Stream a regular file with bounded buffering. A changed file/path refuses;
; success is (fs:hashed-v1 HEX (fs:info-v2 ...)). No digest is returned for a
; partial read. This does not claim an immutable filesystem snapshot.
(: fs:sha256-file (-> %Undefined% Atom))
(= (fs:sha256-file $path)
   (function (chain (eval (__cetta_lib_fs_metadata $path content-sha256)) $result (return $result))))

; Expand a POSIX pathname glob pattern (matching CPython glob.glob semantics:
; raw readdir order, leading-dot filtering unless explicit dot or include-hidden,
; lstat for literal paths and non-directory wildcards so broken symlinks match,
; stat-following S_ISDIR for trailing slashes and intermediate wildcard segments,
; and empty matches for missing or unreadable paths).
; The 1-, 3-, and 4-argument forms preserve the raw POSIX byte default.
; The optional 5th argument explicitly selects the call-boundary representation:
;   - raw: NUL-free raw POSIX bytes in and out (default),
;   - surrogatepass: CPython 3.12 str mode (surrogatepass UTF-8 in/out, fnmatch
;     in codepoint space, cetta_fs_os_encode/decode at syscall boundaries; NUL
;     or non-PEP-383 surrogates return empty on lexists/isdir and fail with
;     (fs:failed fs:value-error ...) or (fs:unicode-encode-error ...) only when
;     scandir/opendir is reached),
;   - bytes: CPython 3.12 bytes mode (raw byte string or dense rank-1 U8 byte
;     tensor in, byte-wise fnmatch, raw byte strings out, exact scandir NUL split).
; Returns (fs:glob-matches (PATH ...)), (fs:unicode-encode-error ...), or (fs:failed ...).
(: __cetta_lib_fs_glob (-> Atom Atom))
(: __cetta_lib_fs_glob (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_glob (-> Atom Atom Atom Atom Atom))
(: __cetta_lib_fs_glob (-> Atom Atom Atom Atom Atom Atom))
(: fs:glob (-> %Undefined% Atom))
(: fs:glob (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:glob (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: fs:glob (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(= (fs:glob $pattern)
   (function (chain (eval (__cetta_lib_fs_glob $pattern)) $result (return $result))))
(= (fs:glob $pattern $recursive $include-hidden)
   (function (chain (eval (__cetta_lib_fs_glob $pattern $recursive $include-hidden)) $result (return $result))))
(= (fs:glob $pattern $recursive $include-hidden $root-dir)
   (function (chain (eval (__cetta_lib_fs_glob $pattern $recursive $include-hidden $root-dir)) $result (return $result))))
(= (fs:glob $pattern $recursive $include-hidden $root-dir $mode)
   (function (chain (eval (__cetta_lib_fs_glob $pattern $recursive $include-hidden $root-dir $mode)) $result (return $result))))

; Pure POSIX UTF-8 surrogateescape path codec (matching CPython 3.12
; os.fsencode / os.fsdecode on UTF-8 POSIX locales). Embedded NUL is accepted
; as ordinary data; syscall NUL refusal stays at each OS operation boundary.
;
; (fs:os-encode TEXT-OR-U8-BYTES) encodes surrogatepass UTF-8 Python text into
; raw POSIX bytes (or passes a dense rank-1 U8 byte tensor through unchanged):
;   - (fs:encoded RAW-BYTES-STRING) on success,
;   - (fs:unicode-encode-error START END CODEPOINT "surrogates not allowed")
;     when TEXT contains a non-PEP-383 surrogate (U+D800..U+DC7F or
;     U+DD00..U+DFFF), with CPython's exact codepoint run span [START, END),
;   - (fs:failed fs:invalid-utf8 os-encode "" BYTE-OFFSET
;       (fs:progress CP-OFFSET known-position) "malformed surrogatepass UTF-8")
;     when a string input is not valid surrogatepass UTF-8, or
;   - (fs:failed fs:invalid-argument|fs:capacity os-encode ...) on bad type/overflow.
;
; (fs:os-decode RAW-BYTES-OR-U8-BYTES) decodes raw POSIX bytes (string or dense
; rank-1 U8 byte tensor) via UTF-8 surrogateescape (PEP 383 1-byte-at-a-time
; mapping of ill-formed bytes 0x80..0xFF to U+DC80..U+DCFF in surrogatepass UTF-8):
;   - (fs:decoded TEXT-STRING) on success, or
;   - (fs:failed fs:invalid-argument|fs:capacity os-decode ...) on bad type/overflow.
(: __cetta_lib_fs_os_encode (-> Atom Atom))
(: __cetta_lib_fs_os_decode (-> Atom Atom))
(: fs:os-encode (-> %Undefined% Atom))
(: fs:os-decode (-> %Undefined% Atom))
(= (fs:os-encode $value)
   (function (chain (eval (__cetta_lib_fs_os_encode $value)) $result (return $result))))
(= (fs:os-decode $value)
   (function (chain (eval (__cetta_lib_fs_os_decode $value)) $result (return $result))))

; Raw single-directory mkdir(2) syscall without pathlib spelling normalization
; or parent/exist-ok handling, matching POSIX os.mkdir(path, mode). MODE is an
; integer in 0..07777 (narrowed by the process umask). Returns () on success or
; structured (fs:failed ...) carrying the exact kernel errno and raw path.
(: __cetta_lib_fs_make_directory (-> Atom Atom Atom))
(: fs:make-directory (-> %Undefined% %Undefined% Atom))
(= (fs:make-directory $path $mode)
   (function (chain (eval (__cetta_lib_fs_make_directory $path $mode)) $result (return $result))))

; Read-only descriptor observation for a live file-writer or file-reader owner:
; returns (fs:stream-observed BLOCK-SIZE IS-TTY) with st_blksize from fstat(2)
; and terminal status from isatty(3), or (fs:failed ...) without mutating the handle.
(: __cetta_lib_fs_stream_info (-> Atom Atom))
(: fs:stream-info (-> %Undefined% Atom))
(= (fs:stream-info $owner)
   (function (chain (eval (__cetta_lib_fs_stream_info $owner)) $result (return $result))))

; Descriptor-relative (*at) filesystem operations, descriptor fstat/truncate/
; fchown, and descriptor extended attributes (xattr / POSIX & NFSv4 ACLs).
; Where OWNER is a directory base, pass either symbol cwd (AT_FDCWD) or a live
; directory-reader owner. All success constructors are distinct inert symbols.
;
; (fs:open-directory-at OWNER NAME FLAGS) opens a directory with O_RDONLY |
; O_DIRECTORY (FLAGS list may include "no-follow" for O_NOFOLLOW).
; (fs:make-directory-at OWNER NAME MODE) runs raw mkdirat(2) (MODE 0..07777).
; (fs:open-at OWNER NAME read|write|read-write FLAGS MODE) opens a file-reader,
; file-writer, or file-read-write owner (FLAGS from "append", "create",
; "truncate", "exclusive", "no-follow", "non-block"; MODE 0..07777).
; (fs:fd-stat OWNER) and (fs:stat-at OWNER NAME follow|no-follow) return
; (fs:stat-observed KIND MODE SIZE (fs:identity DEV INO) NLINK UID GID).
; (fs:rename-at SRC-OWNER SRC-NAME DST-OWNER DST-NAME) runs renameat(2).
; (fs:remove-at OWNER NAME) runs unlinkat(dfd, name, 0).
; (fs:truncate OWNER LENGTH) runs ftruncate(2) at nonnegative LENGTH or symbol
; current (flushing writes and rewinding read-ahead on file-stream), returning
; fs:truncated while leaving stream position unchanged.
; (fs:set-owner OWNER UID GID) runs fchown(2) (-1 unchanged), returning fs:owner-set.
; (fs:fd-getxattr OWNER NAME) returns (fs:xattr-value RAW-BYTES-STRING) or
; (fs:failed ...) preserving kernel ENOTSUP/ENODATA.
; (fs:fd-setxattr OWNER NAME VALUE) accepts raw string or dense rank-1 U8 bytes
; and returns fs:xattr-set.
; (fs:fd-removexattr OWNER NAME) runs fremovexattr(2), returning fs:xattr-removed.
(: __cetta_lib_fs_open_directory_at (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_make_directory_at (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_open_at (-> Atom Atom Atom Atom Atom Atom))
(: __cetta_lib_fs_fd_stat (-> Atom Atom))
(: __cetta_lib_fs_stat_at (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_rename_at (-> Atom Atom Atom Atom Atom))
(: __cetta_lib_fs_remove_at (-> Atom Atom Atom))
(: __cetta_lib_fs_truncate (-> Atom Atom Atom))
(: __cetta_lib_fs_set_owner (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_fd_getxattr (-> Atom Atom Atom))
(: __cetta_lib_fs_fd_setxattr (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_fd_removexattr (-> Atom Atom Atom))
(: __cetta_lib_fs_fd_copy_acl (-> Atom Atom Atom))
(: fs:open-directory-at (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:make-directory-at (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:open-at (-> %Undefined% %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: fs:fd-stat (-> %Undefined% Atom))
(: fs:stat-at (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:rename-at (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: fs:remove-at (-> %Undefined% %Undefined% Atom))
(: fs:truncate (-> %Undefined% %Undefined% Atom))
(: fs:set-owner (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:fd-getxattr (-> %Undefined% %Undefined% Atom))
(: fs:fd-setxattr (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:fd-removexattr (-> %Undefined% %Undefined% Atom))
(: fs:fd-copy-acl (-> %Undefined% %Undefined% Atom))
(= (fs:open-directory-at $owner $name $flags)
   (function (chain (eval (__cetta_lib_fs_open_directory_at $owner $name $flags)) $result (return $result))))
(= (fs:make-directory-at $owner $name $mode)
   (function (chain (eval (__cetta_lib_fs_make_directory_at $owner $name $mode)) $result (return $result))))
(= (fs:open-at $owner $name $access $flags $mode)
   (function (chain (eval (__cetta_lib_fs_open_at $owner $name $access $flags $mode)) $result (return $result))))
(= (fs:fd-stat $owner)
   (function (chain (eval (__cetta_lib_fs_fd_stat $owner)) $result (return $result))))
(= (fs:stat-at $owner $name $policy)
   (function (chain (eval (__cetta_lib_fs_stat_at $owner $name $policy)) $result (return $result))))
(= (fs:rename-at $src-owner $src-name $dst-owner $dst-name)
   (function (chain (eval (__cetta_lib_fs_rename_at $src-owner $src-name $dst-owner $dst-name)) $result (return $result))))
(= (fs:remove-at $owner $name)
   (function (chain (eval (__cetta_lib_fs_remove_at $owner $name)) $result (return $result))))
(= (fs:truncate $owner $length)
   (function (chain (eval (__cetta_lib_fs_truncate $owner $length)) $result (return $result))))
(= (fs:set-owner $owner $uid $gid)
   (function (chain (eval (__cetta_lib_fs_set_owner $owner $uid $gid)) $result (return $result))))
(= (fs:fd-getxattr $owner $name)
   (function (chain (eval (__cetta_lib_fs_fd_getxattr $owner $name)) $result (return $result))))
(= (fs:fd-setxattr $owner $name $value)
   (function (chain (eval (__cetta_lib_fs_fd_setxattr $owner $name $value)) $result (return $result))))
(= (fs:fd-removexattr $owner $name)
   (function (chain (eval (__cetta_lib_fs_fd_removexattr $owner $name)) $result (return $result))))
; (fs:fd-copy-acl SOURCE TARGET) gives TARGET the access ACL of SOURCE, as
; Python code copies one: on Linux the system.posix_acl_access and
; system.nfs4_acl attributes, one the filesystem does not support skipped and
; one SOURCE lacks removed from TARGET; on macOS fcopyfile(COPYFILE_ACL).
; Returns fs:acl-copied or (fs:failed ...).
(= (fs:fd-copy-acl $source $target)
   (function (chain (eval (__cetta_lib_fs_fd_copy_acl $source $target)) $result (return $result))))

; os.readlink: (fs:link-target BYTES), the target as the system holds it
; (fs:os-decode gives the str Python decodes from it), or (fs:failed ...).
(: __cetta_lib_fs_read_link (-> Atom Atom))
(: fs:read-link (-> %Undefined% Atom))
(= (fs:read-link $path)
   (function (chain (eval (__cetta_lib_fs_read_link $path)) $result (return $result))))

; Buffered and unbuffered file streams over owned or borrowed descriptors, plus
; anonymous unlinked temporary files and read-only descriptor number identity.
; Existing fs:* operations (fs:read-chunk, fs:write-all, fs:seek, fs:truncate,
; fs:close, fs:fd-stat, fs:lock, fs:unlock, fs:sync, fs:set-mode, fs:set-owner,
; fs:fd-getxattr, fs:fd-setxattr, fs:fd-removexattr, fs:stream-info) operate
; directly on live file-stream owners as well.
;
; (fs:open-stream OWNER MODE BUFFERING CLOSE-FD) wraps a live file or stream
; owner in a file-stream: MODE is read|write|read-write|append|append-read-write,
; BUFFERING is -1 (default), 0 (unbuffered), or a positive byte size, and
; CLOSE-FD is True (owned: closing the stream closes the underlying descriptor)
; or False (borrowed: closing the stream flushes and leaves the descriptor open).
; (fs:flush OWNER) flushes buffered writes (and rewinds read-ahead on read-write
; streams), returning fs:flushed.
; (fs:tell OWNER) returns (fs:offset POS) without flushing buffered writes.
; (fs:open-temp-file DIR BUFFERING) opens an unlinked anonymous read-write
; file-stream (DIR is default, a directory path, or a live directory-reader).
; (fs:fd-number OWNER) returns (fs:fd-observed INT) for a live file, stream, or
; directory owner.
(: __cetta_lib_fs_open_stream (-> Atom Atom Atom Atom Atom))
(: __cetta_lib_fs_flush (-> Atom Atom))
(: __cetta_lib_fs_tell (-> Atom Atom))
(: __cetta_lib_fs_open_temp_file (-> Atom Atom Atom))
(: __cetta_lib_fs_fd_number (-> Atom Atom))
(: fs:open-stream (-> %Undefined% %Undefined% %Undefined% %Undefined% Atom))
(: fs:flush (-> %Undefined% Atom))
(: fs:tell (-> %Undefined% Atom))
(: fs:open-temp-file (-> %Undefined% %Undefined% Atom))
(: fs:fd-number (-> %Undefined% Atom))
(= (fs:open-stream $owner $mode $buffering $close-fd)
   (function (chain (eval (__cetta_lib_fs_open_stream $owner $mode $buffering $close-fd)) $result (return $result))))
(= (fs:flush $owner)
   (function (chain (eval (__cetta_lib_fs_flush $owner)) $result (return $result))))
(= (fs:tell $owner)
   (function (chain (eval (__cetta_lib_fs_tell $owner)) $result (return $result))))
(= (fs:open-temp-file $dir $buffering)
   (function (chain (eval (__cetta_lib_fs_open_temp_file $dir $buffering)) $result (return $result))))
(= (fs:fd-number $owner)
   (function (chain (eval (__cetta_lib_fs_fd_number $owner)) $result (return $result))))

; Descriptor-relative empty directory removal and safe iterative tree removal.
; Where OWNER is a directory base, pass symbol cwd (AT_FDCWD) or a live
; directory-reader owner.
;
; (fs:remove-directory-at OWNER NAME) runs unlinkat(dfd, name, AT_REMOVEDIR).
; (fs:remove-tree OWNER PATH strict|ignore-errors) recursively removes a
; directory tree via owned descriptor-relative traversal without following
; symbolic links (refusing a top-level symlink with ELOOP and non-directories
; with ENOTDIR). In strict mode it stops on the first failure and returns a
; structured (fs:failed KIND remove-tree PATH ERRNO PROGRESS MSG). In
; ignore-errors mode it performs best-effort cleanup of all removable entries
; and returns (fs:tree-removed REMOVED-COUNT REFUSED-COUNT).
(: __cetta_lib_fs_remove_directory_at (-> Atom Atom Atom))
(: __cetta_lib_fs_remove_tree (-> Atom Atom Atom Atom))
(: fs:remove-directory-at (-> %Undefined% %Undefined% Atom))
(: fs:remove-tree (-> %Undefined% %Undefined% %Undefined% Atom))
(= (fs:remove-directory-at $owner $name)
   (function (chain (eval (__cetta_lib_fs_remove_directory_at $owner $name)) $result (return $result))))
(= (fs:remove-tree $owner $path $mode)
   (function (chain (eval (__cetta_lib_fs_remove_tree $owner $path $mode)) $result (return $result))))
