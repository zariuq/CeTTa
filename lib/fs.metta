(= (fs:read-text $path)
   (function
     (chain (eval (__cetta_lib_fs_read_text $path)) $result (return $result))))

; Structured results: ("ok" text), ("limit" max-bytes), ("missing" cwd),
; ("directory" ""), ("denied" ""), or ("error" class detail).
; 0 means unlimited. Raw preserves bytes; replace repairs malformed UTF-8.
(= (fs:read-text-result $path $max-bytes $errors)
   (function (chain (eval (__cetta_lib_fs_read_text_result $path $max-bytes $errors)) $result
     (return $result))))

(= (fs:write $path $text)
   (function
     (chain (eval (__cetta_lib_fs_write $path $text)) $result (return $result))))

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
   (function
     (chain (eval (__cetta_lib_fs_append_text $path $text)) $result (return $result))))

(= (fs:exists $path)
   (function
     (chain (eval (__cetta_lib_fs_exists $path)) $result (return $result))))

(= (fs:canonical-path $path)
   (function
     (chain (eval (__cetta_lib_fs_canonical_path $path)) $result (return $result))))

(= (fs:try-canonical-path $path)
   (function
     (chain (eval (__cetta_lib_fs_try_canonical_path $path)) $result (return $result))))

; Resolve a relative path against the directory containing a base file, then
; canonicalize the existing target. Absolute requested paths are accepted
; unchanged. Failure remains data rather than an evaluator error.
(= (fs:try-canonical-from-file $base-file $requested-path)
   (function
     (chain (eval (__cetta_lib_fs_try_canonical_from_file $base-file $requested-path)) $result (return $result))))

; Resolve a relative path beneath an explicit directory, then canonicalize
; the existing target. This operation performs no environment-variable or
; working-directory search.
(= (fs:try-canonical-under $directory $requested-path)
   (function
     (chain (eval (__cetta_lib_fs_try_canonical_under $directory $requested-path)) $result (return $result))))

(= (fs:read-lines $path)
   (function
     (chain (eval (__cetta_lib_fs_read_lines $path)) $result (return $result))))

; Entry kind is an enumeration hint. Use metadata for a resolved observation.
; HE's Atom result contract preserves the observation's constructor fields.
; Public operands are computed once; the native receives their data intact.
(: __cetta_lib_fs_metadata (-> Atom Atom Atom))
(: __cetta_lib_fs_open_directory (-> Atom Atom))
(: __cetta_lib_fs_next_entry (-> Atom Atom))
(: __cetta_lib_fs_open_read (-> Atom Atom))
(: __cetta_lib_fs_read_chunk (-> Atom Atom Atom))
(: __cetta_lib_fs_read_until (-> Atom Atom Atom Atom))
(: __cetta_lib_fs_with_open_read (-> Atom Atom Atom))
(: __cetta_lib_fs_close (-> Atom Atom))
(: fs:metadata (-> %Undefined% %Undefined% Atom))
(: fs:open-directory (-> %Undefined% Atom))
(: fs:next-entry (-> %Undefined% Atom))
(: fs:open-read (-> %Undefined% Atom))
(: fs:read-chunk (-> %Undefined% %Undefined% Atom))
(: fs:read-until (-> %Undefined% %Undefined% %Undefined% Atom))
(: fs:read-line (-> %Undefined% %Undefined% Atom))
(: fs:with-open-read (-> %Undefined% %Undefined% Atom))
(: fs:close (-> %Undefined% Atom))
(: __cetta_lib_fs_stat (-> Atom Atom Atom))
(: __cetta_lib_fs_remove (-> Atom Atom))
(: __cetta_lib_fs_make_directory (-> Atom Atom Atom))
(: __cetta_lib_fs_remove_directory (-> Atom Atom))
(: fs:stat (-> %Undefined% %Undefined% Atom))
(: fs:remove (-> %Undefined% Atom))
(: fs:make-directory (-> %Undefined% %Undefined% Atom))
(: fs:remove-directory (-> %Undefined% Atom))
(= (fs:stat $path $links)
   (function (chain (eval (__cetta_lib_fs_stat $path $links)) $result
     (return $result))))
(= (fs:remove $path)
   (function (chain (eval (__cetta_lib_fs_remove $path)) $result
     (return $result))))
(= (fs:make-directory $path $mode)
   (function (chain (eval (__cetta_lib_fs_make_directory $path $mode)) $result
     (return $result))))
(= (fs:remove-directory $path)
   (function (chain (eval (__cetta_lib_fs_remove_directory $path)) $result
     (return $result))))

(= (fs:metadata $path $links)
   (function (chain (eval (__cetta_lib_fs_metadata $path $links)) $result
     (return $result))))

(= (fs:open-directory $path)
   (function (chain (eval (__cetta_lib_fs_open_directory $path)) $result
     (return $result))))

(= (fs:next-entry $owner)
   (function (chain (eval (__cetta_lib_fs_next_entry $owner)) $result
     (return $result))))

(= (fs:open-read $path)
   (function (chain (eval (__cetta_lib_fs_open_read $path)) $result
     (return $result))))

; A zero-size request is an empty chunk, not an end observation. Aliases share
; position; independently opened owners do not. Faults retain known progress.
(= (fs:read-chunk $owner $count)
   (function (chain (eval (__cetta_lib_fs_read_chunk $owner $count)) $result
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
