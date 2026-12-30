; What was made from a module, kept in a file.
;
; Reading a definition takes seconds. What comes out depends on nothing but the
; texts of the modules and on this compiler, so it is kept in the cache folder of
; the user, with every file that the reader looked for: where it was, and the
; digest of its text. If a file has another text now, is in another place, or is
; there where none was, or if the kept file was changed or cut off, it is made
; again. FUNCTION has one to five arguments.

; The value of FUNCTION for ARGUMENTS, which it makes from the modules at PATHS.
(= (prepared:kept $paths $function $arguments)
   (case (prepared:folder) (((some $folder) (prepared:kept-in $folder $paths $function $arguments)) ($_ (prepared:made $function $arguments)))))
(= (prepared:kept-in $folder $paths $function $arguments)
   (case (prepared:own-paths $paths)
     (((some $own)
       (let* (($dialect (gslt:dialect)) ($name (str:sha256 (repr ($dialect $own $function $arguments)))) ($file (str:join "" ($folder "/" $name ".metta"))))
         (case (prepared:stored $file)
           (((some $value) $value)
            ($_ (let* (($start (system:wall-time-ns)) ($before (gslt:files-asked)) ($_1 (gslt:files-asked-are (prepared:themselves $own)))
                       ($made (prepared:made $function $arguments)) ($asked (gslt:dedup (gslt:files-asked)))
                       ($_2 (gslt:files-asked-are (gslt:append $asked $before)))
                       ($_3 (if (prepared:older? $asked $start) (prepared:store $folder $file $asked $made) not-kept)))
                  $made))))))
      ($_4 (prepared:made $function $arguments)))))
(= (prepared:themselves LNil) LNil)
(= (prepared:themselves (LCons $path $paths)) (LCons ($path $path) (prepared:themselves $paths)))
(= (prepared:own-paths LNil) (some LNil))
(= (prepared:own-paths (LCons $path $more))
   (case ((prepared:own-path $path) (prepared:own-paths $more)) ((((some $own) (some $rest)) (some (LCons $own $rest))) ($_ none))))
(= (prepared:made $function $arguments)
   (case $arguments
     ((($a) ($function $a)) (($a $b) ($function $a $b)) (($a $b $c) ($function $a $b $c))
      (($a $b $c $d) ($function $a $b $c $d)) (($a $b $c $d $e) ($function $a $b $c $d $e)))))

; What is made from this value depends on the same files. A file of another
; compiler can have another form, so its digest comes first.
(= (prepared:stored $file)
   (case (prepared:text $file)
     (((some $text)
       (let* (($start (+ (str:find-index "\n" $text) 1)) ($end (str:byte-length $text)) ($rest (str:byte-slice $text $start $end)))
         (if (== $text (prepared:signed $rest))
             (let (Prepared $compiler $files $value) (parse $rest)
               (if (if (== $compiler (prepared:compiler)) (prepared:unchanged? $files) False)
                   (let* (($before (gslt:files-asked)) ($_ (gslt:files-asked-are (gslt:append (prepared:without-digests $files) $before)))) (some $value))
                   none))
             none)))
      ($_1 none))))
(= (prepared:without-digests LNil) LNil)
(= (prepared:without-digests (LCons ($path $found $digest) $files)) (LCons ($path $found) (prepared:without-digests $files)))
(= (prepared:signed $text) (let $digest (str:sha256 $text) (str:join "" ("; prepared " $digest "\n" $text))))
; Another program never sees half of a file. What cannot be made is not kept,
; nor what was made while one of the files changed.
(= (prepared:store $folder $file $asked $value)
   (case $value
     (((gslt:invalid $why $what) not-kept)
      ($_ (let* (($files (prepared:with-digests $asked)) ($compiler (prepared:compiler)) ($text (prepared:signed (repr (Prepared $compiler $files $value))))
                 ($here (system:getpid)) ($new (str:join "" ($file "." (repr $here) ".new"))) ($_1 (fs:make-directories $folder 448 True True)))
            (if (prepared:unchanged? $files) (case (fs:write $new $text) (((Error $_2 $_3) not-kept) ($_4 (fs:rename $new $file)))) not-kept))))))
(= (prepared:older? LNil $start) True)
(= (prepared:older? (LCons ($path $found) $files) $start)
   (if (or (== $found "") (< (prepared:changed-at $found) $start)) (prepared:older? $files $start) False))
; The eighth part is the time of the last change, in nanoseconds.
(= (prepared:changed-at $path) (let $stat (fs:stat $path follow) (if (> (size-atom $stat) 8) (index-atom $stat 8) (system:wall-time-ns))))

(= (prepared:folder)
   (let* (($cache (system:getenv-or-default "XDG_CACHE_HOME" "")) ($home (system:getenv-or-default "HOME" "")))
     (if (str:starts-with $cache "/") (some (str:concat $cache "/cetta/definitions"))
         (if (str:starts-with $home "/") (some (str:concat $home "/.cache/cetta/definitions")) none))))

; ---- the files ----
; (PATH FOUND DIGEST) for each file that was looked for, both empty if there was
; none.
(= (prepared:with-digests LNil) LNil)
(= (prepared:with-digests (LCons ($path $found) $files)) (LCons ($path $found (prepared:digest $found)) (prepared:with-digests $files)))
(= (prepared:digest $path) (if (== $path "") "" (case (prepared:text $path) (((some $text) (str:sha256 $text)) ($_ "")))))
(= (prepared:unchanged? LNil) True)
(= (prepared:unchanged? (LCons ($path $found $digest) $files))
   (if (and (== $found (case (prepared:own-path $path) (((some $own) $own) ($_ "")))) (== $digest (prepared:digest $found))) (prepared:unchanged? $files) False))
(= (prepared:text $path) (case (fs:read-text-result $path 0 "raw") ((("ok" $text) (some $text)) ($_ none))))
(= (prepared:own-path $path) (case (fs:try-canonical-path $path) (((FS:CanonicalPath $own) (some $own)) ($_ none))))

; The digest of the compiler itself, worked out once in a run.
!(bind! &prepared-compiler (new-state none))
(= (prepared:compiler)
   (case (get-state &prepared-compiler)
     ((none (let* (($digest (prepared:compiler-digest)) ($_ (change-state! &prepared-compiler $digest))) $digest))
      ($digest2 $digest2))))
(= (prepared:compiler-digest)
   (let* (($lib (str:concat (system:runtime-root) "/lib")) ($all (fs:entries (str:concat $lib "/gslt")))
          ($texts (prepared:digests-below (str:concat $lib "/gslt") $all))
          ($tops (prepared:digests-below $lib ("binding.metta" "collection.metta" "gslt_petta.metta" "gslt_programs.metta" "tcalc_gslt_transform.metta")))
          ($cetta (fs:metadata (system:executable) follow)))
     ; and the grammar of modules, and the CeTTa that runs it
     (str:sha256 (str:join "" ($texts $tops (prepared:digest (gslt:grammar-path)) (repr $cetta))))))
; Those of the MeTTa files among these entries of a folder, also deeper. What a run
; answers, in the files outside*.metta, is no part of a definition.
(= (prepared:digests-below $folder $entries)
   (if (== $entries ()) ""
       (let* ((($entry $more) (decons-atom $entries)) ($path (str:join "/" ($folder $entry))) ($rest (prepared:digests-below $folder $more)))
         (if (and (str:ends-with $entry ".metta") (not (str:starts-with $entry "outside")))
             (case (prepared:text $path) (((some $text) (let $digest (str:sha256 $text) (str:concat $digest $rest))) ($_ $rest)))
             (if (== (str:find-index "." $entry) -1) (let* (($below (fs:entries $path)) ($found (prepared:digests-below $path $below))) (str:concat $found $rest)) $rest)))))
