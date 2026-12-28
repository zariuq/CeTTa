; A digest identifies canonical source, not a proof or a grant. Reading
; an image never enters a module or runs an Ask from its contents.
(= (image:pack $doc)
   (let $body (source:write atoms $doc)
     (case $body
       (((Unreadable $why) (Unreadable $why))
        ($text (RelayImage 1 (sha256 $text) $text))))))

(= (image:read $image)
   (case $image
     (((RelayImage 1 $key $body)
        (if (== (sha256 $body) $key)
            (let $doc (source:read atoms $body)
              (if (== (source:write atoms $doc) $body) $doc noncanonical))
            corrupt))
      ($unknown unknown-format))))

(= (image:load $image)
   (case (image:read $image)
     ((corrupt corrupt)
      (unknown-format unknown-format)
      (noncanonical noncanonical)
      ($source (module:install $source)))))

; A catalogue is a caller-selected Space. Only canonical records are
; installed. Loading by key checks both the requested key and its bytes.
(= (image:store $catalogue $image)
   (case $image
     (((RelayImage 1 $key $body)
        (case (image:read $image)
          ((corrupt corrupt)
           (noncanonical noncanonical)
           ($wellformed
             (let $_ (transform:commit-one $catalogue (absent (Entry $key $body)) (Entry $key $body))
               $key)))))
      ($other unknown-format))))

(= (image:lookup $catalogue $wanted)
   (case (match $catalogue (Entry $wanted $text) $text)
     ((Empty missing)
      ($body (image:load (RelayImage 1 $wanted $body))))))

(= (image:world $owner)
   (let $data (world:facts $owner)
     (image:pack (Source (Record (Knowledge $data))))))
(= (image:restore-world $image)
   (case (image:read $image)
     (((Source (Record (Knowledge $data))) (world:new $data))
      ($other invalid-world))))

; A checkpoint includes the original module and unfinished root tasks.
; It contains no live authority or request to repeat a delivered answer.
(= (image:work $handle)
   (let $cut (work:freeze $handle)
     (case $cut
       (((Residual 1 $module $policy $tasks)
           (image:pack (Source (Record $cut))))
        ($refusal $refusal)))))
(= (image:restore-work $image)
   (case (image:read $image)
     (((Source (Record $cut)) (work:restore $cut))
      ($other invalid-residual))))

; Alpha-renaming is an explicit edit, never a fallback for an exact
; source export. The canonical writer already numbers distinct slots
; by first occurrence. Read its tags as data, changing only variable
; spellings. Neither the ordinal nor any lexical binder is rewritten.
(= (image:rename-slots $tree)
   (if (== (get-metatype $tree) Expression)
      (case $tree
         (((var $old $ordinal) (var (format-args "x{}" ($ordinal)) $ordinal))
          ($other (map-atom $tree $node (image:rename-slots $node)))))
      $tree))

(= (image:named $doc)
   (case (source:write atoms $doc)
     (((Unreadable $why) (Unreadable $why))
      ($wire
        (let* (($raw (source:read metta $wire))
               ($names (image:rename-slots $raw))
               ($next (source:read atoms (source:write metta $names))))
          (if (=alpha $doc $next) $next (Unreadable "renaming changed scope")))))))

; This is a key for scoped comparison in one language revision, not
; a replacement for the exact bytes of an image. It preserves record
; order, occurrences and repeated uses of the same schematic slot.
(= (image:scoped $module)
   (let $form (module:scoped $module)
     (case $form
       ((NamedContext NamedContext)
        (not-installed not-installed)
        (InvalidScope InvalidScope)
        ($body
          (case (image:pack (Source (Record (RelayScope 1 $body))))
            (((RelayImage 1 $key $text) $key)
             ($other $other))))))))
