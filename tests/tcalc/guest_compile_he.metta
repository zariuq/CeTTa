; --lang petta --no-results tests/tcalc/guest_compile_he.metta MODULE IMAGE
; Only the checked operation table crosses the host boundary. The guest
; source and its variables stay with the native HE reader.
!(import! &self "../../langdef/definitions/ho/MeTTa.emit_he.metta")
!(import! &self fs)
!(import! &self system)
!(let* ((($source $destination) (system:args))
        ($module (str:symbol->string $source))
        ($path (str:symbol->string $destination))
        ($p (mil:load-module $module "Instructions" LNil))
        ($results (collapse (guest:encode-he (guest:plan $p)))))
   (case $results
     ((((EncodedHE $count $text))
       (let $_save (fs:write $path $text) (println! (prepared $count))))
      ($other (let $_ (println! (incomplete $other)) (system:exit 1))))))
