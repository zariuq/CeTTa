; Running a Python program: the core of the core stage, run on Machine.module's
; compiled program (generated/machine_program_v1.metta), whose host relations
; ask host_runtime.metta.  The run stage of langdef.metta: the program's
; output is its own, and the run ends the process with the program's status.
!(import! &self host_runtime)
!(import! &self generated/machine_program_v1)

; Load the prelude's heap from its image (the image stage writes it) into map
; spaces (host_heap.metta), and point lazy stdlib loading at the manifest's
; directory; the prelude's functions then run by the object the build
; compiled from its lowered code (native:bind-image: the tables the image
; keeps, read when lowered code first calls the prelude), when the run has
; the native lane.
(= (pyrt:but-last $xs)
   (let ($head $tail) (decons-atom $xs)
     (if (== $tail ()) () (cons-atom $head (pyrt:but-last $tail)))))
(= (pyrt:dir-of $path)
   (let $dir (pyrt:but-last (str:split "/" $path))
     (if (== $dir ()) "" (str:concat (str:join "/" $dir) "/"))))
(= (pyrt:resolve-langdef-dir)
   (let $ms (pipeline:current-manifests)
     (if (== $ms ())
         (pyrt:langdef-dir)
         (let $d (pyrt:dir-of (car-atom $ms))
           (let $_ (change-state! &py-langdef-dir $d) $d)))))
(= (pyrt:start-from-image)
   (let* (($dir (pyrt:resolve-langdef-dir))
          ($img (str:concat $dir "generated/prelude_image_v1.bin"))
          ($st (heap:load $img)))
     (case $st
       (((Error $call $msg)
         (m:err (pyrt:exc "SystemError" (str:concat "failed to load prelude image: " $msg))))
        ($ok (let* (($_ (pyrt:attach-store $st)) ($n (native:bind-image))) (m:val (py:None))))))))

; the module's code run natively when it is lowered (native:run-module, the
; native lane's: (m:exit STATUS)), else by the machine from (MRun CODE) to
; (m:exit STATUS); then the prelude's _at_exit
(= (python:run $code)
   (case (pyrt:start-from-image)
     (((m:err $e) (let $w (pyrt:report $e) (system:exit 70)))
      ($ok (case (native:run-module $code)
             (((m:exit $status) (python:run-end $status))
              ($none (python:run-on-machine $code))))))))
(= (python:run-on-machine $code)
   (case (catch (collapse (gslt:entry:python-machine:rewrite:10 (quote (MRun $code)))))
     ((((gslt:result:python-machine:rewrite:10 (m:exit $status))) (python:run-end $status))
      ($other (pyrt:machine-stopped $other)))))
(= (python:run-end $status) (let $f (pyrt:prelude-sync "_at_exit" ()) (system:exit $status)))
; the machine reached no exit: a host relation gave a step nothing it can
; read, or raised (a PeTTa error, caught here): a failure of the runtime,
; reported with the state or error it stopped at, never a quiet end of the
; program
(= (pyrt:machine-stopped $states)
   (let $text (repr $states)
     (let $n (str:byte-length $text)
       (let $w (system:write stderr
                 (str:concat "Fatal Python error: the machine stopped without an exit: "
                   (str:concat (if (> $n 2000) (str:concat (str:byte-slice $text 0 2000) " ...") $text) "\n")))
         (system:exit 70)))))

; The images a run loads, written to standard output (the build stages image
; and lib-image of langdef.metta): the prelude's heap, lib/prelude.py's code
; run once in a fresh heap as pyrt:start-prelude runs it, keeping only what the
; run keeps (the heap collected from the runtime's roots, native:collect); and
; a held standard-library module's code in a heap of its own, its root code,
; as it runs (pyrt:held-code).  Each keeps the module's lowered tables under
; its root native (native:lower: its object compiled into the cache, which
; the build points at its own directory), so a run binds the object to them;
; the prelude's code is lowered after it ran (on the machine) in its heap and
; the heap was collected, its tables keeping what the codes the heap holds
; read, as the heap's lazy root native, which a run reads only when it binds
; the object (native:lower-kept).
(= (python:image $code)
   (let $d (pyrt:resolve-langdef-dir)
     (case (pyrt:start-prelude $code)
       (((m:val $v) (let* (($c (native:collect))
                           ($t (native:lower-kept (pyrt:refile $code (c:builtin)))))
                      (python:image-saved (heap:save (get-state &py-store) "/dev/stdout") "prelude image")))
        ((m:err $e) (let $s (pyrt:report $e) (system:exit 70)))
        ($other (let $w (system:write stderr "Fatal Python error: the prelude did not finish\n") (system:exit 70)))))))
(= (python:lib-image $code)
   (let* (($h (heap:new))
          ($held (pyrt:held-code (python:lib-file $code) $code))
          ($t (native:lower $held))
          ($r (heap:root-set $h code $held))
          ($k (if (== $t (m:none)) () (heap:root-set $h native $t))))
     (python:image-saved (heap:save $h "/dev/stdout") "module's image")))
; a held module's file under lib/, by its code's source path: lib/FILE.py as
; the build names it, or a path ending in /lib/FILE.py
(= (python:lib-file (c:code $nm $q $a $ns $cs $fs $fl $body (c:src $path $first)))
   (let $tail (python:last (str:split "/lib/" (str:concat "/" $path)))
     (str:byte-slice $tail 0 (- (str:byte-length $tail) 3))))
(= (python:last $xs) (if (== (cdr-atom $xs) ()) (car-atom $xs) (python:last (cdr-atom $xs))))
(= (python:image-saved $saved $what)
   (case $saved
     (((Error $call $msg)
       (let $w (system:write stderr (str:concat (str:concat (str:concat "Fatal Python error: failed to save the " $what) ": ") (str:concat $msg "\n")))
         (system:exit 70)))
      ($ok (system:exit 0)))))
