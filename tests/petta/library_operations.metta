; A library's operation reached in an equation's body.  Each reach applies
; it once, where the program's order reaches it, to its arguments' values, as
; a ready call; its value is the call's answer and its error is the library's,
; named by the program's call.  Then the program changes an operation's
; definition between two reaches of the same code, and within one reach: each
; call reads the program as it is when the call is reached.  The answers and
; the effects agree on every route and in both profiles.
!(import! &self (library fs))
!(import! &self (library str))
!(import! &self seal)
!(import! &self (library tensor))
!(import! &self (library heap))

; Effects in order: each pass prints, writes through the standard stream,
; and prints again.
(= (passes $n)
   (if (== $n 0)
       done
       (let* (($a (println! (Pass $n)))
              ($w (fs:append-text "/dev/stdout"
                    (str:concat "written " (str:concat (repr $n) "\n"))))
              ($b (println! (After $n $w))))
         (passes (- $n 1)))))
!(Passes (passes 3))
; One write for each alternative, in the alternatives' order.
(= (each-write $n)
   (fs:append-text "/dev/stdout" (str:concat "each " (str:concat (repr $n) "\n"))))
!(Each (collapse (each-write (superpose (1 2 3)))))

; A fresh brand at each pass; its capsule opens with its own unsealer.
(= (sealed-rounds $n)
   (if (== $n 0)
       ()
       (let* (($f (seal:new demo))
              ((seal:facets $s $u) $f)
              ($c (seal:seal $s (payload $n)))
              ($p (seal:unseal $u $c)))
         (cons-atom $p (sealed-rounds (- $n 1))))))
!(SealRounds (sealed-rounds 3))
!(SealKinds (let (seal:facets $s $u) (seal:new k)
              (Kinds (seal:kind $s) (seal:kind $u) (seal:same-brand $s $u))))

; Reads of a tensor, a heap and a file, in loops.
(= (tensor-reads $n $t $acc)
   (if (== $n 0) $acc
       (tensor-reads (- $n 1) $t (cons-atom (tensor:at $t (- $n 1)) $acc))))
!(TensorReads (let $t (tensor:from-values f64 (3) (1.0 2.0 3.0)) (tensor-reads 3 $t ())))
(= (heap-sizes $n $h $acc)
   (if (== $n 0) $acc
       (heap-sizes (- $n 1) (heap:insert $h $n (item $n)) (cons-atom (heap:size $h) $acc))))
!(HeapSizes (heap-sizes 3 (heap:empty) ()))
(= (exists-reads $n $acc)
   (if (== $n 0) $acc
       (exists-reads (- $n 1) (cons-atom (fs:exists "tests/support/fs_fixture.txt") $acc))))
!(Exists (exists-reads 3 ()))
(= (length-reads $n $acc)
   (if (== $n 0) $acc
       (length-reads (- $n 1) (cons-atom (str:byte-length (repr $n)) $acc))))
!(Lengths (length-reads 3 ()))

; The library's errors, named by the program's call: values, and raised.
!(TensorOutside (let $t (tensor:from-values f64 (3) (1.0 2.0 3.0)) (tensor:at $t 9)))
!(TensorNone (tensor:shape notatensor))
!(Missing (fs:read-text "tests/support/definitely_missing_fixture.txt"))
(= (nicknames $n $acc)
   (if (== $n 0) $acc
       (nicknames (- $n 1) (cons-atom (catch (seal:nickname notaseal)) $acc))))
!(Raised (nicknames 2 ()))
!(TryUnseal (seal:try-unseal notaseal notacapsule))

; The wrapper replaced between two reaches of the same code, and restored.
(= (probe-exists $n)
   (if (== $n 0) (fs:exists "tests/support/fs_fixture.txt") (probe-exists (- $n 1))))
!(Wrapped (probe-exists 40))
!(Replaced (let $u (remove-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path)))
             (let $w (add-atom &self (= (fs:exists $path) (Replaced $path)))
               (probe-exists 40))))
!(Restored (let $u (remove-atom &self (= (fs:exists $path) (Replaced $path)))
             (let $w (add-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path)))
               (probe-exists 40))))
; A second equation beside the wrapper: both answer; then it goes again.
(= (probe-kind $n $s) (if (== $n 0) (seal:kind $s) (probe-kind (- $n 1) $s)))
!(Widened (let (seal:facets $s $u) (seal:new w)
            (let $w (add-atom &self (= (seal:kind $v) (AlsoKind $v)))
              (collapse (probe-kind 40 $u)))))
!(Narrowed (let (seal:facets $s $u) (seal:new w)
             (let $w (remove-atom &self (= (seal:kind $v) (AlsoKind $v)))
               (collapse (probe-kind 40 $u)))))
; The wrapper replaced within one reach, after the third of four passes.
(= (switch-passes $n $acc)
   (if (== $n 0) $acc
       (let* (($x (fs:exists "tests/support/fs_fixture.txt"))
              ($u (if (== $n 2)
                      (let $r (remove-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path)))
                        (add-atom &self (= (fs:exists $path) (Switched $path))))
                      ())))
         (switch-passes (- $n 1) (cons-atom $x $acc)))))
!(Switch (switch-passes 4 ()))
!(SwitchedBack (let $u (remove-atom &self (= (fs:exists $path) (Switched $path)))
                 (let $w (add-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path)))
                   (probe-exists 40))))

; The wrapper replaced by the body that then calls it, in one activation.
(= (rewrap-now $p)
   (let* (($r (remove-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path))))
          ($w (add-atom &self (= (fs:exists $path) (Rewrapped $path))))
          ($k (fs:exists $p)))
     $k))
!(RewrapNow (rewrap-now "tests/support/fs_fixture.txt"))
!(UnwrapNow (let $u (remove-atom &self (= (fs:exists $path) (Rewrapped $path)))
              (let $w (add-atom &self (= (fs:exists $path) (__cetta_lib_fs_exists $path)))
                (probe-exists 40))))
; A declaration whose guard the argument does not meet, installed by the
; body that then reaches the native operation, in one activation: the call
; is the declaration's, which has no answer, not the operation's as the
; body was compiled.  Without the declaration it answers again.
(= (guarded-now $p)
   (let* (($u (add-atom &self (: __cetta_lib_fs_exists (-> Number %Undefined%))))
          ($k (__cetta_lib_fs_exists $p)))
     (Got $k)))
!(GuardedNow (collapse (guarded-now "tests/support/fs_fixture.txt")))
(= (unguarded $p) (Got (__cetta_lib_fs_exists $p)))
!(Unguarded (let $u (remove-atom &self (: __cetta_lib_fs_exists (-> Number %Undefined%)))
              (collapse (unguarded "tests/support/fs_fixture.txt"))))

; A declaration that holds the native operation's argument, installed
; between two reaches and removed again, then installed within one reach.
(= (held-reads $n $acc)
   (if (== $n 0) $acc
       (held-reads (- $n 1)
         (cons-atom (__cetta_lib_fs_exists (str:concat "tests/support/" "fs_fixture.txt")) $acc))))
!(Evaluated (held-reads 3 ()))
!(Held (let $u (add-atom &self (: __cetta_lib_fs_exists (-> Atom %Undefined%)))
         (held-reads 3 ())))
!(Released (let $u (remove-atom &self (: __cetta_lib_fs_exists (-> Atom %Undefined%)))
             (held-reads 3 ())))
(= (held-switch $n $acc)
   (if (== $n 0) $acc
       (let* (($k (__cetta_lib_fs_exists (str:concat "tests/support/" "fs_fixture.txt")))
              ($u (if (== $n 2)
                      (add-atom &self (: __cetta_lib_fs_exists (-> Atom %Undefined%)))
                      ())))
         (held-switch (- $n 1) (cons-atom $k $acc)))))
!(HeldSwitch (held-switch 4 ()))
