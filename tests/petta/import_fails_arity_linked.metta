; A failed linked module may keep a private space alive. Its definitions
; must not give the caller permission to memoize a missing function.
!(import! &self (library lib_memo))
(= (load-case $file)
   (case (catch (import! &self $file))
         (((Error $_ (ImportUndoIncomplete $_ $_ $_)) incomplete)
          ((Error $_ $_) fails)
          ($_ loaded))))
!(println! (before (catch (memoize offered))))
!(println! (bad (load-case import_fails/arity_orphan)))
!(println! (after (offered a b) (catch (memoize offered))))
!(println! (good (load-case import_fails/arities_good)))
!(println! (visible (offered a b) (catch (memoize offered))))
