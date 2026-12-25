; PeTTa invalid-space errors on add-atoms and direct native add-atom / remove-atom
; must raise PeTTa's Prolog type_error rather than returning an unraised HE error.
!(add-atoms-err (catch (add-atoms 123 ((foo) (bar)))))
!(metta-add-err (catch (metta (add-atom 123 (foo)) %Undefined% &self)))
!(metta-rem-err (catch (metta (remove-atom 123 (foo)) %Undefined% &self)))
