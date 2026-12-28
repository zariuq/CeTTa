(= (offered $x $y) discarded)
!(collapse (transaction (let $result (module:run-source &self "(= (aborted $x $y) unwanted)") (empty))))
!(println! (during-abort (catch (aborted a b))))
!(/ 1 0)
