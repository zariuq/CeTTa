; An imported equation that nothing calls stays, because this pattern finds it. In Relay
; it has another form, so there is nothing that could answer.
; refused: a program that reads its own equations or types has others in Relay
!(import! &self imported/shelf)
!(collapse (match &self (= ($h 2) found) $h))
