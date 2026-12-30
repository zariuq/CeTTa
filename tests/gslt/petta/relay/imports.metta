; An imported file comes once, at its place, with what the program can use.
!(import! &self imported/library)
!(import! &self imported/library.metta)
!(collapse (used 1))
!(collapse (match &self (fact $x) $x))
