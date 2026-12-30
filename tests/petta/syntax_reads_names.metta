; syntax:read reads a text as a PeTTa file is read: A.B and A:B are two names, and
; PI is one.
!(import! &self (library syntax))
!(println! (syntax:write (syntax:read "(g A.B A:B PI)")))
