; The library states (if True $then $else) and (if False $then $else) only, and Empty as an argument is an atom like any
; other.  The definition gives the call back, as the original interpreter's source reads; the engine gives nothing.
!(if Empty 1 2)
