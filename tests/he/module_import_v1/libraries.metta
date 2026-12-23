; The libraries that come with the engine are modules like any other: every
; space that imports one reads its definitions, whichever space imported it
; first, and a space that meets them on several ways reads them once.

; The program imports str, and so does a module of the program.
!(import! &self str)
!(import! &self mi_splitter)
!(str:split ":" "a:b")
!(parts "a:b")
; The same module in a space of its own.
!(import! &alone mi_splitter)
!(metta (parts "a:b") %Undefined% &alone)
!(metta (str:split ":" "a:b") %Undefined% &alone)
; A second module in another space.
!(import! &other mi_joiner)
!(metta (joined "a" "b") %Undefined% &other)
; Both modules in one space.
!(import! &both mi_splitter_and_joiner)
!(metta (joined "a" "b") %Undefined% &both)
!(metta (parts "a:b") %Undefined% &both)
!(metta (str:split ":" "a:b") %Undefined% &both)

; The module comes first, the program's own import afterwards.
!(import! &self mi_masker)
!(masked 12)
!(import! &self integer)
!(integer:and 12 10)
!(masked 12)
!(import! &self integer)
!(integer:and 12 10)

; The program and a module both import tcalc; its operations answer once.
!(import! &self tcalc)
!(import! &self mi_reader)
!(let $answers (collapse (within (Literal "a") (Literal "a"))) (size-atom $answers))

; Transform answers for a module that uses it, in the program and in a space of
; its own.
!(import! &self mi_mover)
!(bind! &jobs (new-space))
!(add-atom &jobs (job c))
!(moved &jobs)
!(import! &mover mi_mover)
!(metta (moved &jobs) %Undefined% &mover)
