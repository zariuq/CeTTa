; Import isolation: a native module's words are evaluated only after that module is imported.
; Importing a library, or another module, enables none of them, and importing a native module
; never makes a library look imported (each import has its own bit in the session's mask).

; Before any import, the modules' words are symbols.
!(__cetta_lib_megalodon_new-theory egal)
!(__cetta_lib_hol_kernel standard)
!(heap:empty)

; Importing a library enables neither of the proof kernels.
!(import! &self sat)
!(__cetta_lib_megalodon_new-theory egal)
!(__cetta_lib_hol_kernel standard)

; A native module imported first neither enables a library's natives nor stops its import.
!(import! &self heap)
!(__cetta_lib_asp_solve ())
!(import! &self asp)
!(asp:solve ())

; One proof kernel does not enable another; each answers once imported.
!(import! &self holkernel)
!(__cetta_lib_megalodon_new-theory egal)
!(let $kernel (__cetta_lib_hol_kernel standard) (hol:type-of $kernel (v "x" (V "A"))))
!(import! &self megalodon)
!(let $pair (__cetta_lib_megalodon_new-theory egal)
   (let (Megalodon.profile $name $label $primitives $reserved $id) (mg:profile (mg:use $pair))
     $name))
