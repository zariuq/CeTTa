; A path has room for symbols of up to 63 bytes. A longer symbol stands in it by a number, keeps its
; name wherever its atom goes, and nothing else is taken for it.
!(import! &self mork)

; Two names with the same first 63 letters are two symbols.
!(bind! &s (mork:new-space))
!(mork:add-atoms &s
  ((p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)
   (q short)))
!(assertEqualToResult
  (mork:match &s (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one) found)
  (found))
!(assertEqualToResult
  (mork:match &s (p $x) $x)
  (a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one
   a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))

; Copies and joined spaces.
!(bind! &z (mork:zipper &s))
!(bind! &copy (mork:zipper-make-map &z))
!(assertEqualToResult
  (mork:get-atoms &copy)
  ((p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)
   (q short)))
!(bind! &t (mork:new-space))
!(mork:add-atoms &t
  ((r a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)))
!(bind! &joined (mork:clone &t))
!(mork:join &joined &s)
!(assertEqualToResult
  (mork:get-atoms &joined)
  ((r a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)
   (q short)))
!(mork:meet &t &s)
!(assertEqualToResult
  (mork:get-atoms &t)
  ((p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)))

; Files.
!(mork:dump! &s "../runtime/test_mork_long_symbols.act")
!(bind! &loaded (mork:new-space))
!(mork:add-atom &loaded (r a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))
!(mork:load-act! &loaded "../runtime/test_mork_long_symbols.act")
!(assertEqualToResult
  (mork:get-atoms &loaded)
  ((r a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)
   (q short)))
!(assertEqualToResult
  (mork:match &loaded (, (r $x) (p $x)) $x)
  (a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))
!(bind! &opened (mork:open-act "../runtime/test_mork_long_symbols.act"))
!(assertEqualToResult
  (mork:match &opened (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one) found)
  (found))

; A CeTTa space takes the atoms over, from a MORK space and from a file. A name that a number
; prints as stays a name.
!(mork:add-atom &s (q inf))
!(bind! &taken (new-space))
!(add-atoms &taken (mork:get-atoms &s))
!(assertEqualToResult
  (match &taken (p $x) $x)
  (a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one
   a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))
!(assertEqualToResult
  (match &taken (q inf) found)
  (found))
!(import! &module "../runtime/test_mork_long_symbols.act")
!(assertEqualToResult
  (match &module (p $x) $x)
  (a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one
   a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))

; Programs.
!(bind! &program (__cetta_lib_mm2_program_new))
!(__cetta_lib_mm2_program_add &program
  (exec 0 (, (p $x)) (, (seen $x a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two))))
!(bind! &context (__cetta_lib_mm2_context_new))
!(__cetta_lib_mm2_context_add &context (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one))
!(__cetta_lib_mm2_context_load_program &context &program)
!(assertEqualToResult
  (__cetta_lib_mm2_context_run &context 10)
  (1))
!(assertEqualToResult
  (__cetta_lib_mm2_context_atoms &context)
  (((quote (p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one))
    (quote (seen a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-two)))))

; MORK writes a computed integer as eight bytes. It is not the number of a symbol.
!(bind! &numbers (mork:new-space))
!(mork:add-atoms &numbers
  ((p a-symbol-of-more-than-sixty-three-letters-that-ends-in-another-way-one)
   (exec 0 (, (p $x)) (O (pure (int $n) $n (i64_from_string 1))))))
!(assertEqualToResult
  (mork:step! &numbers 1)
  (1))
!(assertEqualToResult
  (mork:size &numbers)
  (2))
!(assertEqualToResult
  (mork:match &numbers (, (int $n) (p $n)) $n)
  ())
