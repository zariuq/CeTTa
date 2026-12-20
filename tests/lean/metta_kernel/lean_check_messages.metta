; Test individual messages independently of whole-file processing.
!(import! &self "../../../lib/lean_check.metta")
!(import! &self "lean_kernel_writer.metta")
!(start)
!(answers "a negative integer is not natural" (collapse (check:is Natural -1)) false)
!(answers "an index has a lower bound" (collapse (check:is Index -1)) false)
!(refused "a refused step cannot keep a goal alive"
  (collapse (check:after (Step (Var 0 42)) Pending)))
!(add-atom &check:written (Line 7 "(Step (Sort Zero Zero))"))
!(answers "a written witness consumes exactly one line"
  (collapse (witness:next (Written 7) Pending))
  (Next (Step (Sort Zero Zero)) (Written 8)))
!(summary messages)
