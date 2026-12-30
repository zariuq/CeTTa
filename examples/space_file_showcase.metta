; File-backed spaces in PeTTa and HE (CETTASF1 and MORK ACTree03 .act)
; ====================================================================
; Run with a packed CETTASF1 (.sf) or MORK set (.act) bound to &facts:
;
;   ./cetta --lang petta --space-file facts graph.sf examples/space_file_showcase.metta
;   ./cetta --lang he    --space-file facts graph.act examples/space_file_showcase.metta
;
; The backing file stays immutable and memory-mapped; queries read postings
; directly, while local add-atom, remove-atom, and linear transform edits
; live in an in-memory overlay on top of the file.

!(import! &self (library lib_transform))
!(bind! &taken (new-space))

; 1. Indexed prefix lookup and repeated-variable self-join on the mapped file
!(edges-from-a (collapse (match &facts (edge a $to) $to)))
!(self-loops (collapse (match &facts (edge $x $x) $x)))

; 2. Zero-materialization conjunction count (2-hop paths and triangles)
!(two-hop-count
  (let $r (collapse (match &facts (, (edge $x $y) (edge $y $z)) yes))
    (size-atom $r)))
!(triangle-count
  (let $r (collapse (match &facts (, (edge $x $y) (edge $y $z) (edge $z $x)) yes))
    (size-atom $r)))

; 3. Negative control: packed symbol fields stay symbols, distinct from
;    numeric literals, strings, and nested expressions
!(typed-miss
  (collapse (match &facts (tag 1) num))
  (collapse (match &facts (tag "1") str))
  (collapse (match &facts (tag (a)) nested)))

; 4. Local overlay edits: linear take, add-atom, and remove-atom
!(take-one (collapse (transform &facts (once (take (edge a b))) (moved a b) &taken)))
!(after-take-a (collapse (match &facts (edge a $to) $to)))
!(taken-space (collapse (get-atoms &taken)))

!(add-atom &facts (edge c a))
!(triangles-after-add
  (let $r (collapse (match &facts (, (edge $x $y) (edge $y $z) (edge $z $x)) yes))
    (size-atom $r)))

!(remove-atom &facts (edge b b))
!(self-loops-after-remove (collapse (match &facts (edge $x $x) $x)))
